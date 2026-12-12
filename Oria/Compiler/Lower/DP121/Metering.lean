module

public import Oria.Compiler.Lower.DP121.Emit
public import Oria.Datapack.Report
public import Oria.Compiler.Lower.DP121.Cost
import Oria.Compiler.Lower.DP121.Phase
import Oria.Compiler.Optimize.Reachability

namespace Oria.Lower.DP121

open Oria.Target.DP121

/-- A metered entry, its parking continuation, and its Machine member. -/
public structure TaskBoundary where
  entry : FunctionRef .plain
  park : FunctionRef .plain
  member : Nat

/-- Each pair identifies a resumable body and its parking routine. Lowering supplies
these references before target layout; admission is attached after layout. -/
public structure Metering where
  regions : Array TaskBoundary
  resume : FunctionRef .plain
  dispatch : FunctionRef .plain
  exhausted : FunctionRef .plain
  workspace : Workspace
  objective : Oria.Command.Objective
  budget : Nat
  owners : Std.HashMap String Lean.Name := {}

namespace Metering

public def cuts (regions : Array TaskBoundary) : Std.HashSet String :=
  regions.foldl (init := {}) fun acc r => (acc.insert r.entry.id.render).insert r.park.id.render

/-- These identities have incoming edges from the admission protocol, in addition to
the calls present in the unmetered program. Their bodies remain optimizable. -/
public def fixed (p : Metering) : Std.HashSet String :=
  ((cuts p.regions).insert p.dispatch.id.render).insert p.exhausted.id.render

public abbrev Amount := {x : Int32 // 0 ≤ x}

public def amount (n : Nat) : Except Diagnostic Amount := do
  if n > 2147483647 then throw (.invalidTask "task amount exceeds I32")
  let x := Int32.ofNat n
  if h : 0 ≤ x then return ⟨x, h⟩ else throw (.invalidTask "negative task amount")

private def score (p : Metering) (name : Oria.Command.SyntaxToken) (h : OrdinaryName name := by decide) : Score :=
  ⟨.ofToken name h, p.objective⟩

public def cost (costs : Std.HashMap String Nat) (ref : FunctionRef .plain) : Except Diagnostic Nat :=
  costs[ref.id.render]?.getDM (throw (.unresolvedTargetFunction ref.id.render))

public def charge (owners : Std.HashMap String Lean.Name) (ref : FunctionRef .plain) (n : Nat) : TaskCharge :=
  ⟨.physical ref.id.render owners[ref.id.render]?, n⟩

public structure PricedRegion where
  boundary : TaskBoundary
  work : TaskCharge
  park : TaskCharge

public def roots (regions : Array TaskBoundary) : Array (FunctionRef .plain) :=
  regions.foldl (init := #[]) fun refs r => (refs.push r.entry).push r.park

public def priceRegions (regions : Array TaskBoundary) (owners : Std.HashMap String Lean.Name)
    (costs : Std.HashMap String Nat) : Except Diagnostic (Array PricedRegion) :=
  regions.mapM fun boundary => do
    -- Admission adds a guard and debit. The parking reserve also leaves one
    -- quota unit for the server's queue to drain at an exact budget boundary.
    let work ← (· + 2) <$> cost costs boundary.entry
    let park ← (· + 2) <$> cost costs boundary.park
    return ⟨boundary, charge owners boundary.entry work, charge owners boundary.park park⟩

public def largest (regions : Array PricedRegion) (get : PricedRegion → TaskCharge)
    (fallback : TaskCharge) : TaskCharge :=
  regions.foldl (fun largest r => if (get r).cost > largest.cost then get r else largest) fallback

public def reportRegions (regions : Array PricedRegion) (owners : Std.HashMap String Lean.Name) :
    Array Datapack.Report.Region :=
  let rows := regions.map fun r =>
    (⟨r.boundary.entry.id.render, r.boundary.park.id.render, owners[r.boundary.entry.id.render]?,
      r.work.cost, r.park.cost⟩ : Datapack.Report.Region)
  rows.qsort (fun x y => x.workCost > y.workCost || x.workCost == y.workCost && x.work < y.work)

private abbrev Credits := Std.HashMap String (Std.HashMap Nat (Command .plain))

-- A helper can be shared with synchronous code or an unpaid driver path.
-- Stop the outside traversal at each debit. A jump credit goes in the target
-- only when the conditional is its sole caller, including macro and scheduled uses.
private def placeCredits (fuel : Score) (defs : Array PackedFunction) (regions : Array PricedRegion)
    (fixed : Std.HashSet String) (credits : Array Cost.Credit) (directory : String) :
    Except Diagnostic Credits := do
  if credits.isEmpty then return {}
  let entries := Std.HashSet.ofArray (regions.map (·.boundary.entry.id.render))
  let outside := Optimize.Reachability.reachable defs fixed.toList entries directory
  let paid := fun name => entries.contains name || !outside.contains name
  let mut uses : Std.HashMap String Nat := {}
  for ⟨_, d⟩ in defs do
    for (_, name) in d.body.calls do uses := uses.insert name (uses.getD name 0 + 1)
  let mut sites : Credits := {}
  for credit in credits do
    let (name, offset, units) ← match credit with
      | .fallthrough owner i units => do
        unless paid owner do continue
        pure (owner, i, units)
      | .jump owner target units => do
        unless paid owner && !outside.contains target && uses.getD target 0 == 1 do continue
        pure (target, 0, units)
    let n ← amount units
    let instructions := sites.getD name {}
    sites := sites.insert name (instructions.insert offset (.scoreboard (.add fuel n.val n.property)))
  return sites

public def install (objective : Oria.Command.Objective) (defs : Array PackedFunction)
    (regions : Array PricedRegion) (fixed : Std.HashSet String := {}) (credits : Array Cost.Credit := #[])
    (directory : String := Datapack.internalDirectory #[]) :
    Except Diagnostic (Array PackedFunction) := do
  let fuel : Score := ⟨.ofToken "#task.fuel", objective⟩
  let sites ← placeCredits fuel defs regions fixed credits directory
  let guards ← regions.foldlM (init := ({} : Std.HashMap String (Array (Command .plain)))) fun map r => do
    let n ← amount r.work.cost
    return map.insert r.boundary.entry.id.render #[
      .when .negative (.matches fuel (.atLeast n.val)) (.returnRun (.function r.boundary.park)),
      .scoreboard (.remove fuel n.val n.property)]
  return defs.map fun packed => match packed with
    | ⟨.plain, d⟩ => Id.run do
      let name := d.ref.id.render
      let .plain body := d.body
      let mut commands := guards.getD name #[]
      if let some inserts := sites[name]? then
        if let some enter := inserts[0]? then commands := commands.push enter
        for command in body, i in [:body.size] do
          commands := commands.push command
          if let some after := inserts[i+1]? then commands := commands.push after
      else commands := commands ++ body
      return ⟨.plain, {d with body := .plain commands}⟩
    | _ => packed

private def wake (p : Metering) (minimum : Int32) (budget margin : Amount) : PackedFunction :=
  let cap := score p "#task.cap"
  let fuel := score p "#task.fuel"
  ⟨.plain, ⟨p.resume, .plain #[
    Phase.guard p.objective,
    .when .negative (.matches (score p "#task.phase") (.exact 1)) (.returnValue 0),
    Phase.set p.objective .task,
    .store .result (.score cap) .commandLimit,
    .when .negative (.matches cap (.atLeast minimum)) (.returnRun (.function p.exhausted)),
    .scoreboard (.set fuel budget.val), .scoreboard (.operation fuel .minimum cap),
    .scoreboard (.remove fuel margin.val margin.property),
    .scoreboard (.operation (score p "#task.credit") .assign fuel),
    .scoreboard (.set (score p "#task.phase") 2),
    .scoreboard (.add (score p "#task.slices") 1 (by decide)),
    Stack.move ⟨.score (score p "#heap_count"), .loc (.storage (p.workspace.field "cursor"))⟩,
    .returnRun (.function p.dispatch)]⟩⟩

/-- Meter the optimized command graph. Only the constant operands of the bootstrap
depend on its own bound; its measured and emitted control flow are identical. -/
public def finish (p : Metering) (defs : Array PackedFunction) (directory : String) :
    Except Diagnostic (Array PackedFunction × Datapack.Report.Task) := do
  let budget ← amount p.budget
  let (costs, credits) ← Cost.analyze (defs.push (wake p 1 budget ⟨0, by decide⟩)) (cuts p.regions)
    (#[p.resume] ++ roots p.regions) p.owners
  let regions ← priceRegions p.regions p.owners costs
  let fallback := charge p.owners p.resume 0
  let required := largest regions (·.work) fallback
  let reserve := largest regions (·.park) fallback
  let bootstrap := charge p.owners p.resume (← cost costs p.resume)
  let budgetInfo : TaskBudget := { configured := p.budget, resume := bootstrap, work := required, park := reserve }
  let margin := budgetInfo.resume.cost + budgetInfo.park.cost
  let minimum := budgetInfo.minimum
  if p.budget < minimum then throw (.taskBudgetTooSmall budgetInfo)
  let metered ← install p.objective defs regions (fixed p) credits directory
  let profile : Datapack.Report.Task := {
    configuredBudget := p.budget, minimumRequired := minimum, resumeCost := bootstrap.cost,
    maxWorkCost := required.cost, maxParkCost := reserve.cost, regions := reportRegions regions p.owners }
  return (metered.push (wake p (← amount minimum).val budget (← amount margin)), profile)

end Metering
end Oria.Lower.DP121
