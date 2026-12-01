module

public import Oria.Compiler.Lower.DP121.Emit
import Oria.Compiler.Lower.DP121.Cost
import Oria.Compiler.Lower.DP121.Phase

namespace Oria.Lower.DP121

open Oria.Target.DP121

/-- Each pair identifies a resumable body and its parking routine. Lowering supplies
these references before target layout; admission is attached after layout. -/
public structure Metering where
  regions : Array (FunctionRef .plain × FunctionRef .plain)
  resume : FunctionRef .plain
  dispatch : FunctionRef .plain
  exhausted : FunctionRef .plain
  storage : ResourceId
  objective : Oria.Command.Objective
  budget : Nat

namespace Metering

private def cuts (p : Metering) : Std.HashSet String :=
  p.regions.foldl (init := {}) fun s (entry, park) => (s.insert entry.id.render).insert park.id.render

/-- These identities have incoming edges from the admission protocol, in addition to
the calls present in the unmetered program. Their bodies remain optimizable. -/
public def fixed (p : Metering) : Std.HashSet String :=
  ((cuts p).insert p.dispatch.id.render).insert p.exhausted.id.render

private abbrev Amount := {x : Int32 // 0 ≤ x}

private def amount (n : Nat) : Except Diagnostic Amount := do
  if n > 2147483647 then throw (.invalidTask "task amount exceeds I32")
  let x := Int32.ofNat n
  if h : 0 ≤ x then return ⟨x, h⟩ else throw (.invalidTask "negative task amount")

private def score (p : Metering) (name : Oria.Command.SyntaxToken) : Score :=
  ⟨.ofToken name, p.objective⟩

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
    Stack.move ⟨.score (score p "#heap_count"), .loc (.storage ⟨p.storage, .key "cursor"⟩)⟩,
    .returnRun (.function p.dispatch)]⟩⟩

/-- Meter the optimized command graph. Only the constant operands of the bootstrap
depend on its own bound; its measured and emitted control flow are identical. -/
public def finish (p : Metering) (defs : Array PackedFunction) : Except Diagnostic (Array PackedFunction) := do
  let budget ← amount p.budget
  let roots := p.regions.foldl (init := #[p.resume]) fun rs (entry, park) => (rs.push entry).push park
  let costs ← Cost.bounds (defs.push (wake p 1 budget ⟨0, by decide⟩)) (cuts p) roots
  let cost (r : FunctionRef .plain) : Except Diagnostic Nat :=
    costs[r.id.render]?.getDM (throw (.unresolvedTargetFunction r.id.render))
  let mut guards : Std.HashMap String (Array (Command .plain)) := {}
  let mut required := 0
  let mut reserve := 0
  let fuel := score p "#task.fuel"
  for (entry, park) in p.regions do
    -- Taking the work path executes the condition and the debit; taking the
    -- parking path executes the condition. Leave one unit for the server queue
    -- to drain after the last executable, even at an exact budget boundary.
    let charge := (← cost entry) + 2
    required := max required charge
    reserve := max reserve ((← cost park) + 2)
    let n ← amount charge
    guards := guards.insert entry.id.render #[
      .when .negative (.matches fuel (.atLeast n.val)) (.returnRun (.function park)),
      .scoreboard (.remove fuel n.val n.property)]
  let margin := (← cost p.resume) + reserve
  let minimum := required + margin
  if p.budget < minimum then throw (.taskBudgetTooSmall p.budget minimum)
  let metered := defs.map fun packed => match packed with
    | ⟨.plain, d⟩ => match guards[d.ref.id.render]?, d.body with
      | some guard, .plain body => ⟨.plain, {d with body := .plain (guard ++ body)}⟩
      | none, _ => packed
    | _ => packed
  return metered.push (wake p (← amount minimum).val budget (← amount margin))

end Metering
end Oria.Lower.DP121
