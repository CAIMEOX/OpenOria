module

public import Oria.Compiler.Lower.DP121.Values
public import Oria.Compiler.Analysis.Suspension
public import Oria.Compiler.Lower.DP121.Metering
import Oria.Compiler.Lower.DP121.Arithmetic
import Oria.Compiler.Lower.DP121.Phase
import Oria.Runtime.Tasks
import Oria.Nbt.Syntax

namespace Oria.Lower.DP121.Task

open Oria.IR Oria.Target.DP121 Oria.Datapack

variable {s : Oria.Program.ClosedProgram} {p : Machine.Program s} {k : Nat}

public abbrev Member (p : Machine.Program s) := Fin (Machine.signatures p.table s).length

public abbrev Emitter (p : Machine.Program s) :=
  {n m : Nat} → (i : Member p) → Fin (p.definitionAt i).layout.length → Nat →
    Machine.Op (Machine.signatures p.table s) n m → Except Diagnostic Emitted

private structure Point (p : Machine.Program s) where
  member : Member p
  block : Fin (p.definitionAt member).layout.length
  offset : Nat

private def Point.key (x : Point p) : Nat × Nat × Nat :=
  (x.member.val, x.block.val, x.offset)

private inductive SiteKind (p : Machine.Program s) where
  | block (entry : Bool)
  | checkpoint
  | landing (callee : Member p)

private structure Site (p : Machine.Program s) where
  point : Point p
  {scope : Nat}
  body : Machine.Body (Machine.signatures p.table s) (p.definitionAt point.member).layout
    ((Machine.signatures p.table s).get point.member).result scope
  kind : SiteKind p

private def sites {n : Nat} (known : Vector Bool (Machine.signatures p.table s).length)
    (i : Member p) (b : Fin (p.definitionAt i).layout.length) (offset : Nat) (kind : Option (SiteKind p))
    (body : Machine.Body (Machine.signatures p.table s) (p.definitionAt i).layout
      ((Machine.signatures p.table s).get i).result n) : List (Site p) :=
  let head := kind.toList.map fun k => (⟨⟨i, b, offset⟩, body, k⟩ : Site p)
  head ++ match body with
    | .done _ => []
    | .step op next =>
        let kind := match op with
          | .checkpoint _ => some .checkpoint
          | .call f _ => if known[f.index] then some (.landing f.index) else none
          | _ => none
        sites known i b (offset + 1) kind next

private abbrev Label := Nat × FunctionRef .plain
private abbrev NameRef := String → Except Diagnostic (FunctionRef .plain)

/-- A direct transfer needs only its target. A selector is part of the callee's
activation exactly when the target implements a choice between continuations. -/
private structure ReturnRoute where
  target : FunctionRef .plain
  arms : List Label := []

private def ReturnRoute.tag (r : ReturnRoute) (pc : Nat) : Option Int32 :=
  if r.arms.isEmpty then none else some (Int32.ofNat pc)

private structure Context (p : Machine.Program s) (k : Nat) where
  physical : Calling.Context p k
  known : Vector Bool (Machine.signatures p.table s).length
  ids : Std.HashMap (Nat × Nat × Nat) Nat
  returns : Vector ReturnRoute (Machine.signatures p.table s).length
  ref : NameRef
  emit : Emitter p
  wake : Option (FunctionRef .plain)

private def score (c : Context p k) (name : Oria.Command.SyntaxToken) (h : OrdinaryName name := by decide) : Score :=
  ⟨.ofToken name h, c.physical.config.objective⟩

private def location (c : Context p k) (key : String) : StoragePath :=
  c.physical.workspace.field key

private def frame (c : Context p k) (key : String) : StoragePath :=
  Stack.frame c.physical.workspace (-1) key

private def pointName (x : Point p) (role : String) : String :=
  s!"{role}/{x.member.val}/{x.block.val}/{x.offset}"

private def pointRef (ref : NameRef) (x : Point p) (role : String) :=
  ref (pointName x role)

private def returnName (member : Nat) := s!"return/{member}"

/- Zero denotes top-level completion; positive labels belong to actual call sites.
Self-tail backedges reuse the activation and its existing return destination. -/
private def planReturns (sites : Array (Site p × Nat)) (roots : List (Member p)) :
    Vector (List (Nat × String)) (Machine.signatures p.table s).length := Id.run do
  let mut arms := Vector.replicate (Machine.signatures p.table s).length []
  for i in roots do
    let canFail := s.members[Machine.memberPosition p.table s i].signature.grade.canFail
    arms := arms.set i [(0, if canFail then "finish" else "completed")]
  for (site, n) in sites do
    if let .landing i := site.kind then
      arms := arms.set i ((n + 1, pointName site.point "landing") :: arms[i])
  return arms

private def resolveReturns (ref : NameRef) (arms : Vector (List (Nat × String))
    (Machine.signatures p.table s).length) :
    Except Diagnostic (Vector ReturnRoute (Machine.signatures p.table s).length) :=
  Vector.ofFnM fun i => do
    match arms[i] with
    | [] => return ⟨← ref "invalid", []⟩
    | [(_, target)] => return ⟨← ref target, []⟩
    | choices => return ⟨← ref (returnName i.val), ← choices.mapM fun (pc, name) => do
        pure (pc, ← ref name)⟩

private def id (c : Context p k) (x : Point p) : Except Diagnostic Nat := do
  let some n := c.ids.get? x.key | throw (.invalidTask "missing continuation")
  return n

private def definition (target : FunctionRef .plain) (body : List (Command .plain)) : PackedFunction :=
  ⟨.plain, ⟨target, .plain body.toArray⟩⟩

private def live {n : Nat} (c : Context p k) (x : Point p)
    (body : Machine.Body (Machine.signatures p.table s) (p.definitionAt x.member).layout
      ((Machine.signatures p.table s).get x.member).result n) : Except Diagnostic (BitVec n) :=
  match body with
  | .step _ _ =>
      if let some pt := (c.physical.plan.functions.get x.member |>.blocks.get x.block).info.points[x.offset]? then
        if h : pt.scope = n then pure (h ▸ (pt.inputs ||| pt.across))
        else throw (.invalidTask "suspension scope does not match liveness")
      else throw (.invalidTask "missing suspension liveness")
  | .done exit => pure (Analysis.Demand.terminatorUses
      (Analysis.Demand.functionInfo p c.physical.plan.demand x.member) exit)

private def registers {n : Nat} (c : Context p k) (x : Point p) (mask : BitVec n) :
    Except Diagnostic (List Score) := do
  (List.finRange n).filterMapM fun j => do
    if !mask.getLsb j then return none
    match ← Values.position c.physical x.member x.block (Analysis.Machine.number j) .current with
    | some (.score s) => return some s
    | _ => return none

private def save (c : Context p k) (regs : List Score) : List (Command .plain) :=
  .data (.setValue (frame c "registers") (nbt% $(Array.replicate regs.length (0 : Int32)))) ::
    regs.zipIdx.map (fun (r, i) => Stack.move ⟨.storage { frame c "registers" with
      path := (frame c "registers").path.at i }, .loc (.score r)⟩)

private def restore (c : Context p k) (regs : List Score) : List (Command .plain) :=
  regs.zipIdx.map (fun (r, i) => Stack.move ⟨.score r, .loc (.storage { frame c "registers" with
    path := (frame c "registers").path.at i })⟩)

public def clearWorkspace (workspace : Workspace) (objective : Oria.Command.Objective) :
    List (Command .plain) :=
  Heap.finish ⟨workspace, objective⟩ ++ Stack.finish workspace ++
    (["results", "cursor", "memory_arg", "memory_object", "memory_draft", "memory_value",
      "memo", "memo_entry", "promotion", "promote_frame"].map fun key => Command.data (.remove (workspace.field key)))

/-- Reset a direct task before installing the next pack's entry points. -/
public def resetDirect (workspace : Workspace) (objective : Oria.Command.Objective) : List (Command .plain) :=
  let zero (name : Oria.Command.SyntaxToken) (h : OrdinaryName name := by decide) : Command .plain :=
    .scoreboard (.set ⟨.ofToken name h, objective⟩ 0)
  clearWorkspace workspace objective ++ [.data (.remove (workspace.field "memory_next")),
    .data (.remove (workspace.field "macro")), zero "#task.status", zero "#task.owner",
    zero "#task.slices", zero "#task.parks", zero "#task.phase"]

private def stop (c : Context p k) (status : Runtime.Tasks.Status) : List (Command .plain) :=
  [Command.scoreboard (.set (score c "#task.status") status.code)] ++
    (if c.wake.isSome then [.scoreboard (.set (score c "#task.phase") 0)] ++
      clearWorkspace c.physical.workspace c.physical.config.objective ++
      [Phase.leave c.physical.config.objective] else []) ++ [.returnValue 0]

private def parkAt (c : Context p k) (pc : Int32) (count : Bool := true) : List (Command .plain) :=
  match c.wake with
  | some wake => [
      .scoreboard (.set (score c "#task.pc") pc),
      .scoreboard (.set (score c "#task.phase") 1)] ++
      (if count then [.scoreboard (.add (score c "#task.parks") 1 (by decide))] else []) ++ [
      Phase.leave c.physical.config.objective, .schedule wake, .returnValue 0]
  | none => [
      .data (.setValue (location c "pc") (.int pc)),
      .scoreboard (.set (score c "#task.status") Runtime.Tasks.Status.active.code), .returnValue 0]

private def orderedRouter (c : Context p k) (name : String)
    (entries : List (Nat × FunctionRef .plain)) : Except Diagnostic (List PackedFunction) := do
  let target ← c.ref name
  match entries with
  | [] => return [definition target (stop c .failed)]
  | [(n, f)] => return [definition target [
      .when .positive (.matches (score c "#task.pc") (.exact (Int32.ofNat n))) (.returnRun (.function f)),
      .returnRun (.function (← c.ref "invalid"))]]
  | a :: b :: rest =>
      let entries := a :: b :: rest
      let mid := entries.length / 2
      let left := entries.take mid
      let right := entries.drop mid
      let pivot := (left.getLast?).map (·.1) |>.getD 0
      let l ← c.ref (name ++ "/left")
      let r ← c.ref (name ++ "/right")
      return definition target [
        .when .positive (.matches (score c "#task.pc") (.atMost (Int32.ofNat pivot))) (.returnRun (.function l)),
        .returnRun (.function r)] :: ((← orderedRouter c (name ++ "/left") left) ++
        (← orderedRouter c (name ++ "/right") right))
termination_by entries.length
decreasing_by all_goals simp_wf; omega

private def router (c : Context p k) (name : String)
    (entries : List (Nat × FunctionRef .plain)) : Except Diagnostic (List PackedFunction) :=
  orderedRouter c name (entries.mergeSort (fun a b => a.1 ≤ b.1))

private def edge {n : Nat} (c : Context p k) (x : Point p)
    (e : Machine.Edge (p.definitionAt x.member).layout n) : Except Diagnostic (List (Command .plain)) := do
  let destinations ← Values.parameters c.physical x.member e.target.index
  let moves ← Values.copies c.physical x.member x.block .current
    (e.target.typeCorrect ▸ destinations) e.values
  return (← Stack.parallel c.physical.bank moves) ++
    [.returnRun (.function (← pointRef c.ref ⟨x.member, e.target.index, 0⟩ "body"))]

private def exit {n : Nat} (c : Context p k) (x : Point p) :
    Machine.Terminator (p.definitionAt x.member).layout
      ((Machine.signatures p.table s).get x.member).result n → Except Diagnostic Emitted
  | .ret values => do
      let mask := (Analysis.Demand.functionInfo p c.physical.plan.demand x.member).result
      let outs := Vector.ofFn fun j : Fin values.size =>
        if mask.getLsb j then some (Place.storage { location c "results" with
          path := (location c "results").path.at j.val }) else none
      let writes ← Values.copies c.physical x.member x.block .current outs values
      let route := c.returns[x.member]
      let publish := if mask == 0 then [] else
        [Command.data (.setValue (location c "results") (nbt% $(Array.replicate values.size (0 : Int32))))] ++
        writes.map Stack.move
      let selectPC := if route.arms.isEmpty then [] else
        [Stack.move ⟨.score (score c "#task.pc"), .loc (.storage (frame c "return"))⟩]
      return ⟨publish ++ selectPC ++ Stack.pop c.physical.workspace ++ [.returnRun (.function route.target)], []⟩
  | .jump e => return ⟨← edge c x e, []⟩
  | .branch cond yes no => do
      let condition ← cond.traverse (Values.operand c.physical x.member x.block .current)
      let (before, test) := Arithmetic.condition c.physical.bank condition
      let a ← helper 0 yes
      let b ← helper 1 no
      return ⟨before ++ [.when .positive test (.returnRun (.function a.1)),
        .returnRun (.function b.1)], a.2 ++ b.2⟩
  | .switch value cases fallback => do
      let value ← Values.operand c.physical x.member x.block .current value
      let (before, src) := Arithmetic.operand c.physical.bank.scratch[0] value
      let branches : List (Command .plain × List PackedFunction) ← cases.zipIdx.mapM fun ((tag, e), i) => do
        let f ← helper i e
        return (Command.when .positive (.matches src (.exact tag)) (.returnRun (.function f.1)), f.2)
      let last : Command .plain × List PackedFunction ← match fallback with
        | none => pure (Command.returnRun (.function (← c.ref "invalid")), [])
        | some e => do
            let f ← helper cases.length e
            pure (Command.returnRun (.function f.1), f.2)
      return ⟨before ++ branches.map (·.1) ++ [last.1], branches.flatMap (·.2) ++ last.2⟩
where
  helper {n : Nat} (index : Nat) (e : Machine.Edge (p.definitionAt x.member).layout n) :
      Except Diagnostic (FunctionRef .plain × List PackedFunction) := do
    let target ← pointRef c.ref x s!"edge{index}"
    return (target, [definition target (← edge c x e)])

private def emit {n : Nat} (c : Context p k) (x : Point p) :
    Machine.Body (Machine.signatures p.table s) (p.definitionAt x.member).layout
      ((Machine.signatures p.table s).get x.member).result n →
    Except Diagnostic Emitted
  | .done value => exit c x value
  | .step op next => match op with
    | .checkpoint forced => do
      let y : Point p := { x with offset := x.offset + 1 }
      return ⟨[.returnRun (.function (← pointRef c.ref y (if forced then "park" else "body")))], []⟩
    | .call (sig := sig) f args => do
      if !c.known[f.index] then
        let op ← c.emit x.member x.block x.offset (.call f args)
        let rest ← emit c { x with offset := x.offset + 1 } next
        return ⟨op.commands ++ rest.commands, op.helpers ++ rest.helpers⟩
      let y : Point p := { x with offset := x.offset + 1 }
      let nextId ← id c y
      let block := c.physical.plan.functions.get x.member |>.blocks.get x.block
      let some pt := block.info.points[x.offset]? | throw (.invalidTask "missing call liveness")
      let mask : BitVec n ← if h : pt.scope = n then pure (h ▸ pt.across)
        else throw (.invalidTask "call scope does not match liveness")
      let regs ← registers c x mask
      let defn := p.definitionAt f.index
      let parameters ← Values.parameters c.physical f.index defn.entry.index
      let params := f.typeCorrect ▸ (defn.entry.typeCorrect ▸ parameters)
      let moves ← Values.copies c.physical x.member x.block .caller params args
      let stack := moves.filter (fun m => match m.target with | .storage _ => true | _ => false)
      let rs := moves.filter (fun m => match m.target with | .score _ => true | _ => false)
      let inputs ← Stack.parallel c.physical.bank rs
      let child := c.physical.plan.functions.get f.index
      let goto ← pointRef c.ref ⟨f.index, defn.entry.index, 0⟩ "body"
      let landing ← pointRef c.ref y "landing"
      let outs ← Values.targets c.physical x.member x.block n sig.result .current
      let imports := outs.toList.zipIdx.filterMap fun (target, i) => target.map fun target =>
        Stack.move ⟨target, .loc (.storage { location c "results" with
          path := (location c "results").path.at i })⟩
      let landed := restore c regs ++ imports ++ [.returnRun (.function (← pointRef c.ref y "body"))]
      let push := Stack.push c.physical.workspace ⟨child.slots, 0, 0⟩ (c.returns[f.index].tag nextId)
      let commands := (if regs.isEmpty then [] else save c regs) ++ [push] ++ stack.map Stack.move ++ inputs ++
        [.returnRun (.function goto)]
      return ⟨commands, [definition landing landed]⟩
    | op => do
      let op ← c.emit x.member x.block x.offset op
      let rest ← emit c { x with offset := x.offset + 1 } next
      return ⟨op.commands ++ rest.commands, op.helpers ++ rest.helpers⟩

/-- Continuation identities and callee return destinations shared by every slot. -/
public structure Plan (p : Machine.Program s) where
  private known : Vector Bool (Machine.signatures p.table s).length
  private roots : List (Member p)
  private sites : Array (Site p × Nat)
  private ids : Std.HashMap (Nat × Nat × Nat) Nat
  private returns : Vector (List (Nat × String)) (Machine.signatures p.table s).length

public def prepare (known : Vector Bool (Machine.signatures p.table s).length)
    (roots : List (Member p)) (reachable : Nat → Bool := fun _ => true) : Except Diagnostic (Plan p) := do
  let all := ((List.finRange (Machine.signatures p.table s).length).flatMap fun i =>
    if known[i] && reachable i.val then (List.finRange (p.definitionAt i).layout.length).flatMap fun b =>
      sites known i b 0 (some (.block (b == (p.definitionAt i).entry.index))) ((p.definitionAt i).blocks.get b)
    else []).toArray
  let numbered := all.zipIdx
  let ids := Std.HashMap.ofList (numbered.toList.map (fun (site, i) => (site.point.key, i + 1)))
  if all.size + known.size > 2147483647 then throw (.invalidTask "task label exceeds I32")
  return ⟨known, roots, numbered, ids, planReturns numbered (roots.filter fun i => known[i])⟩

public structure Generated where
  functions : List PackedFunction
  starts : Std.HashMap Nat (FunctionRef .plain)
  dispatch : FunctionRef .plain
  regions : Array TaskBoundary
  owners : Std.HashMap String Lean.Name

/-- Emit one fixed workspace. The direct callback owns its wakeup and phase.
In a pool, a slice reports its outcome to the caller through the working status. -/
public def generate (physical : Calling.Context p k) (plan : Plan p) (emitOp : Emitter p)
    (wake : Option (FunctionRef .plain)) : Except Diagnostic Generated := do
  let name := physical.config.function
  let known := plan.known
  let c : Context p k := ⟨physical, known, plan.ids, ← resolveReturns (p := p) name plan.returns, name, emitOp, wake⟩
  let mut functions := []
  let mut labels := ({} : Std.HashMap String Lean.Name)
  let owner (i : Member p) := s.members[Machine.memberPosition p.table s i].source
  let mut regions := #[]
  let mut resumed : List (Nat × FunctionRef .plain) := []
  let invalid ← c.ref "invalid"
  let completed ← c.ref "completed"
  let failed ← c.ref "failed"
  functions := [definition invalid (stop c .failed), definition completed (stop c .completed),
    definition failed (stop c .failed)]
  for (site, _) in plan.sites do
    let x := site.point
    let emitted ← emit c x site.body
    let entry ← pointRef c.ref x "body"
    labels := labels.insert entry.id.render (owner x.member)
    for ⟨_, helper⟩ in emitted.helpers do labels := labels.insert helper.ref.id.render (owner x.member)
    functions := functions ++ definition entry emitted.commands :: emitted.helpers
    if let .block false := site.kind then continue
    let park ← pointRef c.ref x "park"
    let restoreFn ← pointRef c.ref x "restore"
    labels := (labels.insert park.id.render (owner x.member)).insert restoreFn.id.render (owner x.member)
    let regs ← registers c x (← live c x site.body)
    let n ← id c x
    let cursor := score c "#heap_count"
    functions := functions ++ [
      definition park (save c regs ++ [
        Stack.move ⟨.storage (location c "cursor"), .loc (.score cursor)⟩] ++ parkAt c (Int32.ofNat n)),
      definition restoreFn (restore c regs ++ (if wake.isSome then [
        Stack.move ⟨.score cursor, .loc (.storage (location c "cursor"))⟩] else []) ++
        [.returnRun (.function entry)])]
    regions := regions.push ⟨entry, park, x.member.val⟩
    resumed := resumed ++ [(n, restoreFn)]
  let pc := score c "#task.pc"
  if plan.roots.any (fun i => known[i] && s.members[Machine.memberPosition p.table s i].signature.grade.canFail) then
    let flag := score c "#task.result"
    functions := definition (← c.ref "finish") [
      Stack.move ⟨.score flag, .loc (.storage {location c "results" with path := (location c "results").path.at 0})⟩,
      .when .negative (.matches flag (.exact 1)) (.returnRun (.function failed)),
      .returnRun (.function completed)] :: functions
  for i in List.finRange c.returns.size do
    let route := c.returns[i]
    if !route.arms.isEmpty then
      if route.arms.length ≤ 3 then
        let cases := route.arms.map fun (n, target) => Command.when .positive
          (.matches pc (.exact (Int32.ofNat n))) (.returnRun (.function target))
        functions := definition route.target (cases ++ [.returnRun (.function invalid)]) :: functions
      else
        functions := functions ++ (← router c (returnName i.val) route.arms)
  let dispatch ← c.ref "dispatch"
  let mut starts : Std.HashMap Nat (FunctionRef .plain) := {}
  for root in plan.roots do
    let start ← c.ref s!"start/{root.val}"
    let initial ← c.ref s!"initial/{root.val}"
    let allocation := physical.plan.functions.get root
    let arena := physical.resources[root].arena
    let heap : Heap.Config := ⟨physical.workspace, physical.config.objective⟩
    let n := plan.sites.size + root.val + 1
    let execute ← if known[root] then do
      let first := (p.definitionAt root).entry.index
      pure [Command.returnRun (.function (← pointRef c.ref ⟨root, first, 0⟩ "body"))]
      else do
        let outputs ← if s.members[Machine.memberPosition p.table s root].signature.grade.canFail then do
          let some (some result) := allocation.returns.toArray[0]? | throw (.invalidTask "missing task failure exit")
          pure [⟨Place.score (score c "#task.result"), .loc (Calling.resultPlace physical .current result)⟩]
          else pure []
        pure ([Command.scoreboard (.set (score c "#task.result") 1)] ++
          (← Calling.invoke physical root #[] (fun _ => pure []) (fun _ => pure outputs)) ++
          [.when .negative (.matches (score c "#task.result") (.exact 1)) (.returnRun (.function failed)),
            .returnRun (.function completed)])
    let park ← c.ref s!"initial-park/{root.val}"
    let initialWorkspace := (if arena then Heap.begin heap else []) ++ Stack.begin physical.workspace ++
      [Stack.push physical.workspace ⟨if known[root] then allocation.slots else 0, 0, 0⟩ (c.returns[root].tag 0),
        .data (.setValue (location c "cursor") (.int 0))]
    let startBody : List (Command .plain) := match wake with
      | some resume => [Phase.guard physical.config.objective,
          .when .positive (.matches (score c "#task.phase") (.atLeast 1)) .returnFail,
          Phase.set physical.config.objective .entry,
          .scoreboard (.set (score c "#task.status") Runtime.Tasks.Status.active.code),
          .scoreboard (.set (score c "#task.parks") 0),
          .scoreboard (.set (score c "#task.owner") (Int32.ofNat root.val)),
          .scoreboard (.set (score c "#task.slices") 0), .scoreboard (.set (score c "#task.phase") 1),
          .scoreboard (.set pc (Int32.ofNat n))] ++ initialWorkspace ++
          [Phase.leave physical.config.objective, .schedule resume, .returnValue 0]
      | none => initialWorkspace ++ [.data (.setValue (location c "pc") (.int (Int32.ofNat n))), .returnValue 0]
    functions := functions ++ [definition initial execute,
      definition park (parkAt c (Int32.ofNat n) false), definition start startBody]
    labels := ((labels.insert initial.id.render (owner root)).insert park.id.render (owner root)).insert start.id.render (owner root)
    regions := regions.push ⟨initial, park, root.val⟩
    resumed := resumed ++ [(n, initial)]
    starts := starts.insert root.val start
  functions := functions ++ (← router c "dispatch" resumed)
  return ⟨functions, starts, dispatch, regions, labels⟩

public structure Entry where
  start : FunctionRef .plain
  cancel : FunctionRef .plain

public structure Direct where
  functions : List PackedFunction
  entries : Std.HashMap Nat Entry
  load : List (Command .plain)
  metering : Metering

/-- One slot uses the direct callback and the original diagnostic score holders. -/
public def direct (config : Config) (workspace : Workspace) (body : Generated) : Except Diagnostic Direct := do
  let score (name : Oria.Command.SyntaxToken) (h : OrdinaryName name := by decide) : Score :=
    ⟨.ofToken name h, config.objective⟩
  let active := score "#task.phase"
  let owner := score "#task.owner"
  let status := score "#task.status"
  let terminal (value : Runtime.Tasks.Status) : List (Command .plain) :=
    [.scoreboard (.set status value.code), .scoreboard (.set active 0)] ++ clearWorkspace workspace config.objective
  let finish (value : Runtime.Tasks.Status) := terminal value ++ [Phase.leave config.objective, .returnValue 0]
  let cancel ← config.function "cancel"
  let exhausted ← config.function "budget-error"
  let wake ← config.function "resume"
  let mut functions := definition exhausted (finish .budgetError) :: definition cancel (finish .cancelled) :: body.functions
  let mut entries := {}
  for (member, start) in body.starts.toList do
    let checked ← config.function s!"cancel/{member}"
    functions := definition checked [
      Phase.guard config.objective, .when .negative (.matches active (.atLeast 1)) .returnFail,
      .when .negative (.matches owner (.exact (Int32.ofNat member))) .returnFail,
      Phase.set config.objective .entry, .returnRun (.function cancel)] :: functions
    entries := entries.insert member ⟨start, checked⟩
  let load := resetDirect workspace config.objective
  return ⟨functions, entries, load, ⟨body.regions, wake, body.dispatch, exhausted, workspace,
    config.objective, config.sliceBudget, body.owners⟩⟩

end Oria.Lower.DP121.Task
