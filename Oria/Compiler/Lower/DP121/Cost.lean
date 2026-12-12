module

public import Oria.IR.DP121.Program
import Std.Data.HashMap.Basic
import Std.Data.HashSet.Basic

namespace Oria.Lower.DP121.Cost

open Oria.Target.DP121

private abbrev Definitions := Std.HashMap String ((k : FunctionKind) × FunctionBody k)
private structure Graph where
  definitions : Definitions
  cuts : Std.HashSet String
  owners : Std.HashMap String Lean.Name
  trail : List String := []

/-- A cheaper conditional exit can release the difference to its more expensive
alternative. The credit instruction uses one unit of that difference. -/
@[expose] public def refund (upper chosen : Nat) : Nat := upper - (chosen + 1)

/-- The cheaper path starts on fallthrough after a guard, or in its tail target.
Offsets refer to the optimized function before admission instructions are inserted. -/
public inductive Credit where
  | fallthrough (source : String) (offset amount : Nat)
  | jump (source target : String) (amount : Nat)

private structure Analysis where
  memo : Std.HashMap String Nat := {}
  credits : Array Credit := #[]

private abbrev M := ReaderT Graph (StateT Analysis (Except Diagnostic))

private def unbounded {α : Type} (reason : TaskCostFailure) : M α := do
  let g ← read
  throw (.unboundedTaskRegion reason (g.trail.reverse.map fun target => .physical target (g.owners.get? target)))

/- Lean's compiler estimators consume Lean IR. This model consumes structured DP121:
function entries, execute modifiers, command declarations, and compiler-owned fragments. -/
private def command {mode : Mode} (visit : String → M Nat) : Command mode → M Nat
  | .function ref | .functionWithStorage ref _ => visit ref.id.render
  | .execute .. => unbounded .execute
  | .when _ _ next => (1 + ·) <$> command visit next
  | .store _ _ next => (1 + ·) <$> command visit next
  -- DP121's return executor and return-run modifier only update the frame.
  -- The continued executable or function entry consumes its own quota.
  | .returnRun next => command visit next
  | .returnValue _ | .returnFail => pure 0
  | .invoke call => match call.resolved.resolved.decl.cost with
      | some n => pure n
      | none => unbounded (.command call.resolved.ref.key)
  | .native call => match call.cost with
      | some n => pure n
      | none => unbounded .fragment
  | .scoreboard _ | .data _ | .schedule _ | .commandLimit => pure 1

private def lines (name : String) (visit : String → M Nat) : Nat → List (Command .plain) → M Nat
  | _, [] => pure 0
  | i, c :: cs => do
      let head ← command visit c
      match c with
      | .returnRun _ | .returnFail | .returnValue _ => return head
      | .when _ _ (.returnRun _) | .when _ _ .returnFail | .when _ _ (.returnValue _) =>
          let fall := 1 + (← lines name visit (i+1) cs)
          if head > fall + 1 then
            modify fun s => {s with credits := s.credits.push (.fallthrough name (i+1) (refund head fall))}
          else if fall > head + 1 then
            if let .when _ _ (.returnRun (.function target)) := c then
              modify fun s => {s with credits := s.credits.push (.jump name target.id.render (refund fall head))}
          return max head fall
      | _ => return head + (← lines name visit (i+1) cs)

private def body {k : FunctionKind} (name : String) (visit : String → M Nat) : FunctionBody k → M Nat
  | .plain values => lines name visit 0 values.toList
  | .macro values => values.toList.foldlM (fun cost line => do
      let added ← match line with
        | .static c => command visit c
        | .macro c => command visit c.command
      return cost + added) 0

private def function : Nat → Std.HashSet String → String → M Nat
  | 0, _, name => withReader (fun g => {g with trail := name :: g.trail}) (unbounded .depth)
  | fuel + 1, active, name => withReader (fun g => {g with trail := name :: g.trail}) do
      if (← read).cuts.contains name then return 1
      if let some cost := (← get).memo[name]? then return cost
      if active.contains name then unbounded .cycle
      let some ⟨_, value⟩ := (← read).definitions.get? name | throw (.unresolvedTargetFunction name)
      let cost ← body name (function fuel (active.insert name)) value
      modify fun s => {s with memo := s.memo.insert name (1 + cost)}
      return 1 + cost

/-- Price the bodies at the given roots, stopping at every subsequent boundary call,
including a backedge to the starting root. All queries share one graph and memo table. -/
public def analyze (definitions : Array ((k : FunctionKind) × FunctionDef k))
    (boundaries : Std.HashSet String) (roots : Array (FunctionRef .plain))
    (owners : Std.HashMap String Lean.Name := {}) :
    Except Diagnostic (Std.HashMap String Nat × Array Credit) := do
  let table : Definitions := Std.HashMap.ofList
    (definitions.toList.map fun ⟨k, d⟩ => (d.ref.id.render, ⟨k, d.body⟩))
  let price : M (Std.HashMap String Nat) := roots.foldlM (init := {}) fun costs ref => do
    let name := ref.id.render
    let some ⟨_, value⟩ := table.get? name | throw (.unresolvedTargetFunction name)
    let n ← withReader (fun g => {g with trail := [name]}) (body name (function (definitions.size + 1) {name}) value)
    return costs.insert name (1 + n)
  let (costs, state) ← (price.run ⟨table, boundaries, owners, []⟩).run {}
  return (costs, state.credits)

/-- Driver and error paths use their full static bounds. -/
public def bounds (definitions : Array ((k : FunctionKind) × FunctionDef k))
    (boundaries : Std.HashSet String) (roots : Array (FunctionRef .plain))
    (owners : Std.HashMap String Lean.Name := {}) :
    Except Diagnostic (Std.HashMap String Nat) :=
  Prod.fst <$> analyze definitions boundaries roots owners

end Oria.Lower.DP121.Cost
