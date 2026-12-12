module

public import Oria.Compiler.RegAlloc
import Oria.IR.Machine.Transform

namespace Oria.Lower.DP121.Snapshots

open Oria.IR Oria.IR.Machine

/-- A typed read may leave its payload in the draft when the first instruction on its sole
success edge is the payload's last use. The consumer receives a native path at emission. -/
public structure Block where
  producer : Option Nat := none
  input : Option Nat := none
  deriving Inhabited

public abbrev Plan {source : Oria.Program.ClosedProgram} (p : Machine.Program source) :=
  Vector (Array Block) (signatures p.table source).length

private structure Read (layout : List Nat) where
  instruction : Nat
  {scope : Nat}
  success : Edge layout scope
  failure : Edge layout scope
  payload : Fin scope

private def typedRead {fs : List Machine.Signature} {n m : Nat} : Op fs n m → Bool
  | .nbt (.read mode input) _ =>
      mode == .one && (match input with | .reference .. => true | _ => false)
  | _ => false

private def lastRead {fs : List Machine.Signature} {layout : List Nat} {r n : Nat}
    (index : Nat) : Body fs layout r n → Option (Read layout)
  | .step (m := m) op next =>
      match next with
      | .done (.branch (.isTrue (.var flag)) yes no) => do
          guard (typedRead op && flag.val == 0)
          if h : 1 < m + n then some ⟨index, yes, no, ⟨1, h⟩⟩ else none
      | _ => lastRead (index + 1) next
  | .done _ => none

private def native {n : Nat} (param : Nat) {a : ObjTy} (operand : Atom n) : Bool :=
  match operand with
  | .lit _ => true
  | .var i =>
      i.val != param || (match a with | .snapshot _ | .nbt _ => true | _ => false)

/-- These operations accept the existing NBT payload before executing any world effect.
Other operations use the pointer calling convention or claim the draft for their result. -/
private def accepts {fs : List Machine.Signature} {n m : Nat} (param : Nat) :
    Op fs n m → Bool
  | .nbt (.queryRef ..) args | .nbt (.inspectValue ..) args
  | .nbt (.putRef ..) args | .nbt (.write ..) args =>
      args.foldl (fun {a} ok x => ok && native param (a := a) x) true
  | .command request =>
      request.traverseK (w := fun _ => Atom n)
        (fun {a} value next => native param (a := a) value && next value) (fun _ => true)
  | _ => false

private def matchRead {source : Oria.Program.ClosedProgram} {p : Machine.Program source} {k : Nat}
    (plan : RegAlloc.Plan p k) (i : Fin (signatures p.table source).length) (incoming : Array Nat)
    (read : Read (p.definitionAt i).layout) : Option ((Fin (p.definitionAt i).layout.length) × Nat) := do
  let fn := p.definitionAt i
  let blocks := (plan.functions.get i).blocks
  let yes := read.success
  let target := yes.target.index
  guard (target != fn.entry.index && incoming[target.val]? == some 1)
  let info := (blocks.get target).info
  let demanded := yes.target.typeCorrect ▸ info.parameters
  let [param] := (List.finRange yes.arity).filter fun j =>
    demanded.getLsb j && yes.values.get j == .var read.payload | none
  let usedOnFailure := Analysis.Machine.edge
    (fun target => target.typeCorrect ▸ (blocks.get target.index).info.parameters) read.failure
  guard (!(usedOnFailure.getLsb read.payload))
  let .step consumer _ := fn.blocks.get target | none
  let first ← info.points[0]?
  guard (first.inputs.getLsbD param.val && !(first.across.getLsbD param.val))
  guard (accepts param.val consumer)
  return (target, param.val)

/-- Reuse the already validated draft within a straight-line producer and consumer pair.
The unique incoming edge and last-use check keep the draft local across register and spill
transfers. Calls, persistence, selectors that capture values, and checkpoints cannot consume it. -/
public def analyze {source : Oria.Program.ClosedProgram} {p : Machine.Program source} {k : Nat}
    (plan : RegAlloc.Plan p k) : Plan p :=
  Vector.ofFn fun i => Id.run do
    let defn := p.definitionAt i
    let incoming := defn.incoming
    let mut blocks : Array Block := Array.replicate defn.layout.length {}
    for b in List.finRange defn.layout.length do
      let some read := lastRead 0 (defn.blocks.get b) | continue
      let some (target, input) := matchRead plan i incoming read | continue
      blocks := (blocks.modify b.val fun block => {block with producer := some read.instruction})
        |>.modify target.val fun block => {block with input := some input}
    return blocks

end Oria.Lower.DP121.Snapshots
