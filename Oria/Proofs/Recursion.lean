module

import Oria.Proofs.Fixtures.RecursionRuntime
import Oria.Proofs.BackendUtil
import Oria.Compiler.Analysis.Demand
import Oria.Compiler.RegAlloc
meta import Oria.Proofs.Fixtures.RecursionRuntime
meta import Oria.Proofs.BackendUtil
meta import Oria.Compiler.Analysis.Demand
meta import Oria.Compiler.RegAlloc

namespace Oria.Proofs.Recursion

open Oria Oria.IR Oria.Proofs.Fixtures.RecursionRuntime Lean Lean.Elab.Command

@[mcfunction]
def keep {r : Region} : Val Int32 r → Prog .pure Int32 r :=
  Prog.fix fun _ value => Prog.pure value

example (value : Val Int32 .persistent) : Prog .pure Int32 .persistent := keep.call value

@[mcfunction]
private def checkedLoop : Val Int32 → Prog (Grade.suspension.seq .failure) Unit :=
  Prog.fix fun again n => do
    if n == 0 then return Val.unit
    if n < 0 then Prog.fail
    Task.checkpoint
    again (n - 1)

private meta def member (source : Program.ClosedProgram) (table : Representation.Table) (name : Lean.Name) :
    CommandElabM (Fin (Machine.signatures table source).length) := do
  let some position := source.position? name | throwError "missing recursive member {name}"
  pure (Machine.referenceAt table source position).index

private def selfCalls {functions : List Machine.Signature} {layout : List Nat} {r n : Nat}
    (self : Fin functions.length) : Machine.Body functions layout r n → Nat
  | .done _ => 0
  | .step (.call ref _) next => (if ref.index == self then 1 else 0) + selfCalls self next
  | .step _ next => selfCalls self next

private def backedge {functions : List Machine.Signature} {layout : List Nat} {r n : Nat}
    (entry : Fin layout.length) : Machine.Body functions layout r n → Bool
  | .done (.jump edge) => edge.target.index == entry
  | .done _ => false
  | .step _ next => backedge entry next

run_cmd do
  let ⟨source, machine⟩ ← BackendUtil.compile #[⟨_, fib.ref⟩]
  unless source.members.size == 2 do throwError "fix did not produce one shared recursive helper"
  let index ← member source machine.table (Lean.Name.num ``fib 0)
  let fn := machine.definitionAt index
  let calls := (List.finRange fn.layout.length).foldl
    (fun n b => n + selfCalls index (fn.blocks.get b)) 0
  unless calls == 2 do throwError "non-tail recursive calls were changed"
  let .ok plan := RegAlloc.build 0 machine | throwError "recursive spill allocation failed"
  unless (plan.functions.get index).slots > 0 do throwError "recursive values have no spill slots"

-- The two calls observe x and y separately. Swapping y and z on the inner self-call
-- widens both recursive returns to x, y, z while spare stays dead.
run_cmd do
  let ⟨source, machine⟩ ← BackendUtil.compile #[⟨_, capture.ref⟩]
  let demand := Analysis.Demand.analyze machine
  let caller ← member source machine.table ``capture
  let entry := (machine.definitionAt caller).entry.index
  let outputs := (Analysis.Demand.blockInfo machine demand caller entry).outputs
  unless outputs == #[1, 2, 0, 0] do
    throwError "expected distinct x and y call results followed by two scopes, got {outputs}"
  -- A fallible storeResult body needs both the success bit and the payload.
  for (name, expected) in [(``exchange, 0b0011), (.num ``exchange 0, 0b0111),
      (.num ``exchange 1, 0b0111), (.num ``capture 0, 0b01), (.num ``capture 1, 0b11)] do
    let index ← member source machine.table name
    let actual := (Analysis.Demand.functionInfo machine demand index).result.toNat
    unless actual == expected do
      throwError "{name} expected result mask {expected}, got {actual}"

run_cmd do
  for (ref, name) in [(⟨_, countdown.ref⟩, ``countdown), (⟨_, checkedLoop.ref⟩, ``checkedLoop)] do
    let ⟨source, machine⟩ ← BackendUtil.compile #[ref]
    let index ← member source machine.table (Lean.Name.num name 0)
    let fn := machine.definitionAt index
    unless (List.finRange fn.layout.length).all (fun b => selfCalls index (fn.blocks.get b) == 0) do
      throwError "{name}: self tail recursion still creates calls"
    unless (List.finRange fn.layout.length).any (fun b => backedge fn.entry.index (fn.blocks.get b)) do
      throwError "{name}: self tail recursion has no entry backedge"

end Oria.Proofs.Recursion
