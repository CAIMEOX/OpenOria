module

import Oria.Proofs.Fixtures.RuntimeNbt
import Oria.IR.DP121.Semantics
import Oria.IR.Representation.Persistent
import Oria.Proofs.DynamicPaths
import Oria.Proofs.BackendUtil
import Oria.Compiler.Lower.DP121.Program
import Oria.IR.DP121.Pretty
meta import Oria.Language.Nbt
meta import Oria.Meta.McFunction
meta import Oria.Proofs.BackendUtil
meta import Oria.Compiler.Lower.DP121.Program
meta import Oria.IR.DP121.Pretty

namespace Oria.Proofs.RuntimeNbt

open Oria Oria.Target.DP121.Semantics Oria.Representation

example (table : Table) (t : Option Nbt.Tag) : table.width (.nbt t) = 1 := rfl
example (table : Table) (s : Nbt.Schema) : table.width (.snapshot s) = 1 := rfl

@[mcfunction] private def numericRaw (v : Val (Nbt.Data (some .int))) := Nbt.toI32 v
@[mcfunction] private def numericTyped (v : Val (Nbt.Snapshot Int32)) := Nbt.toI32 (Nbt.asData v)

open Lean Lean.Elab.Command in
run_cmd do
  let .ok catalog := Std.Manifest.commandCatalog | throwError "missing command catalog"
  for budget in [6, 128] do
    let config : Lower.DP121.Config := {resourceNamespace := "snapshot_view", objective := "view.vm", registerBudget := budget}
    let emit (root : IR.DeclRef.Some) := do
      let ⟨_, m⟩ ← BackendUtil.compile #[root]
      let .ok p := Lower.DP121.lower config m catalog | throwError "snapshot conversion lowering failed"
      pure (p.functions.map fun ⟨_, f⟩ => (f.ref.id.render, f.body.pretty 120))
    let raw ← emit ⟨_, numericRaw.ref⟩
    let typed ← emit ⟨_, numericTyped.ref⟩
    unless raw == typed do throwError "schema forgetting changed emitted functions at register budget {budget}"

example (s : String) : CodecOption .i32 (some ⟨.string, .string s⟩) = none := rfl

example (s : String) :
    CodecOption (.nativeNbt (t := some .string)) (some ⟨.string, .string s⟩) =
      some (.string s) := by simp [CodecOption]

example (t : Nbt.Tag) : Persistent.PlanTable.canonical (.nbt (some t)) = .nbt none := rfl

private def plans := do
  let table ← Table.build #[]
  Persistent.build table #[.nbt none, .nbt (some .string), .nbt (some .compound)]

#guard match plans with
  | .ok p =>
      p.nodeCount == 1 && (p.scanners.toList.map Persistent.Scanner.code) == [1] &&
      p.lookup? (.nbt (some .string)) == p.lookup? (.nbt none)
  | .error _ => false

end Oria.Proofs.RuntimeNbt
