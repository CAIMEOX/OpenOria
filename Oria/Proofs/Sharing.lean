module

import Oria.Compiler.Optimize.Sharing
import Oria.IR.DP121.Transform
meta import Oria.Compiler.Optimize.Sharing

namespace Oria.Proofs.Sharing

open Oria Oria.Datapack Oria.Target.DP121

private def ref {k : FunctionKind} (path : ResourcePath) : FunctionRef k :=
  .ofId (.ofParts "sharing" path)

private def leaf (path : ResourcePath) : (k : FunctionKind) × FunctionDef k :=
  ⟨.plain, ⟨ref path, .plain #[.returnValue 0]⟩⟩

private def call (path target : ResourcePath) : (k : FunctionKind) × FunctionDef k :=
  ⟨.plain, ⟨ref path, .plain #[.returnRun (.function (ref target))]⟩⟩

private def input := #[
  leaf "zz_oria/leaf-a", leaf "zz_oria/leaf-b",
  call "zz_oria/parent-a" "zz_oria/leaf-a", call "zz_oria/parent-b" "zz_oria/leaf-b",
  call "left" "zz_oria/parent-a", call "right" "zz_oria/parent-b",
  leaf "zz_oria/load", leaf "zz_oria/tick"]

/-- Sharing a leaf exposes equivalent callers in the next round. Public identities remain. -/
example : (Optimize.Sharing.run input).size = 6 := by native_decide

example : (Optimize.Sharing.run input).toList.map (fun ⟨_, d⟩ => d.ref.id.path.val) =
    ["zz_oria/leaf-a", "zz_oria/parent-a", "left", "right", "zz_oria/load", "zz_oria/tick"] := by
  native_decide

private def template {s : MacroSchema} (path : ResourcePath) (nonempty : 0 < s.fields.length)
    (numeric : (s.fields.get ⟨0, nonempty⟩).ty = .i32) : (k : FunctionKind) × FunctionDef k :=
  ⟨.macro s, ⟨ref path, .macro #[.macro (.ofCommand
    (.data (.get (.index ⟨"sharing:data", .key "items"⟩ ⟨0, nonempty⟩ [] numeric)))
    (by simp [Command.parameterCount, DataCommand.parameterCount, DataPath.parameterCount]))]⟩⟩

private def one : MacroSchema := .ofFields [⟨.i32, .i32⟩]
private def two : MacroSchema := .ofFields [⟨.i32, .i32⟩, ⟨.i32, .i32⟩]

/-- Equal emitted parameter text retains distinct macro calling contracts. -/
example : (Optimize.Sharing.run #[
    template (s := one) "zz_oria/macro-a" (by simp [one]) (by simp [one]),
    template (s := one) "zz_oria/macro-b" (by simp [one]) (by simp [one]),
    template (s := two) "zz_oria/macro-c" (by simp [two]) (by simp [two])]).size = 2 := by native_decide

example {mode : Mode} (c : Command mode) : c.mapFunctions (fun r => r) = c :=
  Command.mapFunctions_id c

private def nativeContracts : Option Nat := do
  let f : Oria.Command.Fragment (fun _ => Empty) := .spaced [.token "data", .token "get", .token "storage", .token "sharing:state"]
  let plan ← (planFragment f).toOption
  return plan.withInvocation (fun op =>
    let mk (atPath : ResourcePath) (x : FragmentInvocation .plain) : (k : FunctionKind) × FunctionDef k :=
      ⟨.plain, ⟨ref atPath, .plain #[.returnRun (.native x)]⟩⟩
    (Optimize.Sharing.run #[
      mk "zz_oria/unknown" op, mk "zz_oria/one" (op.withCost (some 1)),
      mk "zz_oria/two" (op.withCost (some 2)), mk "zz_oria/one-copy" (op.withCost (some 1)),
      mk "zz_oria/preserves" ((op.withCost (some 1)).withTemporaries .preserves)]).size)
    (fun _ _ _ _ _ => 0)

/-- Identical bytes share only under the same native quota and temporary-state contracts. -/
example : nativeContracts = some 4 := by native_decide

end Oria.Proofs.Sharing
