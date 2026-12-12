module

import Oria
import Oria.Datapack
meta import Oria
meta import Oria.Datapack
meta import Lean.Data.Json.Parser

namespace Oria.Proofs.Resources
open Oria.Datapack
open Oria.NumberProvider (Number I32 F32)

private def base : Spec := build {ns := "resources"} (pure ())

private def problem (s : Spec) : Option Diagnostic := match s.check with
  | .error d => some d | .ok () => none

#guard problem (build base.settings do json "function" "body" true) == some (.reservedJsonCategory "function")
#guard problem (build base.settings do json "function/nested" "body" true) == some (.reservedJsonCategory "function/nested")
#guard problem (build base.settings do
  json "recipe" "pair" [1, 2]
  json "recipe" "pair" [3] (ns := some "resources")) ==
  some (.duplicateJsonResource "data/resources/recipe/pair.json")

private def providers : Spec := build base.settings do
  numberProvider "dice/roll" (Number.uniform (1 : I32) 6)
  numberProvider "dice/roll" (0.25 : F32)
  numberProvider "dice/roll" (3 : I32) (ns := some "fixed")
  let read (s : String) : F32 := Number.storage "demo:state" (.key s)
  let sum := read "x" + read "y" + read "z"
  numberProvider "squared" (sum * sum)
  json "context_int_provider" "constant" 1
  json "context_float_provider/dice" "constant" 1
  json "recipe" "dice/roll" true

#guard problem {providers with settings.ns := "fixed"} ==
  some (.duplicateJsonResource "data/fixed/context_int_provider/dice/roll.json")
#guard problem (build base.settings do
  json "context_float_provider" "ratio" 1
  numberProvider "ratio" (0.5 : F32)) ==
  some (.duplicateJsonResource "data/resources/context_float_provider/ratio.json")

open Lean Elab Command in
run_cmd do
  let (artifact, report) ← match compileWithReport (← getEnv) {providers with settings.ns := "moved"} with
    | .ok result => pure result
    | .error diagnostic => throwError m!"{diagnostic}"
  unless report.declaredResources == 7 && report.jsonFiles == 8 do
    throwError "Expected seven registered resources and the load tag"
  let p := report.providers
  unless p.entries.size == 4 && p.opaqueCount == 2 && p.total.nodes == 16 &&
      p.total.storageReads == 6 && p.total.samples == 1 && p.total.depth == 4 do
    throwError "Unexpected typed provider inventory: {Lean.toJson p}"
  let some first := p.entries[0]? | throwError "Missing provider profile"
  unless first.file == "data/moved/context_float_provider/squared.json" &&
      first.repetition.any (fun r => r.savedReads == 1 && r.savedOperations == 2) do
    throwError "Missing repeated sum in the largest tree"
  let text := report.format.pretty 120
  unless text.contains "typed=4  opaque=2" && text.contains "reads saved" &&
      text.contains first.file do
    throwError "Provider inventory missing from the readable profile"
  for (path, expected) in [
      ("data/moved/context_int_provider/dice/roll.json", "{\"max\":6,\"min\":1,\"type\":\"minecraft:uniform\"}"),
      ("data/moved/context_float_provider/dice/roll.json", "0.25"),
      ("data/fixed/context_int_provider/dice/roll.json", "3"),
      ("data/moved/recipe/dice/roll.json", "true")] do
    let some file := artifact.files.find? (·.path.toString == path) | throwError "Missing {path}"
    unless (Json.parse file.contents).toOption.map Json.compress == some expected do
      throwError "Unexpected JSON in {path}"

/-- error: datapack `Oria.Proofs.Resources.overflowing`: Number provider data/resources/context_int_provider/roll.json contains integer 2147483648 outside the Int32 range. -/
#guard_msgs(error, substring := true) in
@[datapack]
def overflowing : Spec := build base.settings do
  numberProvider "roll" (Number.uniform (1 : I32) 2_147_483_648)

/-- error: datapack `Oria.Proofs.Resources.nonFinite`: Number provider data/fixed/context_float_provider/ratio.json contains non-finite float Infinity. -/
#guard_msgs(error, substring := true) in
@[datapack]
def nonFinite : Spec := build base.settings do
  numberProvider "ratio" (Number.floatConstant ((1 : Float32) / 0)) (ns := some "fixed")

private def sameFile := build base.settings do
  json "tags/block" "shared" true
  json "tags" "block/shared" true

#guard sameFile.check.isOk

/-- error: datapack `Oria.Proofs.Resources.fileAlias`: Conflicting datapack output path: data/resources/tags/block/shared.json -/
#guard_msgs(error, substring := true) in
@[datapack] def fileAlias : Spec := sameFile

/-- error: datapack `Oria.Proofs.Resources.loadCollision`: Conflicting datapack output path: data/minecraft/tags/function/load.json -/
#guard_msgs(error, substring := true) in
@[datapack]
def loadCollision : Spec := build base.settings do
  json "tags/function" "load" Lean.Json.null (ns := some "minecraft")

/-- error: datapack `Oria.Proofs.Resources.prefixCollision`: Conflicting datapack output path: data/resources/recipe/tree.json -/
#guard_msgs(error, substring := true) in
@[datapack]
def prefixCollision : Spec := build base.settings do
  json "recipe" "tree" true
  json "recipe" "tree.json/leaf" false

end Oria.Proofs.Resources
