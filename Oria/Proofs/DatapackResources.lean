module

import Oria
import Oria.Datapack
meta import Oria
meta import Oria.Datapack

namespace Oria.Proofs.Resources
open Oria.Datapack

private def base : Spec := build {ns := "resources"} (pure ())

private def problem (s : Spec) : Option Diagnostic := match s.check with
  | .error d => some d | .ok () => none

#guard problem (build base.settings do json "function" "body" true) == some (.reservedJsonCategory "function")
#guard problem (build base.settings do json "function/nested" "body" true) == some (.reservedJsonCategory "function/nested")
#guard problem (build base.settings do
  json "recipe" "pair" [1, 2]
  json "recipe" "pair" [3] (ns := some "resources")) ==
  some (.duplicateJsonResource "data/resources/recipe/pair.json")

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
