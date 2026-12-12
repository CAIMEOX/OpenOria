module

import Game.Shared
import Oria.Datapack
meta import Oria
meta import Oria.Datapack

namespace Game

open Oria Oria.Std Oria.Datapack

@[mcfunction]
def setup : Prog Scoreboard.objectiveGrade.handled Unit :=
  (Scoreboard.Objectives.add "consumer.points" .dummy).ignore

@[mcfunction]
def run : Prog (Scoreboard.writeGrade (.named "#result")).handled Unit := do
  let n ← increment.call 7
  (Scoreboard.set (.named "#result") "consumer.points" n).ignore

structure ResourceData where
  version : Nat
  deriving Lean.ToJson

@[datapack]
def game : Spec := build {ns := "consumer"} do
  onLoad setup.ref
  entry "home" run.ref
  let velocity (axis : String) : NumberProvider.F32 :=
    NumberProvider.Number.storage "consumer:state" ((Nbt.Path.key "velocity").field axis)
  let speed := NumberProvider.Number.length (velocity "x") [velocity "y", velocity "z"]
  numberProvider "speed_squared" (speed * speed)
  json "advancement" "click" (ResourceData.mk 1)
  json "tags/block" "shared" (["minecraft:stone"] : List String) (ns := some "minecraft")

@[mcfunction]
private def pause : Prog .suspension Unit := Task.yield

@[datapack_spec]
private def preview : Spec := build {ns := "preview"} do
  entry "preview" run.ref
  task "work" pause.ref
