module

public import Oria
public import Oria.Datapack
meta import Oria
meta import Oria.Datapack

namespace Oria.Proofs.Fixtures.ScoreTables

open Oria Oria.Datapack

private def total := Score.scalar "total" 3
private def lanes := Score.table "buffer/lanes" #v[11, 29, -17]
private def weights := Score.constants "weights" #v[2, -7, 5]
private def memo : Nbt.Global Int32 := Nbt.Global.init "memo" (.key "stamp") 13

@[mcfunction]
private def update := show Prog _ Unit from do
  let old ← total.read 0
  let a ← lanes.read 0
  let k ← weights.read 1
  lanes.write 1 (a + k)
  total.write 0 (old + a * k)

@[mcfunction]
private def forward := show Prog _ Unit from do
  lanes.write 1 (I32.lit 19)
  total.write 0 (I32.lit 2)
  let saved ← lanes.read 1
  lanes.write 2 saved

@[mcfunction]
private def advance := show Prog _ Unit from do
  let n ← total.read 0
  total.write 0 (n + 7)

@[mcfunction]
private def observeChange := show Prog _ Unit from do
  let before ← total.read 0
  Task.yield
  let after ← total.read 0
  let lane ← lanes.read 1
  lanes.write 2 (after - before)
  total.write 0 (after + lane)

private def program (ns : ResourceNamespace) (budget : Nat) : Spec := build {ns, registerBudget := budget} do
  score total
  score lanes
  score weights
  global memo
  entry "update" update.ref
  entry "forward" forward.ref
  entry "advance" advance.ref
  task "observe" observeChange.ref

@[datapack] public def wide : Spec := program "scores_128" 128
@[datapack] public def narrow : Spec := program "scores_8" 8
@[datapack] public def stack : Spec := program "scores_6" 6

/-- error: datapack `Oria.Proofs.Fixtures.ScoreTables.unregistered`: Unregistered score table in Oria.Proofs.Fixtures.ScoreTables.update: weights; register it with Datapack.score. -/
#guard_msgs(error) in
@[datapack] private def unregistered : Spec := build {ns := "scores_test"} do
  score lanes
  score total
  entry "update" update.ref

/-- error: datapack `Oria.Proofs.Fixtures.ScoreTables.mismatch`: Score table declaration mismatch in Oria.Proofs.Fixtures.ScoreTables.update: weights -/
#guard_msgs(error) in
@[datapack] private def mismatch : Spec := build {ns := "scores_test"} do
  score lanes
  score total
  score (Score.table "weights" #v[2, -7, 5])
  entry "update" update.ref

/-- error: datapack `Oria.Proofs.Fixtures.ScoreTables.duplicate`: Duplicate score table: total -/
#guard_msgs(error) in
@[datapack] private def duplicate : Spec := build {ns := "scores_test"} do
  score total
  score (Score.constant "total" 19)

/-- error: datapack `Oria.Proofs.Fixtures.ScoreTables.reserved`: Reserved score table name: r127 -/
#guard_msgs(error) in
@[datapack] private def reserved : Spec := build {ns := "scores_test"} do
  score (Score.scalar "r127" 0)

end Oria.Proofs.Fixtures.ScoreTables
