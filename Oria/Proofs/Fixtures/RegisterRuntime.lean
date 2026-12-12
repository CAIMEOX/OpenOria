module

public import Oria
public import Oria.Datapack
import Oria.Std.Manifest
meta import Oria
meta import Oria.Datapack

namespace Oria.Proofs.Fixtures.RegisterRuntime

open Oria Oria.Std Oria.Datapack

-- Keep a wide entry and two register-clobbering callees after leaf inlining.
@[mcfunction]
private def plus (a b : Val Int32) : Prog .pure Int32 := Prog.pure (a + b)

@[mcfunction]
public def sum20 (a b c d e f g h i j k l m n o p q r s t : Val Int32) : Prog .pure Int32 :=
  plus.call (a + b + c + d + e + f + g + h + i + j + k + l + m + n + o + p + q + r + s) t

@[mcfunction]
public def inner (a b : Val Int32) : Prog .pure Int32 := plus.call (a * b) a

@[mcfunction]
public def outer (n : Val Int32) : Prog .pure Int32 := do
  let old ← Prog.pure (n + 5)
  let value ← inner.call n (n + 1)
  return old + value

@[mcfunction]
public def mix (n : Val Int32) : Prog .pure Int32 := do
  let a ← plus.call n 1
  let b ← Prog.pure (n + 2)
  return a * b

@[mcfunction]
public def preserved (n : Val Int32) : Prog .pure Int32 := do
  let old ← Prog.pure (n + 5)
  let arg ← Prog.pure (n + 1)
  let value ← mix.call arg
  return old + value

private def points : Command.Objective := "register_test.oria"

@[mcfunction]
private def run : Prog (Grade.handled ⟨Req.none, Eff.scoreboardWrite⟩) Unit := do
  let sum ← sum20.call 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20
  (Scoreboard.set (.named "#sum") points (.dynamic sum)).ignore
  let value ← outer.call 4
  (Scoreboard.set (.named "#call") points (.dynamic value)).ignore
  let value ← preserved.call 4
  (Scoreboard.set (.named "#saved") points (.dynamic value)).ignore

private def quiet : Command.Ref {schema := [], req := Req.none, eff := Eff.world} :=
  ⟨`registers.quiet, {parts := [.token "function", .space, .token "oria_test:receipt_fallthrough"]}, none⟩

@[mcfunction]
private def receipts := show Prog _ Unit from do
  let quietResult ← (Command.emit (quiet.call .nil)).getD (-17)
  (Scoreboard.set (.named "#quiet") points quietResult).ignore
  let missing ← (Data.get (.storage "oria_test:receipts") (some (.key "missing"))).getD (-19)
  (Scoreboard.set (.named "#missing") points missing).ignore
  let zero ← (Scoreboard.get (.named "#zero") points).getD (-23)
  (Scoreboard.set (.named "#read") points zero).ignore

private def commands := some (quiet.declaration :: Std.Manifest.commandDeclarations)

@[datapack]
public def specimen : Spec := build {
    ns := "register_test"
    registerBudget := 8
    commands
  } do
    entry "run" run.ref
    entry "receipts" receipts.ref

@[datapack]
public def allStack : Spec := build {
    ns := "register_zero"
    registerBudget := 6
    commands
  } do
    entry "run" run.ref
    entry "receipts" receipts.ref

@[datapack]
public def wide : Spec := build { ns := "register_wide", registerBudget := 128, commands } do
  entry "run" run.ref
  entry "receipts" receipts.ref

end Oria.Proofs.Fixtures.RegisterRuntime
