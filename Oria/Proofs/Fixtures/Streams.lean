module

public import Oria
public import Oria.Datapack
meta import Oria
meta import Oria.Datapack

namespace Oria.Proofs.Fixtures.Streams

open Oria.Std

@[mcfunction]
private def zipWords := show Prog _ Unit from do
  let doc ← Nbt.alloc (#[-1, 4, 0, 7] : Array Int32)
  let left := (Stream.i32Array doc .root).filter fun x => Prog.pure (x > 0)
  let right := (Stream.range 0 8).filter fun i => Prog.pure (i == 2 || i == 5)
  let digits := (left.zip right).map fun (x, y) => x * 10 + y
  let value ← digits.fold (I32.lit 0) fun x acc => Prog.pure (acc * 100 + x)
  if value != 4275 then Prog.fail
  let one ← (digits.zip (Stream.range (-1) 0)).fold (I32.lit 0) fun (x, y) acc =>
    Prog.pure (acc + x + y)
  if one != 41 then Prog.fail
  let paths := Stream.arrayPaths doc Nbt.Access.root
  let sum ← paths.fold (I32.lit 0) fun path acc => do
    let x ← Nbt.readI32 doc path
    return acc + x
  if sum != 10 then Prog.fail
  let empty ← ((Stream.range 1 0).zip left).fold (I32.lit 37) fun _ _ => Prog.fail
  if empty != 37 then Prog.fail

@[mcfunction]
private def probeOrder := show Prog _ Unit from do
  let trace ← Nbt.alloc (#[] : Array Int32)
  let left := (Stream.range 0 6).filter fun i => do
    Nbt.append trace .root (.i32 (10 + i))
    return i >= 1
  let right := (Stream.range 0 3).filter fun i => do
    Nbt.append trace .root (.i32 (20 + i))
    return i == 1
  let count ← (left.zip right).fold (I32.lit 0) fun _ acc => Prog.pure (acc + 1)
  let expected ← Nbt.alloc (#[10, 11, 20, 21, 12, 22] : Array Int32)
  let observed ← Nbt.snapshot trace .root
  let wanted ← Nbt.snapshot expected .root
  let same ← Nbt.sameValue (Nbt.asData observed) (Nbt.asData wanted)
  if count != 1 || !same then Prog.fail
  let xs := Stream.i32Array expected .root
  let ok ← (xs.fold (I32.lit 0) fun _ acc => do
    if acc == 0 then Nbt.clear expected .root
    return acc + 1).isSuccess
  if ok then Prog.fail

private def words : Nbt.Global (Array Int32) := Nbt.Global.init "input" (.key "words") #[7]
private def captured := Score.scalar "captured" 0

@[mcfunction]
private def replace := show Prog _ Unit from do
  words[0] := 99
  captured.write 0 (I32.lit 0)

@[mcfunction]
private def sparseTask := show Prog _ Unit from do
  let left := (Stream.i32Array words .root).filter fun x => do
    captured.write 0 x
    return Oria.Bool.lit true
  let right := (Stream.range 0 256).filter fun i => Prog.pure (i == 255)
  let sum ← (left.zip right).foldTask (I32.lit 0) fun (x, y) acc =>
    Prog.pure (acc + x + y)
  let current ← words[0]
  if sum != 262 || current != 99 then Prog.fail

private def entries : Datapack.Builder Unit := do
  Datapack.global words
  Datapack.score captured
  Datapack.entry "words" zipWords.ref
  Datapack.entry "order" probeOrder.ref
  Datapack.entry "replace" replace.ref
  Datapack.task "sparse" sparseTask.ref

@[datapack_spec]
public def registers : Datapack.Spec := Datapack.build {ns := "streams", sliceBudget := 2048} entries

@[datapack_spec]
public def stack : Datapack.Spec :=
  Datapack.build {ns := "streams_stack", registerBudget := 6, sliceBudget := 2048} entries

end Oria.Proofs.Fixtures.Streams
