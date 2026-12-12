module

public import Oria
public import Oria.Datapack
meta import Oria
meta import Oria.Datapack

namespace Oria.Proofs.StdNbtArray

private structure Cell where
  cost : Int32
  label : String
  deriving Nbt.Repr

private def existing : Cell := ⟨19, "existing"⟩
private def blank : Cell := ⟨-1, "blank"⟩

@[mcfunction]
private def fill (rows : Val (Nbt.Ref (Array (Array Cell)))) (row count : Val Int32) :=
  Nbt.appendReplicate rows (Nbt.Access.root.at row) count blank

@[mcfunction]
private def checkFill := show Prog _ Unit from do
  let rows ← Nbt.alloc (#[#[existing]] : Array (Array Cell))
  fill.call rows 1 (-2147483648)
  fill.call rows 1 0
  let invalidScalar ← (fill.call rows 1 1).isSuccess
  let invalidBatch ← (fill.call rows 1 2147483647).isSuccess
  if invalidScalar || invalidBatch then Prog.fail
  let first := Nbt.Access.root.at (I32.lit 0)
  fill.call rows 0 31
  let length ← Nbt.length rows first
  if length != 32 then Prog.fail
  fill.call rows 0 32
  let length ← Nbt.length rows first
  if length != 64 then Prog.fail
  fill.call rows 0 33
  let actual ← Nbt.snapshot rows first
  let expected ← Nbt.alloc (#[existing] ++ Array.replicate 96 blank)
  let wanted ← Nbt.snapshot expected Nbt.Access.root
  let equal ← Nbt.sameValue (Nbt.asData actual) (Nbt.asData wanted)
  if !equal then Prog.fail
  fill.call rows 0 2079
  let length ← Nbt.length rows first
  if length != 2176 then Prog.fail

private def entries : Datapack.Builder Unit := do
  Datapack.task "fill" checkFill.ref

@[datapack]
public def registers : Datapack.Spec := Datapack.build {ns := "nbt_array", sliceBudget := 512} entries

@[datapack]
public def stack : Datapack.Spec :=
  Datapack.build {ns := "nbt_array_stack", registerBudget := 6, sliceBudget := 512} entries

#guard [registers.artifact, stack.artifact].all fun artifact =>
  artifact.files.any fun file =>
    (file.contents.splitOn "\n").any fun line =>
      line.contains " append from storage " && line.endsWith "[]"

end Oria.Proofs.StdNbtArray
