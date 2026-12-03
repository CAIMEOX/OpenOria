module

public import Oria.IR.Common.Score

set_option doc.verso true
set_option linter.missingDocs true

namespace Oria.Score

/-- A package-relative table of signed words. Its width and mutability are known to Lean. -/
public structure Table (mode : Access) (n : Nat) where
  name : Datapack.ResourcePath
  initial : Vector Int32 n

/-- Declare a mutable table; matching reloads preserve its contents. -/
@[expose] public def table {n : Nat} (name : Datapack.ResourcePath) (initial : Vector Int32 n) : Table .mutable n :=
  ⟨name, initial⟩

/-- Declare one mutable word, addressed at index zero. -/
@[expose] public def scalar (name : Datapack.ResourcePath) (initial : Int32) : Table .mutable 1 := table name #v[initial]

/-- Declare a table of read-only words, refreshed by every load. -/
@[expose] public def constants {n : Nat} (name : Datapack.ResourcePath) (initial : Vector Int32 n) : Table .constant n :=
  ⟨name, initial⟩

/-- Declare one read-only word, addressed at index zero. -/
@[expose] public def constant (name : Datapack.ResourcePath) (value : Int32) : Table .constant 1 := constants name #v[value]

/-- Registerable descriptor for the entire table. -/
@[expose] public def Table.decl {m n} (t : Table m n) : IR.Score.Decl := ⟨t.name, m, t.initial.toArray⟩

/-- Select a bounded word at construction time. -/
@[expose] public def Table.slot {m n} (t : Table m n) (i : Fin n) : IR.Score.Slot m :=
  ⟨t.name, t.initial.toArray, i.cast t.initial.size_toArray.symm⟩

end Oria.Score
