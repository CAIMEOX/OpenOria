module

public import Oria
import Oria.Datapack
import Oria.Compiler.Lower.DP121.Persistent.Initialize
meta import Oria
meta import Oria.Datapack
meta import Oria.Compiler.Lower.DP121.Persistent.Initialize

namespace Oria.Proofs.Nbt.RootSchema

open Oria.Persistent

private structure Point where
  x : Int32
  deriving Nbt.Repr

private structure Label where
  text : String
  deriving Nbt.Repr

public structure Slots (a b : Type) where
  left : a
  right : b
  deriving Oria.Object

private abbrev Contents (a b : Type) [Nbt.Repr a] [Nbt.Repr b] :=
  Option (Slots (Ref (Nbt.Snapshot a)) (Nbt.Snapshot b))

private def empty {a b : Type} [Nbt.Repr a] [Nbt.Repr b] : Prog allocGrade (Contents a b) .persistent := do
  let blank ← Oria.Option.none (A := Slots (Ref (Nbt.Snapshot a)) (Nbt.Snapshot b))
  persist blank

@[root]
def cell : Root (Contents Point Label) := Root.init empty

-- The names and native word layouts agree, and both roots reach the same two
-- schemas. The two snapshots occur at different positions in the source type.
private def swapped : Root (Contents Label Point) := Root.init empty (name := ``cell)

@[mcfunction]
private def readSwapped := (Root.get swapped).discard

/-- error: datapack `Oria.Proofs.Nbt.RootSchema.wrongRead`: Root Oria.Proofs.Nbt.RootSchema.cell expects -/
#guard_msgs(error, substring := true) in
@[datapack] private def wrongRead : Datapack.Spec := Datapack.build {ns := "root_schema"} do
  Datapack.root "root_schema:cell" cell
  Datapack.entry "read" readSwapped.ref

/-- error: datapack `Oria.Proofs.Nbt.RootSchema.wrongRegistration`: Root Oria.Proofs.Nbt.RootSchema.cell expects -/
#guard_msgs(error, substring := true) in
@[datapack] private def wrongRegistration : Datapack.Spec := Datapack.build {ns := "root_schema"} do
  Datapack.root "root_schema:cell" swapped

private def shape (a b : Nbt.Schema) : ObjTy :=
  .option (.data ⟨``Slots, [.ref (.snapshot a), .snapshot b]⟩)

/-- A root's logical type distinguishes the positions of snapshot schemas even
when the same schemas occur under the same set of type constructors. -/
theorem position_sensitive (a b : Nbt.Schema) (different : a ≠ b) : shape a b ≠ shape b a := by
  intro eq
  have first := congrArg (fun t : ObjTy => match t with
    | .option (.data ⟨_, .ref (.snapshot s) :: _⟩) => some s
    | _ => none) eq
  exact different (Option.some.inj first)

-- Both packs have precisely the same reachable ADTs, field types and layouts.
-- Swapping only the two stable root addresses must still change the stored schema.
private def pairSchema (a b : Nbt.Schema) : ObjectSchema :=
  let args := [ObjTy.ref (.snapshot a), .snapshot b]
  { id := ⟨``Slots, args⟩, constructors := [⟨``Slots.mk, args⟩] }

private def twoRoots (swap : Bool) : Except Diagnostic String := do
  let a := Nbt.Repr.schema (a := Point)
  let b := Nbt.Repr.schema (a := Label)
  let table ← Representation.Table.build #[pairSchema a b, pairSchema b a]
  let (x, y) := if swap then (shape b a, shape a b) else (shape a b, shape b a)
  Lower.DP121.Persistent.Initialize.manifest table #[("root_schema:main", x), ("root_schema:backup", y)]

#guard match twoRoots false, twoRoots true with
  | .ok before, .ok after => before != after
  | _, _ => false

-- Exact on-disk ABI of a raw NBT root, including the old physical leaf identity.
private def rawManifest : Except Diagnostic String := do
  let table ← Representation.Table.build #[]
  Lower.DP121.Persistent.Initialize.manifest table #[("native_test:saved", .nbt none)]

#guard rawManifest.toOption == some
  r#"{"layouts":[{"type":{"nbt":null},"words":[{"pointer":{"nbt":null}}]}],"roots":[{"id":"native_test:saved","type":{"nbt":null},"words":[{"pointer":{"nbt":null}}]}],"types":[]}"#

end Oria.Proofs.Nbt.RootSchema
