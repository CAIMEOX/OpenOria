module

public import Oria.Command.Syntax
public import Oria.IR.Common.Scope
public import Oria.IR.Common.Nbt.Path
public import Oria.IR.Common.Nbt.Global

namespace Oria.IR.Nbt

public inductive ReadMode where
  | one
  | all
  deriving BEq, DecidableEq, Repr

@[expose] public def ReadMode.tag : ReadMode → Option Oria.Nbt.Tag
  | .one => none
  | .all => some .list

/-- Static command syntax whose dynamic holes refer to the operation's operand telescope. -/
public abbrev Fragment (as : List ObjTy) := Command.Fragment (Scope.Var Unit as)

@[expose] public def readGrade : Grade := ⟨Req.none, Eff.memoryRead ||| Eff.failure⟩
@[expose] public def writeGrade : Grade := ⟨Req.none, Eff.memoryWrite ||| Eff.failure⟩
@[expose] public def copyGrade : Grade := readGrade.seq writeGrade

/-- Address sources for schema-directed mutable documents. Global addresses have no runtime word. -/
public inductive Base (as : List ObjTy) where
  | arena {s : Oria.Nbt.Schema} : Scope.Var Unit as (.nbtRef s) → Base as
  | global : GlobalRef → Base as

@[expose] public def Base.rename {as bs : List ObjTy} (ρ : Scope.Renaming Unit Unit as bs) :
    Base as → Base bs
  | .arena root => .arena (ρ root)
  | .global ref => .global ref

public def Base.globals {as : List ObjTy} : Base as → Array GlobalRef
  | .arena _ => #[]
  | .global ref => #[ref]

/-- The origin and path survive lowering separately. Typed selections also retain
the schema whose tag a successful single selection witnesses. -/
public inductive Source (as : List ObjTy) where
  | external {req : ReqRow} : Target (V as) req → Option (Query (V as)) → Source as
  | value {t : Option Oria.Nbt.Tag} : V as (.nbt t) → Option (Query (V as)) → Source as
  | reference : Base as → Path (V as .i32) → Source as

/-- A single typed selection retains the full storage schema; all other reads yield raw native values. -/
@[expose] public def ReadMode.code {as} (m : ReadMode) (src : Source as) : ObjTy :=
  match src with
  | .reference _ path => match m with | .one => .snapshot path.schema | .all => .nbt (some .list)
  | .external .. | .value .. => .nbt m.tag

@[expose] public def externalGrade (r : ReqRow) : Grade :=
  ⟨r, Eff.world ||| Eff.scoreboardRead ||| Eff.random ||| Eff.failure⟩

@[expose] public def Source.grade {as} : Source as → Grade
  | .external (req := r) .. => externalGrade r
  | .value .. => .failure
  | .reference .. => readGrade

/-- Scalar replacement and the three native list transfers. Bulk append selects
the elements of the source list, not the list as a single element. -/
public inductive Modify where
  | set | append | prepend | appendAll
  deriving BEq, DecidableEq, Repr

/-- Native snapshots and typed mutable documents use the existing memory telescope. -/
public inductive Op : List ObjTy → ObjTy → Type where
  | newRef (schema : Oria.Nbt.Schema) : Oria.Nbt.Any → Op [] (.nbtRef schema)
  | inspectRef {as} : Base as → Path (V as .i32) → (numeric : Bool) → Op as .i32
  | inspectValue {as t} : V as (.nbt t) → Option (Query (V as)) → (numeric : Bool) → Op as .i32
  | queryRef {as} : Base as → Path (V as .i32) → Query (V as) → Op as .i32
  | putRef {as} : Base as → Path (V as .i32) → Write (V as) → Modify → Op as .unit
  | copyRef {as} : Base as → Path (V as .i32) → Base as → Path (V as .i32) → Modify → Op as .unit
  | removeRef {as} : Base as → Path (V as .i32) → V as .i32 → Op as .unit
  | sliceRef {as} : Base as → Path (V as .i32) → Base as → Path (V as .i32) → Oria.Nbt.Slice (V as .i32) → Op as .unit
  | exportRef {as req} : Base as → Path (V as .i32) → Target (V as) req → Query (V as) → Op as .unit
  | literal {t} : Oria.Nbt.Value t → Op [] (.nbt (some t))
  | integer : Op [.i32] (.nbt (some .int))
  | forget {t} : Op [.nbt t] (.nbt none)
  | read {as} : (mode : ReadMode) → (source : Source as) → Op as (mode.code source)
  | write {as t req} : Target (V as) req → Query (V as) → V as (.nbt t) → Op as .i32

/-- Result components demanded by the physical command ABI. -/
@[expose] public def Op.width {as a} : Op as a → Nat
  | .newRef .. | .inspectRef .. | .inspectValue .. | .queryRef .. => 2
  | .putRef .. | .removeRef .. | .copyRef .. | .sliceRef .. | .exportRef .. => 1
  | .literal _ | .integer | .forget => 1
  | .read .. | .write .. => 2

@[expose] public def Op.grade {as a} : Op as a → Grade
  | .newRef .. | .putRef .. | .removeRef .. => writeGrade
  | .inspectRef .. | .queryRef .. => readGrade
  | .inspectValue .. => .failure
  | .copyRef .. | .sliceRef .. => copyGrade
  | .exportRef (req := r) .. => ⟨r, Eff.memoryRead ||| Eff.world ||| Eff.scoreboardRead ||| Eff.random ||| Eff.failure⟩
  | .literal _ | .integer | .forget => .pure
  | .read _ source => source.grade
  | .write (req := r) .. => externalGrade r

/-- Named documents required by an operation. -/
public def Op.globals {as a} : Op as a → Array GlobalRef
  | .inspectRef root .. | .putRef root .. | .removeRef root .. | .exportRef root .. | .queryRef root .. => root.globals
  | .copyRef dst _ src _ _ | .sliceRef dst _ src _ _ => dst.globals ++ src.globals
  | .read _ (.reference root _) => root.globals
  | _ => #[]

end Oria.IR.Nbt
