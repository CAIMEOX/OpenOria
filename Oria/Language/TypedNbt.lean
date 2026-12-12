module

public import Oria.Language.Nbt
public import Oria.Language.NbtGlobal
public import Oria.Nbt.Description
import all Oria.Language.Builder
import all Oria.Nbt.Description

namespace Oria.Nbt

open Oria.IR

/-- A schema-directed mutable location chosen while constructing the program.
Arena handles and registered globals share the same native operations. -/
public inductive Location (a : Type) [Repr a] where
  | arena : Val (Ref a) → Location a
  | global : Global a → Location a

/-- The receiver determines both the native content type and its representation.
Lean coercions require the target's dependent parameters first; output parameters here
also support root selections whose content type is inferred entirely from the receiver. -/
public class ToLocation (l : Type) (a : outParam Type) (r : outParam (Repr a)) where
  toLocation : l → @Location a r

public instance {a : Type} [r : Repr a] : ToLocation (Val (Ref a)) a r := ⟨.arena⟩
public instance {a : Type} [r : Repr a] : ToLocation (Global a) a r := ⟨.global⟩
public instance {a : Type} [r : Repr a] : ToLocation (Location a) a r := ⟨id⟩

/-- Native write sources. A snapshot retains its source schema even when two records share a tag. -/
public inductive Source : (a : Type) → [Repr a] → Type 1 where
  | literal {a : Type} [Repr a] : a → Source a
  | i32 : Val Int32 → Source Int32
  | snapshot {a : Type} [r : Repr a] {k : Region} : Val (Snapshot a) k → @Source a r
  /-- Copy a known native tag into a destination accepting every value of precisely that tag.
  Structured records, variants, booleans and homogeneous lists require their stronger schema. -/
  | native {a : Type} [r : Repr a] {t : Tag} {k : Region} (v : Val (Data (some t)) k)
      (compatible : r.schema = .atom t := by rfl) : @Source a r
  /-- Pre-escaped SNBT string contents, joined inside one quoted native value. A malformed escape fails. -/
  | quoted : List (Val (Data (some .string))) → Source String

private def source : {a : Type} → {r : Repr a} → @Source a r → IR.Nbt.Write EncodedVal
  | _, _, @Source.literal _ r value => .literal (@ToNbt.toNbt _ r.toToNbt value)
  | _, _, .i32 value => .i32 (value : EncodedVal .i32)
  | _, r, @Source.snapshot _ _ _ v => .snapshot (s := r.schema) (v : EncodedVal (.snapshot r.schema))
  | _, _, @Source.native _ _ t _ v _ => .tagged (t := t) (v : EncodedVal (.nbt (some t)))
  | _, _, .quoted xs => .quoted (xs.map fun (x : Val (Data (some .string))) => (x : EncodedVal (.nbt (some .string))))

private def base {a : Type} [r : Repr a] : Location a →
    (as : List ObjTy) × IR.Nbt.Base as × Args EncodedVal as
  | .arena root => ⟨[.nbtRef r.schema], .arena .head, .cons (root : EncodedVal (.nbtRef r.schema)) .nil⟩
  | .global root => ⟨[], .global root.definition.ref, .nil⟩

/-- Capture the address and indices once, retaining their separate semantic roles. -/
private def selection {a b : Type} [Repr a] [r : Repr b]
    (root : Location a) (p : Access (Val Int32) a b) :
    (as : List ObjTy) × IR.Nbt.Base as × IR.Nbt.Path (Scope.Var Unit as .i32) × Args EncodedVal as :=
  let p := (IR.Nbt.Path.ofSegments r.schema (Access.raw p)).map
    (fun (v : Val Int32) => (v : EncodedVal .i32))
  let ⟨as, root, xs⟩ := base root
  let ⟨bs, p, ys⟩ := IR.Nbt.abstractPath p
  ⟨as ++ bs, root.rename (Scope.Renaming.appendLeft Unit as bs),
    p.map (fun x => x.weakenMany as), xs.append ys⟩

/-- Allocate an owned native document in the logical invocation's arena. -/
public def alloc {a : Type} [r : Repr a] (value : a) : Prog IR.Nbt.writeGrade (Ref a) :=
  private_decl% perform (.memory (.nbt (.newRef r.schema (ToNbt.toNbt value))) .nil)

/-- Copy one typed selection into an immutable invocation-local snapshot. Later writes
leave it unchanged. A missing selection uses Failure; the snapshot may be persisted. -/
public def snapshot {l a b : Type} [r : Repr a] [Repr b] [ToLocation l a r]
    (root : l) (p : Access (Val Int32) a b) : Prog IR.Nbt.readGrade (Snapshot b) :=
  private_decl% (match selection (ToLocation.toLocation root) p with
  | ⟨_, root, p, values⟩ =>
      perform (.memory (.nbt (.read .one (.reference root {p with schema := (Repr.schema (a := b))}))) (values.map revealEncoded)))

private def inspect {a b : Type} [Repr a] [Repr b]
    (root : Location a) (p : Access (Val Int32) a b) (numeric : Bool) : Prog IR.Nbt.readGrade Int32 :=
  match selection root p with
  | ⟨_, root, p, values⟩ =>
      perform (.memory (.nbt (.inspectRef root p numeric)) (values.map revealEncoded))

/-- Read an I32 field or element directly into the scalar computation domain. -/
public def readI32 {l a : Type} [r : Repr a] [ToLocation l a r]
    (root : l) (p : Access (Val Int32) a Int32) : Prog IR.Nbt.readGrade Int32 :=
  private_decl% inspect (ToLocation.toLocation root) p true

/-- Measure a native list without creating a snapshot. -/
public def length {l a b : Type} [r : Repr a] [Repr b] [ToLocation l a r]
    (root : l) (p : Access (Val Int32) a (Array b)) : Prog IR.Nbt.readGrade Int32 :=
  private_decl% inspect (ToLocation.toLocation root) p false

private def put {a b c : Type} [Repr a] [Repr b] [Repr c]
    (root : Location a) (p : Access (Val Int32) a b) (value : Source c) (mode : IR.Nbt.Modify) :
    Prog IR.Nbt.writeGrade Unit :=
  match selection root p, IR.Nbt.abstractWrite (source value) with
  | ⟨as, root, p, xs⟩, ⟨bs, value, ys⟩ =>
      let ρ := Scope.Renaming.appendLeft Unit as bs
      let op := IR.Nbt.Op.putRef (root.rename ρ) (p.map (fun x => ρ x))
        (value.map (fun x => x.weakenMany as)) mode
      perform (.memory (.nbt op) ((xs.append ys).map revealEncoded))

/-- Replace a typed selection using native `data modify ... set` semantics. An unchanged
value or an invalid list index uses Failure. Missing compound keys are created; negative
indices count from the end of a list. The native changed-target count is discarded. -/
public def set {l a b : Type} [r : Repr a] [Repr b] [ToLocation l a r]
    (root : l) (p : Access (Val Int32) a b) (value : Source b) : Prog IR.Nbt.writeGrade Unit :=
  private_decl% put (ToLocation.toLocation root) p value .set

/-- Append one element to a typed native list. -/
public def append {l a b : Type} [r : Repr a] [Repr b] [ToLocation l a r]
    (root : l) (p : Access (Val Int32) a (Array b)) (value : Source b) : Prog IR.Nbt.writeGrade Unit :=
  private_decl% put (ToLocation.toLocation root) p value .append

/-- Replace a typed native list with the empty list. An already empty list uses Failure.
Missing compound keys are created according to native `data modify ... set` semantics. -/
public def clear {l a b : Type} [r : Repr a] [Repr b] [ToLocation l a r]
    (root : l) (p : Access (Val Int32) a (Array b)) : Prog IR.Nbt.writeGrade Unit :=
  set root p (.literal (#[] : Array b))

/-- Prepend one element to the selected mutable list. -/
public def prepend {l a b : Type} [r : Repr a] [Repr b] [ToLocation l a r]
    (root : l) (p : Access (Val Int32) a (Array b)) (value : Source b) : Prog IR.Nbt.writeGrade Unit :=
  private_decl% put (ToLocation.toLocation root) p value .prepend

private def transfer {a b c d : Type} [Repr a] [Repr b] [Repr c] [Repr d]
    (dst : Location a) (p : Access (Val Int32) a b)
    (src : Location c) (q : Access (Val Int32) c d) (mode : IR.Nbt.Modify) : Prog IR.Nbt.copyGrade Unit :=
  match selection dst p, selection src q with
  | ⟨as, dst, p, xs⟩, ⟨bs, src, q, ys⟩ =>
      let left := Scope.Renaming.appendLeft Unit as bs
      let right := Scope.Renaming.appendRight Unit as bs
      let op := IR.Nbt.Op.copyRef (dst.rename left) (p.map (fun x => left x))
        (src.rename right) (q.map (fun x => right x)) mode
      perform (.memory (.nbt op) ((xs.append ys).map revealEncoded))

/-- Copy equal-typed selections with native `data modify ... set from` semantics.
An unchanged destination, a missing source, or an invalid destination uses Failure.
Missing destination compound keys are created, and the changed-target count is discarded. -/
public def copy {l m a b c : Type} [r : Repr a] [Repr b] [s : Repr c]
    [ToLocation l a r] [ToLocation m c s]
    (dst : l) (p : Access (Val Int32) a b)
    (src : m) (q : Access (Val Int32) c b) : Prog IR.Nbt.copyGrade Unit :=
  private_decl% transfer (ToLocation.toLocation dst) p (ToLocation.toLocation src) q .set

/-- Append one selected native value to a list with the same element type. -/
public def appendFrom {l m a b c : Type} [r : Repr a] [Repr b] [s : Repr c]
    [ToLocation l a r] [ToLocation m c s]
    (dst : l) (p : Access (Val Int32) a (Array b))
    (src : m) (q : Access (Val Int32) c b) : Prog IR.Nbt.copyGrade Unit :=
  private_decl% transfer (ToLocation.toLocation dst) p (ToLocation.toLocation src) q .append

/-- Prepend one selected element, preserving its native contents. -/
public def prependFrom {l m a b c : Type} [r : Repr a] [Repr b] [s : Repr c]
    [ToLocation l a r] [ToLocation m c s] (dst : l) (p : Access (Val Int32) a (Array b))
    (src : m) (q : Access (Val Int32) c b) : Prog IR.Nbt.copyGrade Unit :=
  private_decl% transfer (ToLocation.toLocation dst) p (ToLocation.toLocation src) q .prepend

/-- Append all selected source elements in order. An empty source or a missing selection fails. -/
public def appendAll {l m a b c : Type} [r : Repr a] [Repr b] [s : Repr c]
    [ToLocation l a r] [ToLocation m c s] (dst : l) (p : Access (Val Int32) a (Array b))
    (src : m) (q : Access (Val Int32) c (Array b)) : Prog IR.Nbt.copyGrade Unit :=
  private_decl% transfer (ToLocation.toLocation dst) p (ToLocation.toLocation src) q .appendAll

/-- Count the UTF-16 code units of a selected native string. -/
public def stringLength {l a : Type} [r : Repr a] [ToLocation l a r] (root : l)
    (p : Access (Val Int32) a String) : Prog IR.Nbt.readGrade Int32 :=
  private_decl% inspect (ToLocation.toLocation root) p false

private def locationOperands {a b : Type} [Repr a] [Repr b] (root : Location a) (p : Access (Val Int32) a b) :
    IR.Nbt.Operands EncodedVal (fun as => IR.Nbt.Base as × IR.Nbt.Path (IR.Nbt.V as .i32)) :=
  let ⟨_, b, p, xs⟩ := selection root p
  ⟨xs, fun ρ => (b.rename ρ, p.map (fun i => ρ i))⟩

/-- Remove one element at a signed native list index. Subsequent elements shift left. -/
public def remove {l a b : Type} [r : Repr a] [Repr b] [ToLocation l a r] (root : l)
    (p : Access (Val Int32) a (Array b)) (i : Val Int32) : Prog IR.Nbt.writeGrade Unit :=
  private_decl% (
    let loc := locationOperands (ToLocation.toLocation root) p
    let ⟨as, (b, q), xs⟩ := loc.run
    let lift := (Scope.Renaming.id Unit as).weaken ObjTy.i32
    let shifted := q.map (fun (j : IR.Nbt.V as .i32) => lift j)
    let op : IR.Nbt.Op (ObjTy.i32 :: as) .unit := .removeRef (b.rename lift) shifted .head
    perform (.memory (.nbt op) (.cons (reveal i) (xs.map revealEncoded))))

/-- Replace a string with a native UTF-16 slice, using Minecraft's half-open bounds
and changed-target success. Sources are read before updating the destination. -/
public def sliceString {l m a c : Type} [r : Repr a] [s : Repr c] [ToLocation l a r] [ToLocation m c s]
    (dst : l) (p : Access (Val Int32) a String) (src : m) (q : Access (Val Int32) c String)
    (range : Slice (Val Int32)) : Prog IR.Nbt.copyGrade Unit := private_decl% (
  let d := locationOperands (ToLocation.toLocation dst) p
  let s := locationOperands (ToLocation.toLocation src) q
  let ⟨_, interval, is⟩ := IR.Nbt.abstractSlice (range.map (fun (i : Val Int32) => (i : EncodedVal .i32)))
  let slice : IR.Nbt.Operands EncodedVal (fun as => Slice (IR.Nbt.V as .i32)) := ⟨is, fun ρ => interval.map (fun i => ρ i)⟩
  let both := IR.Nbt.Operands.zipWith (fun x y => (x,y)) d s
  let pack := IR.Nbt.Operands.zipWith (fun x y => (x,y)) both slice
  let ⟨_, (((dst,p),(src,q)), range), xs⟩ := pack.run
  perform (.memory (.nbt (.sliceRef dst p src q range)) (xs.map revealEncoded)))

@[inline] private def inspectAt {a b : Type} [Repr a] [Repr b] (root : Location a) (p : Access (Val Int32) a b)
    (q : IR.Nbt.Query EncodedVal) : Prog IR.Nbt.readGrade Int32 :=
  let base := locationOperands root p
  let ⟨_, ((b,p), query), xs⟩ := (IR.Nbt.Operands.zipWith (fun x y => (x,y)) base q.capture).run
  perform (.memory (.nbt (.queryRef b p query)) (xs.map revealEncoded))

@[inline] private def exportTo {a b : Type} [Repr a] [Repr b] {req} (root : Location a) (p : Access (Val Int32) a b)
    (target : IR.Nbt.Target EncodedVal req) (q : IR.Nbt.Query EncodedVal) :
    Prog ⟨req, Eff.memoryRead ||| Eff.world ||| Eff.scoreboardRead ||| Eff.random ||| Eff.failure⟩ Unit :=
  let both := IR.Nbt.Operands.zipWith (fun x y => (x,y)) target.capture q.capture
  let ⟨_, ((b,p), (t,q)), xs⟩ := (IR.Nbt.Operands.zipWith (fun x y => (x,y))
    (locationOperands root p) both).run
  perform (.memory (.nbt (.exportRef b p t q)) (xs.map revealEncoded))

end Oria.Nbt
