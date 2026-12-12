module

public import Oria.Nbt.Decode
public import Oria.Nbt.Lemmas
public import Oria.Data.Sealed
import all Oria.Data.Sealed
import Init.LawfulBEqTactics

namespace Oria.Nbt

/-- A finite description of native NBT structure. Fields are required; record readers
may retain additional native fields. Variant payloads use positional NBT lists. -/
public inductive Schema where
  | atom (tag : Tag)
  | boolean
  | enumeration (names : List String)
  | list (element : Schema)
  | record (fields : List (String × Schema))
  | variant (cases : List (String × List Schema))
  deriving Hashable, Repr

/-- The native outer tag determined by a schema. Contents of compound/list tags retain their schema. -/
@[expose, implicit_reducible] public def Schema.tag : Schema → Tag
  | .atom t => t
  | .boolean => .byte
  | .enumeration _ => .string
  | .list _ => .list
  | .record _ | .variant _ => .compound

/- Lean's equality deriving does not support this nested description. The mutually
recursive comparison follows its lists explicitly, as the object-type comparison does. -/
mutual
  private def equal (a b : Schema) : Decidable (a = b) := by
    cases a <;> cases b
    all_goals first | (apply isFalse; intro h; cases h; done) | skip
    · rename_i a b
      exact decidable_of_iff (a = b) (by simp)
    · exact isTrue rfl
    · rename_i a b
      exact decidable_of_iff (a = b) (by simp)
    · rename_i a b
      let _ := equal a b
      exact decidable_of_iff (a = b) (by simp)
    · rename_i a b
      let _ := equalFields a b
      exact decidable_of_iff (a = b) (by simp)
    · rename_i a b
      let _ := equalCases a b
      exact decidable_of_iff (a = b) (by simp)
  termination_by sizeOf a

  private def equalFields (a b : List (String × Schema)) : Decidable (a = b) := by
    cases a with
    | nil => cases b <;> simp <;> infer_instance
    | cons x xs => cases b with
      | nil => exact isFalse (by intro h; cases h)
      | cons y ys =>
        let _ := equal x.2 y.2
        let _ := equalFields xs ys
        exact decidable_of_iff (x.1 = y.1 ∧ x.2 = y.2 ∧ xs = ys) (by simp [Prod.ext_iff, and_assoc])
  termination_by sizeOf a
  decreasing_by all_goals simp_wf; cases x; simp_all; omega

  private def equalTypes (a b : List Schema) : Decidable (a = b) := by
    cases a with
    | nil => cases b <;> simp <;> infer_instance
    | cons x xs => cases b with
      | nil => exact isFalse (by intro h; cases h)
      | cons y ys =>
        let _ := equal x y
        let _ := equalTypes xs ys
        exact decidable_of_iff (x = y ∧ xs = ys) (by simp)
  termination_by sizeOf a

  private def equalCases (a b : List (String × List Schema)) : Decidable (a = b) := by
    cases a with
    | nil => cases b <;> simp <;> infer_instance
    | cons x xs => cases b with
      | nil => exact isFalse (by intro h; cases h)
      | cons y ys =>
        let _ := equalTypes x.2 y.2
        let _ := equalCases xs ys
        exact decidable_of_iff (x.1 = y.1 ∧ x.2 = y.2 ∧ xs = ys) (by simp [Prod.ext_iff, and_assoc])
  termination_by sizeOf a
  decreasing_by all_goals simp_wf; cases x; simp_all; omega
end

public instance : DecidableEq Schema := private_decl% equal
public instance : BEq Schema := ⟨fun a b => decide (a = b)⟩
public instance : LawfulBEq Schema where
  rfl := by intro a; exact decide_eq_true rfl
  eq_of_beq := by intro a b h; exact of_decide_eq_true h

/-- A codec issued for this source type and schema. Its implementation stays opaque
to clients; the schema itself is available to type inference. -/
public structure Codec (a : Type) (schema : Schema) where
  private mk ::
  encoder : ToNbt a
  decoder : FromNbt a
  roundTrip (x : a) : @FromNbt.fromNbt a decoder (@ToNbt.toNbt a encoder x) = .ok x
  outer (x : a) : (@ToNbt.toNbt a encoder x).1 = schema.tag

private def certify {a : Type} (schema : Schema) [e : ToNbt a] [d : FromNbt a]
    (law : ∀ x : a, FromNbt.fromNbt (ToNbt.toNbt x) = .ok x)
    (tag : ∀ x : a, (ToNbt.toNbt x).1 = schema.tag) : Codec a schema :=
  ⟨e, d, law, tag⟩

/-- A transparent schema paired with the codec certified specifically for it. -/
public class Repr (a : Type) where
  schema : Schema
  codec : Codec a schema

public instance Repr.toToNbt {a : Type} [r : Repr a] : ToNbt a := r.codec.encoder
public instance Repr.toFromNbt {a : Type} [r : Repr a] : FromNbt a := r.codec.decoder

/-- Encoding followed by decoding recovers the original host value. -/
public theorem Repr.roundTrip {a : Type} [r : Repr a] (x : a) :
    @FromNbt.fromNbt a r.toFromNbt (@ToNbt.toNbt a r.toToNbt x) = .ok x := r.codec.roundTrip x

/-- A snapshot's indexed tag agrees with every encoding issued by its source representation. -/
public theorem Repr.encoded_tag {a : Type} [r : Repr a] (x : a) :
    (@ToNbt.toNbt a r.toToNbt x).1 = r.schema.tag := r.codec.outer x

/-- Nominal source type of an immutable snapshot taken through a trusted schema.
Its object representation is the ordinary, tagged NBT pointer. -/
public structure Snapshot (a : Type) [Repr a] where
  private mk ::

/-- A derived record field and its laws for reading and updating a decoded native record. -/
public structure Field (a b : Type) [Repr a] [Repr b] where
  private mk ::
  /-- The field's native compound key. -/
  key : Key
  /-- The corresponding host projection. -/
  get : a → b
  /-- Rebuild the host record with a replacement for this field. -/
  set : a → b → a
  /-- Replacing the field with its current value leaves the record unchanged. -/
  set_get (v : a) : set v (get v) = v
  /-- The updated field reads back the supplied value. -/
  get_set (v : a) (w : b) : get (set v w) = w
  /-- A later replacement of this field determines its value. -/
  set_set (v : a) (w z : b) : set (set v w) z = set v z
  /-- A successfully decoded owner supplies the actual field's decoded value. -/
  read (raw : Any) (v : a) (ok : FromNbt.fromNbt raw = .ok v) :
    ∃ fs, Decode.record raw = .ok fs ∧ Decode.field fs key.text = .ok (get v)
  /-- A native update with the corresponding field lookup semantics decodes to the
  host update, including when the owner contains additional native fields. -/
  write (raw raw' value : Any) (v : a) (w : b) (fs fs' : Std.HashMap String Any)
    (before : Decode.record raw = .ok fs) (after : Decode.record raw' = .ok fs')
    (replaced : ∀ k, fs'[k]? = if k = key.text then some value else fs[k]?)
    (view : FromNbt.fromNbt raw = .ok v) (word : FromNbt.fromNbt value = .ok w) :
    FromNbt.fromNbt raw' = .ok (set v w)

/-- An owned mutable native document. Object code carries a handle; native contents stay
in the invocation arena. Construction and mutation use typed NBT operations. -/
public structure Ref (a : Type) [Repr a] where
  private mk ::

/-- A singular schema-directed selection. Its index carrier is chosen by the stage. -/
public structure Access (i : Type) (a b : Type) [Repr a] [Repr b] where
  private mk ::
  private segments : Sealed (a, b) (List (PathSegment i))

namespace Access

public def root {i a : Type} [Repr a] : Access i a a := private_decl% ⟨Sealed.mk []⟩

public def field {i a b : Type} [Repr a] [Repr b] (f : Field a b) : Access i a b :=
  private_decl% ⟨Sealed.mk [.key f.key]⟩

public def «then» {i a b c : Type} [Repr a] [Repr b] [Repr c]
    (p : Access i a b) (q : Access i b c) : Access i a c :=
  private_decl% ⟨Sealed.mk (p.segments.get ++ q.segments.get)⟩

set_option backward.privateInPublic true in
@[noinline] private def raw {i a b : Type} [Repr a] [Repr b]
    (p : Access i a b) : List (PathSegment i) :=
  p.segments.get

end Access

public instance {t : Tag} : Repr (Value t) := ⟨.atom t, private_decl% certify _ (from_to_value) (fun _ => rfl)⟩

/-- The schema-directed codec for a raw tagged value preserves its source tree. -/
@[simp] public theorem Repr.value_encode {t : Tag} (v : Value t) :
    @ToNbt.toNbt (Value t) Repr.toToNbt v = ⟨t, v⟩ := private_decl% rfl

/-- Decoding a raw value of the expected tag returns its native contents. -/
@[simp] public theorem Repr.value_decode {t : Tag} (v : Value t) :
    @FromNbt.fromNbt (Value t) Repr.toFromNbt ⟨t, v⟩ = Except.ok v := by
  rw [← Repr.value_encode v]
  exact Repr.roundTrip v

public instance : Repr Int8 := ⟨.atom .byte, private_decl% certify _ (from_to_int8) (fun _ => rfl)⟩

public instance : Repr Int16 := ⟨.atom .short, private_decl% certify _ (from_to_int16) (fun _ => rfl)⟩

public instance : Repr Int32 := ⟨.atom .int, private_decl% certify _ (from_to_int32) (fun _ => rfl)⟩

/-- The integer view accepts precisely an IntTag. -/
public theorem Repr.int32_decode (raw : Any) :
    (@FromNbt.fromNbt Int32 Repr.toFromNbt raw).toOption = match raw with
      | ⟨.int, .int n⟩ => some n
      | _ => none := private_decl% (by obtain ⟨_, v⟩ := raw; cases v <;> rfl)

public instance : Repr Int64 := ⟨.atom .long, private_decl% certify _ (from_to_int64) (fun _ => rfl)⟩

public instance : Repr Float32 := ⟨.atom .float, private_decl% certify _ (from_to_float32) (fun _ => rfl)⟩

public instance : Repr Float := ⟨.atom .double, private_decl% certify _ (from_to_float) (fun _ => rfl)⟩

public instance : Repr String := ⟨.atom .string, private_decl% certify _ (from_to_string) (fun _ => rfl)⟩

public instance : Repr Bool := ⟨.boolean, private_decl% certify _ (from_to_bool) (fun _ => rfl)⟩

public instance : Repr Unit := ⟨.record [], private_decl% certify _ (from_to_unit) (fun _ => rfl)⟩

public instance {a : Type} [r : Repr a] : Repr (Array a) := ⟨.list r.schema, private_decl% certify _ (from_to_array r.roundTrip) (fun _ => rfl)⟩

/-- A host array encodes as an ordered ListTag of its element codec's values. -/
public theorem Repr.array_encode {a : Type} [r : Repr a] (xs : Array a) :
    @ToNbt.toNbt (Array a) Repr.toToNbt xs =
      ⟨.list, .list (Values.ofValues (xs.map (@ToNbt.toNbt a r.toToNbt)))⟩ := private_decl% rfl

/-- The array codec of typed storage reads native elements in their original order. -/
public theorem Repr.array_decode {a : Type} [Repr a] (raw : Any) :
    (@FromNbt.fromNbt (Array a) Repr.toFromNbt raw).toOption = match raw with
      | ⟨.list, .list vs⟩ => ((Decode.values vs).mapM
          (fun v => (@FromNbt.fromNbt a Repr.toFromNbt v).toOption)).map List.toArray
      | _ => none := private_decl% Decode.array_toOption raw

public instance {a : Type} [r : Repr a] : Repr (List a) := ⟨.list r.schema, private_decl% certify _ (from_to_list r.roundTrip) (fun _ => rfl)⟩

public instance {a : Type} [r : Repr a] : Repr (Option a) :=
  ⟨.variant [("none", []), ("some", [r.schema])],
    private_decl% certify _ (from_to_option r.roundTrip) (by intro x; cases x <;> rfl)⟩

public def Access.at {i a b : Type} [Repr a] [Repr b]
    (p : Access i a (Array b)) (index : i) : Access i a b :=
  private_decl% ⟨Sealed.mk (p.segments.get ++ [.index index])⟩

@[simp] private theorem Access.raw_root {i a : Type} [Repr a] : (root : Access i a a).raw = [] :=
  Sealed.get_mk _

@[simp] private theorem Access.raw_field {i a b : Type} [Repr a] [Repr b] (f : Field a b) :
    (field f : Access i a b).raw = [.key f.key] := Sealed.get_mk _

@[simp] private theorem Access.raw_then {i a b c : Type} [Repr a] [Repr b] [Repr c]
    (p : Access i a b) (q : Access i b c) : (p.then q).raw = p.raw ++ q.raw := Sealed.get_mk _

@[simp] private theorem Access.raw_at {i a b : Type} [Repr a] [Repr b] (p : Access i a (Array b)) (j : i) :
    (p.at j).raw = p.raw ++ [.index j] := Sealed.get_mk _

public instance {i a b : Type} [Repr a] [Repr b] : Coe (Field a b) (Access i a b) :=
  ⟨Access.field⟩

public def Field.at {i a b : Type} [Repr a] [Repr b]
    (p : Field a (Array b)) (index : i) : Access i a b := (Access.field p).at index

end Oria.Nbt
