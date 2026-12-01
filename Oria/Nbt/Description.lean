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

/-- One source type's native representation and its host codec law. -/
public class Repr (a : Type) extends ToNbt a, FromNbt a where
  private mk ::
  schema : Schema
  roundTrip (v : a) : fromNbt (toNbt v) = Except.ok v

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

public instance {t : Tag} : Repr (Value t) := private_decl% ⟨.atom t, from_to_value⟩

public instance : Repr Int8 := private_decl% ⟨.atom .byte, from_to_int8⟩

public instance : Repr Int16 := private_decl% ⟨.atom .short, from_to_int16⟩

public instance : Repr Int32 := private_decl% ⟨.atom .int, from_to_int32⟩

/-- The integer view accepts precisely an IntTag. -/
public theorem Repr.int32_decode (raw : Any) :
    (@FromNbt.fromNbt Int32 Repr.toFromNbt raw).toOption = match raw with
      | ⟨.int, .int n⟩ => some n
      | _ => none := private_decl% (by obtain ⟨_, v⟩ := raw; cases v <;> rfl)

public instance : Repr Int64 := private_decl% ⟨.atom .long, from_to_int64⟩

public instance : Repr Float32 := private_decl% ⟨.atom .float, from_to_float32⟩

public instance : Repr Float := private_decl% ⟨.atom .double, from_to_float⟩

public instance : Repr String := private_decl% ⟨.atom .string, from_to_string⟩

public instance : Repr Bool := private_decl% ⟨.boolean, from_to_bool⟩

public instance : Repr Unit := private_decl% ⟨.record [], from_to_unit⟩

public instance {a : Type} [r : Repr a] : Repr (Array a) :=
  private_decl% ⟨.list r.schema, from_to_array r.roundTrip⟩

/-- The array codec of typed storage reads native elements in their original order. -/
public theorem Repr.array_decode {a : Type} [Repr a] (raw : Any) :
    (@FromNbt.fromNbt (Array a) Repr.toFromNbt raw).toOption = match raw with
      | ⟨.list, .list vs⟩ => ((Decode.values vs).mapM
          (fun v => (@FromNbt.fromNbt a Repr.toFromNbt v).toOption)).map List.toArray
      | _ => none := private_decl% Decode.array_toOption raw

public instance {a : Type} [r : Repr a] : Repr (List a) :=
  private_decl% ⟨.list r.schema, from_to_list r.roundTrip⟩

public instance {a : Type} [r : Repr a] : Repr (Option a) := private_decl%
  ⟨.variant [("none", []), ("some", [r.schema])], from_to_option r.roundTrip⟩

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
