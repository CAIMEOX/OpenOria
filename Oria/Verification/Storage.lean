module

public import Oria.Verification
public import Oria.Language.NbtGlobal
import Std.Data.TreeMap.Lemmas
import Lean.Data.Lsp.Utf16

set_option doc.verso true
set_option linter.missingDocs true

namespace Oria.Verification

open Oria.IR

/-- Physical identity of a registered native document, relative to the pack namespace.
Schemas do not participate in alias identity. Registered roots are disjoint as required
by {lit}`Datapack.Spec.check`. -/
public structure StorageKey where
  /-- Storage name within the current pack. -/
  storage : Datapack.ResourcePath
  /-- Field path from the command-storage root. -/
  root : Nbt.Path
  deriving DecidableEq

/-- The logical key of a typed global. -/
@[expose] public def StorageKey.ofGlobal {A : Type} [Nbt.Repr A] (g : Nbt.Global A) : StorageKey :=
  ⟨g.definition.ref.storage, g.definition.ref.path⟩

/-- Pack-relative score identity shared by lowering, alias analysis and the logical store. -/
public abbrev ScoreKey := IR.Score.Key

/-- Initialized native state of a pack. Mutable managed scores have total word
observations, independently of registered NBT documents and the client world. -/
public structure Store (W : Type := Unit) where
  /-- The native tag at each registered document root. -/
  docs : StorageKey → Option Nbt.Any
  /-- All additional state abstracted by the application. -/
  world : W
  /-- Contents of initialized mutable score slots. A client supplies the post-load state. -/
  scores : ScoreKey → Int32 := fun _ => 0

/-- A raw key replacement updates only one registered document. -/
@[expose] public def Store.put {W : Type} (s : Store W) (k : StorageKey) (v : Nbt.Any) : Store W :=
  { s with docs := fun p => if p = k then some v else s.docs p }

/-- NBT replacement leaves all score words unchanged. -/
@[simp] public theorem Store.scores_put {W : Type} (s : Store W) (k : StorageKey) (v : Nbt.Any) :
    (s.put k v).scores = s.scores := rfl

/-- Updating a physical managed score changes only the cell with this key. -/
@[expose] public def Store.putScore {W : Type} (s : Store W) (k : ScoreKey) (v : Int32) : Store W :=
  {s with scores := fun j => if j = k then v else s.scores j}

/-- Read a document using its declared host decoder. Missing and malformed values are absent. -/
@[expose] public def Store.view {W A : Type} [Nbt.Repr A] (s : Store W) (g : Nbt.Global A) : Option A :=
  s.docs (.ofGlobal g) >>= fun v => (Nbt.FromNbt.fromNbt v).toOption

mutual
  private def canonical : {t : Nbt.Tag} → Nbt.Value t → Nbt.Value t
    | _, .compound fs => .compound ((canonicalFields fs).foldr
        (fun k ⟨_, v⟩ rest => .cons ⟨k⟩ v rest) .nil)
    | _, .list vs => .list (canonicalValues vs)
    | _, v => v

  -- The tail contains later writes. Ordered traversal emits each surviving key once.
  private def canonicalFields : Nbt.Fields → Std.TreeMap String Nbt.Any
    | .nil => ∅
    | .cons k v fs => (canonicalFields fs).insertIfNew k.text ⟨_, canonical v⟩

  private def canonicalValues : Nbt.Values → Nbt.Values
    | .nil => .nil
    | .cons v vs => .cons (canonical v) (canonicalValues vs)
end

/-- Native contents of a host NBT tree. Compound keys take their final occurrence at
each depth and are emitted in key order. Lists preserve order and all tags retain their width. -/
@[expose] public def nativeTag (v : Nbt.Any) : Nbt.Any := private_decl% ⟨v.1, canonical v.2⟩

/-- A later occurrence of a compound key shadows the preceding binding before
canonicalization, regardless of the tags or values of the two bindings. -/
public theorem nativeTag_shadow {t u : Nbt.Tag} (k : Nbt.Key) (v : Nbt.Value t) (w : Nbt.Value u) (fs : Nbt.Fields) :
    nativeTag ⟨.compound, .compound (.cons k v (.cons k w fs))⟩ =
      nativeTag ⟨.compound, .compound (.cons k w fs)⟩ := private_decl% (by
  apply congrArg (fun f : Nbt.Value .compound => (⟨.compound, f⟩ : Nbt.Any))
    (a₁ := canonical (.compound (.cons k v (.cons k w fs))))
    (a₂ := canonical (.compound (.cons k w fs)))
  rw [canonical, canonical]
  apply congrArg Nbt.Value.compound
  apply Std.TreeMap.Equiv.foldr_eq
  apply Std.TreeMap.Equiv.of_forall_constGet?_eq
  intro j
  simp [canonicalFields, Std.TreeMap.getElem?_insertIfNew])

/-- A one-field compound contains the normalized value at that key. -/
@[simp] public theorem nativeTag_field (k : Nbt.Key) (v : Nbt.Any) :
    nativeTag ⟨.compound, .compound (.cons k v.2 .nil)⟩ =
      ⟨.compound, .compound (.cons k (nativeTag v).2 .nil)⟩ := private_decl% (by cases k; cases v; rfl)

/-- Normalization descends into each element of a native list. -/
@[simp] public theorem nativeTag_element (v : Nbt.Any) :
    nativeTag ⟨.list, .list (.cons v.2 .nil)⟩ =
      ⟨.list, .list (.cons (nativeTag v).2 .nil)⟩ := private_decl% (by cases v; rfl)

private abbrev Entries := List (String × Nbt.Any)
private def packed (xs : Entries) : Nbt.Fields :=
  xs.foldr (fun kv rest => .cons ⟨kv.1⟩ kv.2.2 rest) .nil
private theorem keys_packed (xs : Entries) (k : String) :
    k ∈ canonicalFields (packed xs) ↔ k ∈ xs.map Prod.fst := by
  induction xs with
  | nil => simp [packed, canonicalFields]
  | cons a xs ih =>
    change k ∈ (canonicalFields (packed xs)).insertIfNew a.1 (nativeTag a.2) ↔ k ∈ a.1 :: xs.map Prod.fst
    rw [Std.TreeMap.mem_insertIfNew, Std.compare_eq_iff_eq, ih, List.mem_cons, eq_comm (a := a.1)]
private theorem get_packed {xs : Entries} {k : String} {v : Nbt.Any}
    (unique : (xs.map Prod.fst).Nodup) (member : (k, v) ∈ xs) :
    (canonicalFields (packed xs))[k]? = some (nativeTag v) := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    obtain ⟨j, w⟩ := a
    simp only [List.map_cons, List.nodup_cons] at unique
    simp only [List.mem_cons] at member
    change ((canonicalFields (packed xs)).insertIfNew j (nativeTag w))[k]? = _
    rcases member with e | mem
    · cases e
      rw [Std.TreeMap.getElem?_insertIfNew, ite_eq_left ⟨Std.compare_eq_iff_eq.mpr rfl, fun h => unique.1 ((keys_packed xs k).mp h)⟩]
    · have diff : j ≠ k := fun same => unique.1 (by rw [same]; exact List.mem_map_of_mem mem)
      simpa [Std.TreeMap.getElem?_insertIfNew, Std.compare_eq_iff_eq, diff] using ih unique.2 mem

private theorem repack (m : Std.TreeMap String Nbt.Any)
    (fixed : ∀ (k : String) (x : Nbt.Any), m[k]? = some x → nativeTag x = x) :
    (canonicalFields (packed m.toList)).Equiv m := by
  apply Std.TreeMap.Equiv.of_forall_constGet?_eq
  intro k
  cases h : m[k]? with
  | some v =>
    rw [get_packed (by simpa only [Std.TreeMap.map_fst_toList_eq_keys] using (Std.TreeMap.nodup_keys (t := m)))
      (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr h), fixed _ _ h]
  | none =>
    have empty : k ∉ m := by simp [Std.TreeMap.mem_iff_isSome_getElem?, h]
    have absent : k ∉ canonicalFields (packed m.toList) := by
      simp [keys_packed,Std.TreeMap.map_fst_toList_eq_keys, empty]
    exact Std.TreeMap.getElem?_eq_none absent
private theorem compound_fixed (m : Std.TreeMap String Nbt.Any)
    (h : ∀ (k : String) (x : Nbt.Any), m[k]? = some x → nativeTag x = x) :
    canonical (.compound (m.foldr (fun k x fs => .cons ⟨k⟩ x.2 fs) .nil)) =
      .compound (m.foldr (fun k x fs => .cons ⟨k⟩ x.2 fs) .nil) := by
  rw [canonical]
  apply congrArg Nbt.Value.compound
  apply Std.TreeMap.Equiv.foldr_eq
  rw [Std.TreeMap.foldr_eq_foldr_toList]
  exact repack m h

mutual
  private theorem fixedVal : {t : Nbt.Tag} → (v : Nbt.Value t) → canonical (canonical v) = canonical v
    | _, .compound fs => by
        rw [canonical.eq_1 fs]
        exact compound_fixed _ (fixedFields fs)
    | _, .list vs => by simp only [canonical.eq_2, fixedValues vs]
    | _, .int _ | _, .long _ | _, .short _ | _, .byte _ | _, .float _ | _, .double _
    | _, .string _ | _, .intArray _ | _, .byteArray _ | _, .longArray _ => rfl

  private theorem fixedFields : (fs : Nbt.Fields) → ∀ (k : String) (x : Nbt.Any),
      (canonicalFields fs)[k]? = some x → nativeTag x = x
    | .nil, k, x, hit => by simp [canonicalFields] at hit
    | .cons key v rest, k, x, hit => by
      rw [canonicalFields, Std.TreeMap.getElem?_insertIfNew] at hit
      split at hit
      · cases hit
        change (⟨_, canonical (canonical v)⟩ : Nbt.Any) = _
        rw [fixedVal v]
      · exact fixedFields rest k x hit

  private theorem fixedValues : (xs : Nbt.Values) → canonicalValues (canonicalValues xs) = canonicalValues xs
    | .nil => rfl
    | .cons v vs => by simp only [canonicalValues, fixedVal v, fixedValues vs]
end

/-- Re-entering the native domain preserves every tag and surviving value. This
makes a snapshot's unchanged-write comparison independent of any earlier materialization. -/
@[simp] public theorem nativeTag_idempotent (v : Nbt.Any) : nativeTag (nativeTag v) = nativeTag v :=
  private_decl% (by
    cases v with | mk t v =>
      change (⟨t, canonical (canonical v)⟩ : Nbt.Any) = _
      rw [fixedVal]
      rfl)

/-- IntTag payloads pass through native normalization unchanged. -/
@[simp] public theorem nativeTag_int (n : Int32) : nativeTag ⟨.int, .int n⟩ = ⟨.int, .int n⟩ :=
  private_decl% rfl

/-- Native equality compares normalized trees, including the terminal value of each
compound key. List positions and distinct numeric tags remain observable. -/
@[expose] public def SameTagValue (x y : Nbt.Any) : Prop := nativeTag x = nativeTag y

/-- Load the declared initial document. This is a model initializer, not an object write. -/
@[expose] public def Store.initialize {W A : Type} [Nbt.Repr A] (s : Store W) (g : Nbt.Global A) : Store W :=
  s.put (.ofGlobal g) (nativeTag g.definition.initial)

/-- The model reads the normalized initial document through its host decoder. In
particular, a field carrying raw compound syntax observes Minecraft's native contents. -/
@[simp] public theorem Store.view_initialize {W A : Type} [Nbt.Repr A]
    (s : Store W) (g : Nbt.Global A) :
    (s.initialize g).view g = (Nbt.FromNbt.fromNbt (nativeTag g.definition.initial)).toOption := by
  simp [Store.initialize, Store.view, Store.put]

/-- Writing a different registered location preserves the typed view of this one. -/
@[simp] public theorem Store.view_put_other {W A : Type} [Nbt.Repr A] (s : Store W)
    (g : Nbt.Global A) {k : StorageKey} (v : Nbt.Any) (different : StorageKey.ofGlobal g ≠ k) :
    (s.put k v).view g = s.view g := by simp [Store.view, Store.put, different]

/-- An interference policy protects precisely the listed physical document identities.
Other documents and the world component may change arbitrarily. -/
@[expose] public def Store.Preserves {W : Type} (privateDoc : StorageKey → Prop) (s t : Store W) : Prop :=
  ∀ k, privateDoc k → t.docs k = s.docs k

/-- Resumption can retain the entire state. -/
public theorem Store.Preserves.refl {W : Type} (privateDoc : StorageKey → Prop) (s : Store W) :
    s.Preserves privateDoc s := fun _ _ => rfl

/-- Checkpoint protection of a document retains every typed property of its view. -/
public theorem Store.Preserves.view_eq {W A : Type} [Nbt.Repr A] {privateDoc : StorageKey → Prop}
    {s t : Store W} {g : Nbt.Global A} (h : s.Preserves privateDoc t) (protectedDoc : privateDoc (.ofGlobal g)) :
    t.view g = s.view g := by simp [Store.view, h _ protectedDoc]

/-- A resumption relation protects the contents of a selected set of score cells.
The caller chooses private cells independently of its NBT and world policies. -/
@[expose] public def Store.PreservesScores {W : Type} (owned : ScoreKey → Prop) (s t : Store W) : Prop :=
  ∀ k, owned k → t.scores k = s.scores k

/-- An unchanged store respects every score ownership policy. -/
public theorem Store.PreservesScores.refl {W : Type} (owned : ScoreKey → Prop) (s : Store W) :
    s.PreservesScores owned s := fun _ _ => rfl

/-- Protected scores retain their contents along a sequence of permitted resumes. -/
public theorem Store.PreservesScores.trans {W : Type} {owned : ScoreKey → Prop} {s t u : Store W}
    (st : s.PreservesScores owned t) (tu : t.PreservesScores owned u) : s.PreservesScores owned u :=
  fun k h => (tu k h).trans (st k h)

private def field (fs : Nbt.Fields) (k : Nbt.Key) : Option Nbt.Any := (Nbt.Decode.fields fs)[k.text]?

@[simp] private theorem field_nil (k : Nbt.Key) : field .nil k = none := by simp [field, Nbt.Decode.fields]

@[simp] private theorem field_cons {tag : Nbt.Tag} (k j : Nbt.Key) (v : Nbt.Value tag) (fs : Nbt.Fields) :
    field (.cons k v fs) j = (field fs j).orElse (fun _ => if k = j then some ⟨_, v⟩ else none) := by
  simp only [field, Nbt.Decode.fields, Std.HashMap.getElem?_insertIfNew, beq_iff_eq]
  by_cases h : k = j
  · subst j
    cases e : (Nbt.Decode.fields fs)[k.text]? <;> simp [Std.HashMap.mem_iff_isSome_getElem?, e]
  · have different : k.text ≠ j.text := by cases k; cases j; simpa using h
    simp [h, different]

private def replaceField : Nbt.Fields → Nbt.Key → Nbt.Any → Nbt.Fields
  | .nil, k, ⟨_, v⟩ => .cons k v .nil
  | .cons k v xs, name, val@⟨_, w⟩ =>
    if k = name ∧ (field xs name).isNone then .cons k w xs
    else .cons k v (replaceField xs name val)

private abbrev elements := Nbt.Decode.values

private def values (xs : List Nbt.Any) : Nbt.Values := xs.foldr (fun ⟨_, v⟩ vs => .cons v vs) .nil

@[simp] private theorem elements_values (xs : List Nbt.Any) : elements (values xs) = xs := by
  induction xs with
  | nil => rfl
  | cons v vs ih =>
    cases v with | mk tag v =>
      change (⟨tag, v⟩ :: elements (values vs)) = ⟨tag, v⟩ :: vs
      rw [ih]

private def index? (n : Nat) (i : Int) : Option Nat :=
  let j := if i < 0 then (n : Int) + i else i
  if 0 ≤ j ∧ j < n then some j.toNat else none

private theorem index_nat (n i : Nat) : index? n (.ofNat i) = if i < n then some i else none := by
  have low : 0 ≤ Int.ofNat i := Int.natCast_nonneg _
  unfold index?
  rw [ite_eq_right (Int.not_lt.mpr low)]
  by_cases h : i < n
  · have high : Int.ofNat i < (n : Int) := Int.ofNat_lt.mpr h
    rw [ite_eq_left ⟨low, high⟩, ite_eq_left h]
    rfl
  · have high : ¬ Int.ofNat i < (n : Int) := fun e => h (Int.ofNat_lt.mp e)
    rw [ite_eq_right (high ∘ And.right), ite_eq_right h]

/-- A resolved singular path. Negative indices count from the end, as in Minecraft. -/
public abbrev Selection := List (Nbt.PathSegment Int)

private def child (v : Nbt.Any) (step : Nbt.PathSegment Int) : Option Nbt.Any :=
  match v, step with
  | ⟨.compound, .compound fs⟩, .key k => field fs k
  | ⟨.list, .list vs⟩, .index i => do
    let xs := elements vs
    let j ← index? xs.length i
    xs[j]?
  | _, _ => none

private def getPath (p : Selection) (v : Nbt.Any) : Option Nbt.Any :=
  match p with
  | [] => some v
  | step :: rest => child v step >>= getPath rest

private theorem getPath_append (p q : Selection) (v : Nbt.Any) :
    getPath (p ++ q) v = getPath p v >>= getPath q := by
  induction p generalizing v with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, getPath]
    cases child v x with
    | none => rfl
    | some a => exact ih a

private def asCompound : Option Nbt.Any → Option Nbt.Fields
  | none => some .nil
  | some ⟨.compound, .compound fs⟩ => some fs
  | _ => none

private def asList : Option Nbt.Any → Option (List Nbt.Any)
  | some ⟨.list, .list vs⟩ => some (elements vs)
  | _ => none

private def putPath (p : Selection) (old : Option Nbt.Any) (v : Nbt.Any) : Option Nbt.Any :=
  match p with
  | [] => some v
  | .key k :: xs => do
    let fs ← asCompound old
    let v ← putPath xs (field fs k) v
    pure ⟨.compound, .compound (replaceField fs k v)⟩
  | .index i :: xs => do
    let vs ← asList old
    let j ← index? vs.length i
    let old ← vs[j]?
    let v ← putPath xs (some old) v
    pure ⟨.list, .list (values (vs.set j v))⟩
  | .all :: _ => none
  | .matching impossible :: _ => nomatch impossible

/-- Select one logical tag. This operation does not allocate an invocation snapshot. -/
@[expose] public def Store.select {W : Type} (s : Store W) (k : StorageKey) (path : Selection) : Option Nbt.Any :=
  private_decl% (s.docs k >>= getPath path)

/-- Selecting a registered document without a suffix observes its entire tag. -/
@[simp] public theorem Store.select_root {W : Type} (s : Store W) (k : StorageKey) :
    s.select k [] = s.docs k := private_decl% (by
  change (s.docs k >>= getPath []) = s.docs k
  cases s.docs k <;> rfl)

/-- A retained native document retains every selection within it. -/
public theorem Store.select_eq_of_docs {W : Type} {s t : Store W} {k : StorageKey}
    (h : t.docs k = s.docs k) (path : Selection) : t.select k path = s.select k path :=
  private_decl% (congrArg (fun doc => doc >>= getPath path) h)

/-- Calculate a singular native replacement. An out-of-range list index or an
incompatible parent has no replacement. The result does not encode command success. -/
@[expose] public def Store.replace {W : Type} (s : Store W) (k : StorageKey) (path : Selection) (v : Nbt.Any) : Option (Store W) :=
  private_decl% ((putPath path (s.docs k) v).map (s.put k))

private theorem field_other (fs : Nbt.Fields) {k j : Nbt.Key} (h : j ≠ k) (v : Nbt.Any) :
    field (replaceField fs k v) j = field fs j := by
  cases v with | mk tag v =>
    cases fs with
    | nil => simp [replaceField, Ne.symm h]
    | cons name data rest =>
      by_cases last : name = k ∧ (field rest k).isNone
      · rw [replaceField, ite_eq_left last, field_cons, field_cons, last.1, ite_eq_right (Ne.symm h), ite_eq_right (Ne.symm h)]
      · simp only [replaceField, ite_eq_right last, field_cons, field_other rest h ⟨tag, v⟩]

/-- A write at one registered key leaves all selections at another key unchanged. -/
public theorem Store.select_replace_other {W : Type} {s t : Store W} {k j : StorageKey}
    {p : Selection} {v : Nbt.Any} (h : s.replace k p v = some t) (different : j ≠ k) (q : Selection) :
    t.select j q = s.select j q := private_decl% (by
  change (putPath p (s.docs k) v).map (s.put k) = some t at h
  cases eq : putPath p (s.docs k) v with
  | none => simp [eq] at h
  | some v =>
    have ht : s.put k v = t := by simpa [eq] using h
    subst t
    change ((s.put k v).docs j >>= getPath q) = (s.docs j >>= getPath q)
    simp [Store.put, different])

/-- Two singular paths diverge at different keys or at different nonnegative list indices.
Negative indices may alias positive indices and are deliberately excluded from this test. -/
public inductive Disjoint : Selection → Selection → Prop where
  | keys {a b : Nbt.Key} {p q : Selection} : a ≠ b → Disjoint (.key a :: p) (.key b :: q)
  | indices {i j : Int} {p q : Selection} : 0 ≤ i → 0 ≤ j → i ≠ j → Disjoint (.index i :: p) (.index j :: q)
  | nested {x : Nbt.PathSegment Int} {p q : Selection} : Disjoint p q → Disjoint (x :: p) (x :: q)

private theorem old_field {old : Option Nbt.Any} {fs : Nbt.Fields} (h : asCompound old = some fs) (k : Nbt.Key) :
    (old >>= (child · (.key k))) = field fs k := by
  cases old with
  | none => cases h; simp
  | some old =>
    rcases old with ⟨t, v⟩
    cases v <;> simp [asCompound] at h
    subst fs
    rfl

private theorem old_index {old : Option Nbt.Any} {vs : List Nbt.Any} (h : asList old = some vs) (i : Int) :
    (old >>= (child · (.index i))) = (index? vs.length i >>= fun j => vs[j]?) := by
  cases old with
  | none => contradiction
  | some old =>
    rcases old with ⟨t, v⟩
    cases v <;> simp [asList] at h
    subst vs
    rfl

private theorem field_self (fs : Nbt.Fields) (k : Nbt.Key) (v : Nbt.Any) :
    field (replaceField fs k v) k = some v := by
  cases v with | mk t v =>
    cases fs with
    | nil => simp [replaceField]
    | cons name x rest =>
      by_cases last : name = k ∧ (field rest k).isNone
      · rw [replaceField, ite_eq_left last, field_cons, last.1]
        cases hit : field rest k with
        | none => simp
        | some _ => simp [hit] at last
      · simp only [replaceField, ite_eq_right last, field_cons, field_self rest k ⟨t, v⟩, Option.orElse_some]

private theorem putPath_select {p : Selection} {old : Option Nbt.Any} {v new : Nbt.Any}
    (h : putPath p old v = some new) : getPath p new = some v := by
  induction p generalizing old new with
  | nil => cases h; rfl
  | cons step p ih =>
    cases step with
    | matching bad => nomatch bad
    | all => simp [putPath] at h
    | key k =>
      cases shape : asCompound old with
      | none => simp [putPath, shape] at h
      | some fs =>
        cases step : putPath p (field fs k) v with
        | none => simp [putPath, shape, step] at h
        | some w =>
          have tag : (⟨.compound, .compound (replaceField fs k w)⟩ : Nbt.Any) = new := by
            simpa [putPath, shape, step] using h
          subst new
          simpa [getPath, child, field_self] using ih step
    | index i =>
      cases shape : asList old with
      | none => simp [putPath, shape] at h
      | some vs =>
        cases lookup : index? vs.length i with
        | none => simp [putPath, shape, lookup] at h
        | some j =>
          cases atIndex : vs[j]? with
          | none => simp [putPath, shape, lookup, atIndex] at h
          | some a =>
            cases step : putPath p (some a) v with
            | none => simp [putPath, shape, lookup, atIndex, step] at h
            | some w =>
              have tag : (⟨.list, .list (values (vs.set j w))⟩ : Nbt.Any) = new := by
                simpa [putPath, shape, lookup, atIndex, step] using h
              subst new
              simpa [getPath, child, elements_values, List.length_set, lookup, List.getElem?_set_self', atIndex]
                using ih step

private theorem putPath_exists {p : Selection} {old : Option Nbt.Any} {a : Nbt.Any}
    (selected : (old >>= getPath p) = some a) (v : Nbt.Any) : ∃ new, putPath p old v = some new := by
  induction p generalizing old with
  | nil => exact ⟨v, rfl⟩
  | cons step p ih =>
    cases old with
    | none => cases selected
    | some parent =>
      rcases parent with ⟨_, parent⟩
      cases step with
      | matching bad => nomatch bad
      | all => cases parent <;> simp [getPath, child] at selected
      | key k =>
        cases parent <;> try (cases selected)
        rename_i fs
        obtain ⟨new, result⟩ := ih (old := field fs k) selected
        exact ⟨⟨.compound, .compound (replaceField fs k new)⟩, by simp [putPath, asCompound, result]⟩
      | index i =>
        cases parent <;> try (cases selected)
        rename_i vs
        cases atIndex : index? (elements vs).length i with
        | none => simp [getPath, child, atIndex] at selected
        | some j =>
          cases existing : (elements vs)[j]? with
          | none => simp [getPath, child, atIndex, existing] at selected
          | some element =>
            have hit : getPath p element = some a := by simpa [getPath, child, atIndex, existing] using selected
            obtain ⟨new, res⟩ := ih (old := some element) hit
            exact ⟨⟨.list, .list (values ((elements vs).set j new))⟩, by
              simp [putPath, asList, atIndex, existing, res]⟩

/-- A native replacement is possible at every currently selected singular location. -/
public theorem Store.replace_of_select {W : Type} {s : Store W} {k : StorageKey} {p : Selection}
    {old : Nbt.Any} (h : s.select k p = some old) (v : Nbt.Any) : ∃ t, s.replace k p v = some t :=
  private_decl% (by
    obtain ⟨new, step⟩ := putPath_exists h v
    refine ⟨s.put k new, ?_⟩
    change (putPath p (s.docs k) v).map (s.put k) = _
    rw [step]
    rfl)

/-- Reading the location just replaced observes exactly the new native tag. -/
public theorem Store.select_replace_self {W : Type} {s t : Store W} {k : StorageKey} {p : Selection}
    {v : Nbt.Any} (h : s.replace k p v = some t) : t.select k p = some v := private_decl% (by
  change (putPath p (s.docs k) v).map (s.put k) = some t at h
  cases eq : putPath p (s.docs k) v with
  | none => simp [eq] at h
  | some w =>
    have : s.put k w = t := by simpa [eq] using h
    subst t
    change ((s.put k w).docs k >>= getPath p) = _
    simpa [Store.put] using putPath_select eq)

private theorem index_ne {n i j : Nat} {a b : Int}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hne : a ≠ b)
    (ai : index? n a = some i) (bi : index? n b = some j) : i ≠ j := by
  unfold index? at ai bi
  simp only [Int.not_lt.mpr ha, Int.not_lt.mpr hb, ite_false] at ai bi
  split at ai <;> split at bi <;> simp_all <;> omega

private theorem children_frame {p q : Selection} (dj : Disjoint q p)
    {old : Option Nbt.Any} {new v : Nbt.Any} (h : putPath p old v = some new) :
    getPath q new = (old >>= getPath q) := by
  induction dj generalizing old new v with
  | @keys a b q p diff =>
    cases shape : asCompound old with
    | none => simp [putPath, shape] at h
    | some fs =>
      cases result : putPath p (field fs b) v with
      | none => simp [putPath, shape, result] at h
      | some newChild =>
        have newTag : (⟨.compound, .compound (replaceField fs b newChild)⟩ : Nbt.Any) = new := by
          simpa [putPath, shape, result] using h
        subst new
        simp only [getPath]
        conv => rhs; rw [← bind_assoc, old_field shape a]
        simp [child, field_other _ diff _]
  | @indices i j q p hi hj diff =>
    cases vals : asList old with
    | none => simp [putPath, vals] at h
    | some vs =>
      cases jx : index? vs.length j with
      | none => simp [putPath, vals, jx] at h
      | some w =>
        cases el : vs[w]? with
        | none => simp [putPath, vals, jx, el] at h
        | some was =>
          cases res : putPath p (some was) v with
          | none => simp [putPath, vals, jx, el, res] at h
          | some replaced =>
            have newTag : (⟨.list, .list (values (vs.set w replaced))⟩ : Nbt.Any) = new := by
              simpa [putPath, vals, jx, el, res] using h
            subst new
            simp only [getPath]
            conv => rhs; rw [← bind_assoc, old_index vals i]
            simp only [child, elements_values, List.length_set]
            cases ix : index? vs.length i with
            | none => rfl
            | some u =>
              change ((vs.set w replaced)[u]? >>= getPath q) = (vs[u]? >>= getPath q)
              rw [List.getElem?_set_ne (index_ne hj hi (Ne.symm diff) jx ix)]
  | @nested x q p _ ih =>
    cases x with
    | matching bad => nomatch bad
    | all => simp [putPath] at h
    | key k =>
      cases shape : asCompound old with
      | none => simp [putPath, shape] at h
      | some fs =>
        cases res : putPath p (field fs k) v with
        | none => simp [putPath, shape, res] at h
        | some replaced =>
          have newTag : (⟨.compound, .compound (replaceField fs k replaced)⟩ : Nbt.Any) = new := by
            simpa [putPath, shape, res] using h
          subst new
          simp only [getPath]
          conv => rhs; rw [← bind_assoc, old_field shape k]
          simp only [child, field_self]
          exact ih res
    | index i =>
      cases vals : asList old with
      | none => simp [putPath, vals] at h
      | some vs =>
        cases ix : index? vs.length i with
        | none => simp [putPath, vals, ix] at h
        | some j =>
          cases el : vs[j]? with
          | none => simp [putPath, vals, ix, el] at h
          | some was =>
            cases res : putPath p (some was) v with
            | none => simp [putPath, vals, ix, el, res] at h
            | some replaced =>
              have newTag : (⟨.list, .list (values (vs.set j replaced))⟩ : Nbt.Any) = new := by
                simpa [putPath, vals, ix, el, res] using h
              subst new
              simp only [getPath]
              conv => rhs; rw [← bind_assoc, old_index vals i]
              simp only [child, elements_values, List.length_set]
              rw [ix]
              change ((vs.set j replaced)[j]? >>= getPath q) = (vs[j]? >>= getPath q)
              rw [List.getElem?_set_self', el]
              exact ih res

/-- Native writes preserve disjoint selections within the same document, including
different fields and different in-range indices of an array. -/
public theorem Store.select_replace_disjoint {W : Type} {s t : Store W} {k : StorageKey}
    {read written : Selection} {v : Nbt.Any} (h : s.replace k written v = some t)
    (different : Disjoint read written) : t.select k read = s.select k read := private_decl% (by
  change (putPath written (s.docs k) v).map (s.put k) = some t at h
  cases eq : putPath written (s.docs k) v with
  | none => simp [eq] at h
  | some changed =>
    have ht : s.put k changed = t := by simpa [eq] using h
    subst t
    change ((s.put k changed).docs k >>= getPath read) = (s.docs k >>= getPath read)
    simpa [Store.put] using children_frame different eq)

/-- Effects of a write confined to one native document path. -/
public structure Store.Frames {W : Type} (s t : Store W) (k : StorageKey) (p : Selection) : Prop where
  /-- The client world is unchanged. -/
  world : t.world = s.world
  /-- Every disjoint document selection is unchanged. -/
  selections : ∀ j q, (j ≠ k ∨ Disjoint q p) → t.select j q = s.select j q
  /-- The score store is unchanged. -/
  scores : t.scores = s.scores

/-- A state that did not change preserves every selection. -/
public theorem Store.Frames.refl {W : Type} (s : Store W) (k : StorageKey) (p : Selection) :
    s.Frames s k p := ⟨rfl, fun _ _ _ => rfl, rfl⟩

/-- Package the frame of a successful replacement for use in a postcondition. -/
public theorem Store.frames_replace {W : Type} {s t : Store W} {k : StorageKey} {p : Selection}
    {v : Nbt.Any} (h : s.replace k p v = some t) : s.Frames t k p := private_decl% (by
  have fixed : t.world = s.world ∧ t.scores = s.scores := by
    change (putPath p (s.docs k) v).map (s.put k) = some t at h
    cases step : putPath p (s.docs k) v with
    | none => simp [step] at h
    | some w =>
      have eq : s.put k w = t := by simpa [step] using h
      subst t; exact ⟨rfl, rfl⟩
  refine ⟨fixed.1, ?_, fixed.2⟩
  intro j q different
  by_cases other : j ≠ k
  · exact Store.select_replace_other h other q
  · obtain rfl : j = k := Classical.not_not.mp other
    exact Store.select_replace_disjoint h (different.resolve_left other))

/-- Decode a selected native tag with its typed representation. -/
@[expose] public def decodeView {a : Type} [Nbt.Repr a] (value : Option Nbt.Any) : Option a :=
  value >>= fun v => (Nbt.FromNbt.fromNbt v).toOption

private theorem decodeView_some {a : Type} [Nbt.Repr a] {v : Option Nbt.Any} {x : a} :
    decodeView v = some x ↔ ∃ raw, v = some raw ∧ Nbt.FromNbt.fromNbt raw = .ok x := by
  cases v with
  | none => simp [decodeView]
  | some raw => cases h : Nbt.FromNbt.fromNbt (a := a) raw <;> simp [decodeView, h, Except.toOption]

private theorem record_form {raw : Nbt.Any} {table : Std.HashMap String Nbt.Any}
    (ok : Nbt.Decode.record raw = .ok table) :
    ∃ fs, raw = ⟨.compound, .compound fs⟩ ∧ Nbt.Decode.fields fs = table := by
  obtain ⟨_, v⟩ := raw
  cases v <;> simp [Nbt.Decode.record, Nbt.Decode.expect, Nbt.Decode.fail, bind, Except.bind] at ok
  exact ⟨_, rfl, Except.ok.inj ok⟩

private theorem decode_child_field {a b : Type} [Nbt.Repr a] [Nbt.Repr b] (f : Nbt.Field a b)
    {raw : Nbt.Any} {x : a} (ok : Nbt.FromNbt.fromNbt raw = .ok x) :
    decodeView (child raw (.key f.key)) = some (f.get x) := by
  obtain ⟨table, hr, read⟩ := f.read raw x ok
  obtain ⟨fs, rfl, rfl⟩ := record_form hr
  change decodeView (field fs f.key) = _
  change (Nbt.Decode.field (Nbt.Decode.fields fs) f.key.text : Except Nbt.DecodeError b) = _ at read
  cases hit : (Nbt.Decode.fields fs)[f.key.text]? with
  | none =>
    have : (Nbt.Decode.field (Nbt.Decode.fields fs) f.key.text : Except Nbt.DecodeError b).toOption = none := by
      simp [Nbt.Decode.field, hit, Nbt.Decode.within, Nbt.Decode.fail, Except.mapError, Except.toOption]
    rw [read] at this
    cases this
  | some value =>
    change decodeView ((Nbt.Decode.fields fs)[f.key.text]?) = _
    apply decodeView_some.mpr
    refine ⟨value, hit, ?_⟩
    cases dec : Nbt.FromNbt.fromNbt (a := b) value <;>
      simp [Nbt.Decode.field, hit, Nbt.Decode.within, Except.mapError, dec] at read
    cases read
    rfl

private theorem mapM_lens {a b : Type} {f : a → Option b} {xs : List a} {ys : List b}
    (h : xs.mapM f = some ys) : xs.length = ys.length ∧
      (∀ i : Nat, (xs[i]? >>= f) = ys[i]?) ∧
      (∀ (i : Nat) x y, f x = some y → (xs.set i x).mapM f = some (ys.set i y)) := by
  induction xs generalizing ys with
  | nil =>
    cases h
    exact ⟨rfl, fun _ => rfl, fun _ _ _ _ => rfl⟩
  | cons x xs ih =>
    cases fx : f x with
    | none => simp [List.mapM_cons, fx] at h
    | some y =>
      cases tail : xs.mapM f with
      | none => simp [List.mapM_cons, fx, tail] at h
      | some zs =>
        have eq : y :: zs = ys := by simpa [List.mapM_cons, fx, tail] using h
        subst ys
        obtain ⟨len, get, set⟩ := ih tail
        refine ⟨by simp [len], ?_, ?_⟩
        · intro i
          cases i <;> simp [fx, get]
        · intro i x' y' fx'
          cases i <;> simp [List.set, List.mapM_cons, fx, tail, fx', set _ _ _ fx']

private theorem decode_array {a : Type} [Nbt.Repr a] {raw : Nbt.Any} {xs : Array a}
    (ok : decodeView (some raw) = some xs) : ∃ vs,
      raw = ⟨.list, .list vs⟩ ∧ (elements vs).mapM (fun v => (Nbt.FromNbt.fromNbt v).toOption) = some xs.toList := by
  change (@Nbt.FromNbt.fromNbt (Array a) Nbt.Repr.toFromNbt raw).toOption = some xs at ok
  rw [Nbt.Repr.array_decode] at ok
  obtain ⟨_, raw⟩ := raw
  cases raw <;> try (cases ok)
  case list vs =>
    refine ⟨vs, rfl, ?_⟩
    cases dec : (elements vs).mapM (fun v => (Nbt.FromNbt.fromNbt (a := a) v).toOption) with
    | none => simp [dec] at ok
    | some values =>
      have eq : values.toArray = xs := by simpa [dec] using ok
      rw [← eq]

private theorem decode_child_index {a : Type} [Nbt.Repr a] {raw : Nbt.Any} {xs : Array a}
    (ok : decodeView (some raw) = some xs) (i : Nat) :
    decodeView (child raw (.index (Int.ofNat i))) = xs[i]? := by
  obtain ⟨vs, rfl, list⟩ := decode_array ok
  obtain ⟨len, get, _⟩ := mapM_lens list
  change decodeView (index? (elements vs).length (Int.ofNat i) >>= fun j => (elements vs)[j]?) = _
  rw [index_nat]
  by_cases h : i < (elements vs).length
  · rw [ite_eq_left h]
    change ((elements vs)[i]? >>= fun v => (Nbt.FromNbt.fromNbt v).toOption) = _
    simpa using get i
  · rw [ite_eq_right h]
    change none = xs[i]?
    have size : xs.size ≤ i := by
      rw [len] at h
      simpa using Nat.le_of_not_gt h
    simp [Array.getElem?_eq_none size]

private theorem Store.select_snoc {W : Type} (s : Store W) (k : StorageKey) (p : Selection) (step : Nbt.PathSegment Int) :
    s.select k (p ++ [step]) = (s.select k p >>= fun v => child v step) := by
  change (s.docs k >>= getPath (p ++ [step])) = (s.docs k >>= getPath p) >>= _
  cases s.docs k with
  | none => rfl
  | some raw =>
    change getPath (p ++ [step]) raw = getPath p raw >>= _
    rw [getPath_append]
    congr 1
    funext v
    change (child v step >>= some) = _
    cases child v step <;> rfl

/-- Decoding a record determines the typed view of each derived field. -/
public theorem Store.select_field_view {W a b : Type} [Nbt.Repr a] [Nbt.Repr b] {s : Store W}
    {k : StorageKey} {p : Selection} {x : a} (f : Nbt.Field a b)
    (known : decodeView (s.select k p) = some x) :
    decodeView (s.select k (p ++ [.key f.key])) = some (f.get x) := private_decl% (by
  obtain ⟨raw, present, ok⟩ := decodeView_some.mp known
  rw [Store.select_snoc, present]
  exact decode_child_field f ok)

/-- A decoded native array supplies precisely its host elements at nonnegative indices. -/
public theorem Store.select_index_view {W a : Type} [Nbt.Repr a] {s : Store W} {k : StorageKey}
    {p : Selection} {xs : Array a} (known : decodeView (s.select k p) = some xs) (i : Nat) :
    decodeView (s.select k (p ++ [.index (Int.ofNat i)])) = xs[i]? := private_decl% (by
  obtain ⟨raw, present, ok⟩ := decodeView_some.mp known
  rw [Store.select_snoc, present]
  exact decode_child_index (decodeView_some.mpr ⟨_, rfl, ok⟩) i)

private theorem record_replace {a b : Type} [Nbt.Repr a] [Nbt.Repr b] (f : Nbt.Field a b) (fs : Nbt.Fields)
    {x : a} {y : b} {value : Nbt.Any}
    (view : Nbt.FromNbt.fromNbt ⟨.compound, .compound fs⟩ = .ok x)
    (word : Nbt.FromNbt.fromNbt value = .ok y) :
    Nbt.FromNbt.fromNbt ⟨.compound, .compound (replaceField fs f.key value)⟩ = .ok (f.set x y) := by
  apply f.write _ _ value x y (Nbt.Decode.fields fs) (Nbt.Decode.fields (replaceField fs f.key value))
    (by simp [Nbt.Decode.record, Nbt.Decode.expect, bind, Except.bind, pure, Except.pure])
    (by simp [Nbt.Decode.record, Nbt.Decode.expect, bind, Except.bind, pure, Except.pure]) _ view word
  intro k
  change field (replaceField fs f.key value) ⟨k⟩ = if k = f.key.text then some value else field fs ⟨k⟩
  by_cases eq : k = f.key.text
  · subst k
    rw [ite_eq_left rfl]
    exact field_self fs f.key value
  · rw [ite_eq_right eq]
    exact field_other fs (fun h => eq (congrArg Nbt.Key.text h)) value

private theorem Store.replace_field_path_view {W a b : Type} [Nbt.Repr a] [Nbt.Repr b]
    {s : Store W} {g : Nbt.Global a} {x : a} {y : b} (f : Nbt.Field a b) (p : Selection) (value : Nbt.Any)
    (known : s.view g = some x)
    (update : ∀ old, Nbt.FromNbt.fromNbt old = .ok (f.get x) →
      ∃ w, putPath p (some old) value = some w ∧ Nbt.FromNbt.fromNbt w = .ok y) :
    ∃ t, s.replace (.ofGlobal g) (.key f.key :: p) value = some t ∧ t.view g = some (f.set x y) := by
  obtain ⟨raw, docs, root⟩ := decodeView_some.mp (show decodeView (s.docs (.ofGlobal g)) = some x from known)
  obtain ⟨_, record, _⟩ := f.read raw x root
  obtain ⟨fs, rfl, _⟩ := record_form record
  obtain ⟨old, atKey, child⟩ := decodeView_some.mp (decode_child_field f root)
  change field fs f.key = some old at atKey
  obtain ⟨w, changed, word⟩ := update old child
  let raw' : Nbt.Any := ⟨.compound, .compound (replaceField fs f.key w)⟩
  refine ⟨s.put (.ofGlobal g) raw', ?_, ?_⟩
  · change (putPath (.key f.key :: p) (s.docs (.ofGlobal g)) value).map _ = _
    rw [docs]
    simp [putPath, asCompound, atKey, changed, raw']
  · apply decodeView_some.mpr
    exact ⟨raw', by simp [Store.put], record_replace f fs root word⟩

/-- Replacing a derived field with a typed value preserves the decoded owner and
updates exactly that host field. -/
public theorem Store.replace_field_view {W a b : Type} [Nbt.Repr a] [Nbt.Repr b]
    {s : Store W} {g : Nbt.Global a} {x : a} {y : b} (f : Nbt.Field a b) (value : Nbt.Any)
    (known : s.view g = some x) (word : Nbt.FromNbt.fromNbt value = .ok y) :
    ∃ t, s.replace (.ofGlobal g) [.key f.key] value = some t ∧ t.view g = some (f.set x y) :=
  private_decl% Store.replace_field_path_view f [] value known (fun _ _ => ⟨value, rfl, word⟩)

/-- Replacing an in-range element of an array field updates the decoded array in
the record. Other host fields follow the derived field update. -/
public theorem Store.replace_field_index_view {W a b : Type} [Nbt.Repr a] [Nbt.Repr b]
    {s : Store W} {g : Nbt.Global a} {x : a} {y : b} (f : Nbt.Field a (Array b)) (value : Nbt.Any)
    (known : s.view g = some x) (word : Nbt.FromNbt.fromNbt value = .ok y) (i : Nat) (bound : i < (f.get x).size) :
    ∃ t, s.replace (.ofGlobal g) [.key f.key, .index (.ofNat i)] value = some t ∧
      t.view g = some (f.set x ((f.get x).setIfInBounds i y)) := private_decl% (by
  apply Store.replace_field_path_view f [_] value known
  intro old view
  obtain ⟨vs, rfl, decoded⟩ := decode_array (decodeView_some.mpr ⟨_, rfl, view⟩)
  obtain ⟨len, _, set⟩ := mapM_lens decoded
  have inside : i < (elements vs).length := by rw [len]; simpa using bound
  obtain ⟨previous, atIndex⟩ : ∃ raw, (elements vs)[i]? = some raw :=
    ⟨(elements vs)[i], List.getElem?_eq_getElem inside⟩
  let raw' : Nbt.Any := ⟨.list, .list (values ((elements vs).set i value))⟩
  refine ⟨raw', ?_, ?_⟩
  · have step : (putPath [.index (.ofNat i)] (some ⟨.list, .list vs⟩) value) =
        (index? (elements vs).length (.ofNat i) >>= fun j => (elements vs)[j]? >>= fun _ =>
          some ⟨.list, .list (values ((elements vs).set j value))⟩) := by
      simp only [putPath, asList]
      rfl
    rw [step]
    rw [index_nat, ite_eq_left inside]
    change ((elements vs)[i]? >>= _) = _
    rw [atIndex]
    rfl
  have got : decodeView (some raw') = some ((f.get x).setIfInBounds i y) := by
    change (@Nbt.FromNbt.fromNbt (Array b) Nbt.Repr.toFromNbt raw').toOption = _
    rw [Nbt.Repr.array_decode]
    change Option.map List.toArray (List.mapM (fun v => (Nbt.FromNbt.fromNbt v).toOption)
      (elements (values ((elements vs).set i value)))) = _
    rw [elements_values, set i value y (congrArg Except.toOption word)]
    simp only [Option.map_some, ← Array.toList_setIfInBounds, Array.toArray_toList]
  obtain ⟨_, h, decoded⟩ := decodeView_some.mp got
  cases h
  exact decoded)

private def fromRef (r : IR.Nbt.GlobalRef) : StorageKey := ⟨r.storage, r.path⟩

private def resolve {as : List ObjTy} (p : IR.Nbt.Path (Scope.Var Unit as .i32))
    (vs : Args Value as) : Selection :=
  p.segments.map (·.map (fun i => (i.lookup vs).word.toInt))

/-- Comparing one tag value with itself is always a native no-op. -/
@[simp] public theorem sameTagValue_refl (v : Nbt.Any) : SameTagValue v v := private_decl% rfl

/-- Different IntTags change a native destination. -/
@[simp] public theorem sameTagValue_int (x y : Int32) :
    SameTagValue ⟨.int, .int x⟩ ⟨.int, .int y⟩ ↔ x = y := private_decl% (by simp [SameTagValue])

private theorem canonical_words (vs : Nbt.Values) (xs : List Int32)
    (h : (elements vs).mapM (fun v => decodeView (some v)) = some xs) : canonicalValues vs = vs := by
  cases vs with
  | nil => rfl
  | cons v rest =>
    simp only [Nbt.Decode.values, List.mapM_cons] at h
    cases first : decodeView (a := Int32) (some ⟨_, v⟩) with
    | none => simp [first] at h
    | some n =>
      cases tail : (elements rest).mapM (fun v => decodeView (a := Int32) (some v)) with
      | none => simp [first, tail] at h
      | some ys =>
        change (@Nbt.FromNbt.fromNbt Int32 Nbt.Repr.toFromNbt ⟨_, v⟩).toOption = some n at first
        rw [Nbt.Repr.int32_decode] at first
        cases v <;> try (cases first)
        simp only [canonicalValues, canonical, canonical_words rest ys tail]
termination_by structural vs

/-- Normalization is the identity on an integer list: every element is already a native scalar. -/
public theorem nativeTag_words {tag : Nbt.Any} {xs : Array Int32}
    (h : decodeView (some tag) = some xs) : nativeTag tag = tag := private_decl% (by
  obtain ⟨vs, rfl, ok⟩ := decode_array h
  change (⟨.list, .list (canonicalValues vs)⟩ : Nbt.Any) = _
  rw [canonical_words vs _ ok])

/-- A native unchanged-write comparison on two decoded integer lists preserves their
typed views. The native canonicalization can reorder compound fields; an integer list
has only ordered IntTags. -/
public theorem sameTagValue_words {old new : Nbt.Any} {xs ys : Array Int32}
    (before : decodeView (some old) = some xs) (after : decodeView (some new) = some ys)
    (same : SameTagValue old new) : xs = ys := private_decl% (by
  obtain ⟨os, rfl, readOld⟩ := decode_array before
  obtain ⟨ns, rfl, readNew⟩ := decode_array after
  have old := canonical_words os _ readOld
  have new := canonical_words ns _ readNew
  have tags : (⟨.list, .list os⟩ : Nbt.Any) = ⟨.list, .list ns⟩ := by
    change (⟨.list, .list (canonicalValues os)⟩ : Nbt.Any) = ⟨.list, .list (canonicalValues ns)⟩ at same
    simpa only [old, new] using same
  rw [tags, after] at before
  exact (Option.some.inj before).symm)

/-- The write's possible result and final state. A failed singular write does not commit
an intermediate tag. This covers changed-target failure as well as an invalid index. -/
@[expose] public def WriteStep {W : Type} (k : StorageKey) (p : Selection) (v : Nbt.Any)
    (s : Store W) (r : Except Unit (Value .unit)) (t : Store W) : Prop :=
  let unchanged := ∃ old, s.select k p = some old ∧ SameTagValue old v
  match s.replace k p (nativeTag v) with
  | none => r = .error () ∧ t = s
  | some updated =>
    (unchanged ∧ r = .error () ∧ t = s) ∨ (¬unchanged ∧ r = .ok .unit ∧ t = updated)

/-- Interpret a singular write, with the same changed-target distinction as native NBT. -/
@[expose] public def Store.writeAction {W : Type} (k : StorageKey) (p : Selection) (v : Nbt.Any) :
    Action (Store W) (Value .unit) := ofRelation (WriteStep k p v)

/-- The exact weakest precondition for all native singular write exits. -/
public theorem Store.satisfies_write {W : Type} (k : StorageKey) (p : Selection) (v : Nbt.Any)
    (s : Store W) (Q : Std.Do.PostCond (Value .unit) (Shape (Store W))) :
    Satisfies (Store.writeAction k p v) Q s ↔
      match s.replace k p (nativeTag v) with
      | none => (Q.2.2.1 () s).down
      | some t =>
        let unchanged := ∃ old, s.select k p = some old ∧ SameTagValue old v
        (unchanged → (Q.2.2.1 () s).down) ∧ (¬ unchanged → (Q.1 .unit t).down) := by
  classical
  change ((∃ r u, WriteStep k p v s r u) ∧ ∀ r u, WriteStep k p v s r u → _) ↔ _
  cases updated : s.replace k p (nativeTag v) with
  | none =>
    simp only [WriteStep, updated]
    constructor
    · exact fun check => check.2 (.error ()) s ⟨rfl, rfl⟩
    · intro failure
      refine ⟨⟨.error (), s, rfl, rfl⟩, ?_⟩
      rintro r u ⟨rfl, rfl⟩
      exact failure
  | some t =>
    simp only [WriteStep, updated]
    constructor
    · intro check
      exact ⟨fun h => check.2 (.error ()) s (.inl ⟨h, rfl, rfl⟩),
        fun h => check.2 (.ok .unit) t (.inr ⟨h, rfl, rfl⟩)⟩
    · intro ⟨failure, success⟩
      constructor
      · by_cases h : ∃ old, s.select k p = some old ∧ SameTagValue old v
        · exact ⟨.error (), s, .inl ⟨h, rfl, rfl⟩⟩
        · exact ⟨.ok .unit, t, .inr ⟨h, rfl, rfl⟩⟩
      · rintro r u (⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩)
        · exact failure h
        · exact success h

/-- A singular I32 or list-length read in the storage model. -/
public def Store.readAction {W : Type} (k : StorageKey) (p : Selection) (numeric : Bool) : Action (Store W) (Value .i32) :=
  private_decl% (ofRelation fun s r t => t = s ∧ match s.select k p with
    | none => r = .error ()
    | some ⟨.int, .int x⟩ => r = .ok (.i32 x)
    | some ⟨.list, .list xs⟩ =>
      if numeric then r = .error () else r = .ok (.i32 (Int32.ofNat (elements xs).length))
    | some ⟨.string, .string text⟩ =>
        if numeric then r = .error () else r = .ok (.i32 (Int32.ofNat (Lean.String.utf16Length text)))
    | _ => False)

-- List edits return failure when selection or mutation produces no change.
private def editList {W : Type} (k : StorageKey) (p : Selection)
    (edit : Option Nbt.Any → Option (List Nbt.Any)) : Action (Store W) (Value .unit) :=
  ofState fun s =>
    match edit (s.select k p) >>= fun xs => s.replace k p ⟨.list, .list (values xs)⟩ with
    | some u => (.ok .unit, u)
    | none => (.error (), s)

private def insertList {W : Type} (k : StorageKey) (p : Selection) (front : Bool)
    (items : List Nbt.Any) : Action (Store W) (Value .unit) :=
  editList k p fun old => do
    guard (!items.isEmpty)
    let xs ← if old.isNone then some [] else asList old
    let ys := items.map nativeTag
    return if front then ys ++ xs else xs ++ ys

/-- Interpret a singular replacement, single-element insertion, or bulk list append.
An empty source selection for bulk append is a native failure. -/
@[expose] public def Store.modifyAction {W : Type} (mode : IR.Nbt.Modify) (k : StorageKey)
    (p : Selection) (v : Nbt.Any) : Action (Store W) (Value .unit) := private_decl% (match mode with
  | .set => Store.writeAction k p v
  | .append => insertList k p false [v]
  | .prepend => insertList k p true [v]
  | .appendAll => match v with
    | ⟨.list, .list vs⟩ => insertList k p false (elements vs)
    | _ => failure)

/-- Copy the complete source tag before modifying the destination, including overlapping paths. -/
public def Store.copyAction {W : Type} (dst src : StorageKey) (dp sp : Selection) (mode : IR.Nbt.Modify) :
    Action (Store W) (Value .unit) := do
  let v ← ofState fun s : Store W => ((s.select src sp).elim (.error ()) .ok, s)
  Store.modifyAction mode dst dp v

private def removeAction {W : Type} (k : StorageKey) (p : Selection) (i : Int) : Action (Store W) (Value .unit) :=
  editList k p fun old => do
    let xs ← asList old
    return xs.eraseIdx (← index? xs.length i)

/-- A successful typed snapshot copies the selected native contents. A missing path fails.
A tag incompatible with the declared schema is outside the well-formed ownership contract. -/
public def Store.snapshotAction {W : Type} (schema : Nbt.Schema) (k : StorageKey) (p : Selection) :
    Action (Store W) (Value (.snapshot schema)) :=
  ofRelation fun s r u => u = s ∧ match s.select k p with
    | none => r = .error ()
    | some raw => ∃ v : Nbt.Value schema.tag, nativeTag raw = ⟨schema.tag, v⟩ ∧ r = .ok (.snapshot v)

/-- Once the source's native contents have the expected tag, snapshotting preserves
the store and returns precisely those contents. -/
public theorem Store.satisfies_snapshot {W : Type} {schema : Nbt.Schema} {k : StorageKey} {p : Selection}
    {s : Store W} {raw : Nbt.Any} {v : Nbt.Value schema.tag} {Q : Std.Do.PostCond (Value (.snapshot schema)) (Shape (Store W))}
    (selected : s.select k p = some raw) (contents : nativeTag raw = ⟨schema.tag, v⟩) :
    Satisfies (Store.snapshotAction schema k p) Q s ↔ (Q.1 (.snapshot v) s).down := by
  simp only [Store.snapshotAction, Satisfies, Std.Do.PredTrans.apply, ofRelation, selected, contents]
  constructor
  · rintro ⟨_, all⟩
    exact all (.ok (.snapshot v)) s ⟨rfl, v, rfl, rfl⟩
  · intro next
    refine ⟨⟨.ok (.snapshot v), s, rfl, v, rfl, rfl⟩, ?_⟩
    rintro _ _ ⟨rfl, w, equal, rfl⟩
    have same : v = w := by simpa using equal
    simpa only [← same] using next

private def readNative {W : Type} {as : List ObjTy} (mode : IR.Nbt.ReadMode) (source : IR.Nbt.Source as)
    (xs : Args Value as) : Action (Store W) (Value (mode.code source)) :=
  match mode, source with
  | .one, .reference (.global root) p => Store.snapshotAction p.schema (fromRef root) (resolve p xs)
  | _, _ => unavailable

/-- Raw contents of an immutable value whose tag is already known. -/
@[expose] public def nativeValueTag {t : Nbt.Tag} : Value (.nbt (some t)) → Nbt.Any
  | .nbt value => ⟨t, value⟩

/-- The raw native contents of a value with a trusted document schema. -/
@[expose] public def taggedValue {s : Nbt.Schema} : Value (.snapshot s) → Nbt.Any
  | .snapshot v => ⟨s.tag, v⟩

private def writeValue {as : List ObjTy} (v : IR.Nbt.Write (IR.Nbt.V as)) (xs : Args Value as) : Option Nbt.Any :=
  match v with
  | .literal v => some v
  | .i32 v => some ⟨.int, .int (v.lookup xs).word⟩
  | .snapshot v => some (taggedValue (v.lookup xs))
  | .tagged v => some (nativeValueTag (v.lookup xs))
  | .quoted _ => none

private def globalNbtMemory {W : Type} {as : List ObjTy} {a : ObjTy} :
    IR.Nbt.Op as a → Args Value as → Action (Store W) (Value a)
  | .inspectRef (.global root) p test, xs => Store.readAction (fromRef root) (resolve p xs) test
  | .putRef (.global root) p v mode, xs =>
    match writeValue v xs with
    | some tag => Store.modifyAction mode (fromRef root) (resolve p xs) tag
    | none => unavailable
  | .copyRef (.global dst) dp (.global src) sp mode, xs =>
    Store.copyAction (fromRef dst) (fromRef src) (resolve dp xs) (resolve sp xs) mode
  | .removeRef (.global root) p i, xs => removeAction (fromRef root) (resolve p xs) (i.lookup xs).word.toInt
  | .read mode source, xs => readNative mode source xs
  | _, _ => unavailable

private def globalMemory {W : Type} {g : Grade} {as : List ObjTy} {a : ObjTy} :
    MemoryOp g as a → Args Value as → Action (Store W) (Value a)
  | .scoreRead (mode := .constant) slot, .nil => pure (.i32 slot.value)
  | .scoreRead (mode := .mutable) slot, .nil => ofState (fun s => (.ok (.i32 (s.scores slot.key)), s))
  | .scoreWrite slot, .cons (.i32 v) .nil => ofState (fun s => (.ok .unit, s.putScore slot.key v))
  | .nbt op, xs => globalNbtMemory op xs
  | _, _ => unavailable

/-- Interpret initialized scores and singular typed global storage using the given environment transition
relation for both cooperative checkpoints and forced yields. The rely relation can
preserve entire documents or retain individual typed invariants on shared storage. -/
public def Store.model {W : Type} (rely : Store W → Store W → Prop) : Model (Store W) :=
  private_decl% { resume := fun _ => rely, memory := globalMemory }

/-- Resumption admits exactly the declared environment transitions. -/
@[simp] public theorem Store.model_resume {W : Type} (rely : Store W → Store W → Prop) (forced : Bool)
    (s t : Store W) : (Store.model rely).resume forced s t ↔ rely s t :=
  private_decl% Iff.rfl

/-- The registered-store interpreter reads a mutable word in its current state. -/
public theorem Store.satisfies_readScore {W : Type} (rely : Store W → Store W → Prop)
    (slot : IR.Score.Slot .mutable) (Q : Std.Do.PostCond (Value .i32) (Shape (Store W))) (s : Store W) :
    Satisfies ((Store.model rely).memory (.scoreRead slot) .nil) Q s ↔ (Q.1 (.i32 (s.scores slot.key)) s).down :=
  private_decl% Iff.rfl

/-- The registered-store interpreter performs a single total word replacement. -/
public theorem Store.satisfies_putScore {W : Type} (rely : Store W → Store W → Prop)
    (slot : IR.Score.Slot .mutable) (v : Int32) (Q : Std.Do.PostCond (Value .unit) (Shape (Store W))) (s : Store W) :
    Satisfies ((Store.model rely).memory (.scoreWrite slot) (.cons (.i32 v) .nil)) Q s ↔
      (Q.1 .unit (s.putScore slot.key v)).down := private_decl% Iff.rfl

end Oria.Verification
