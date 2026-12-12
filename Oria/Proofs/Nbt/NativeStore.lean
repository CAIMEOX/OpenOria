module

import Oria.Verification.Nbt
import Oria.Nbt.Syntax

namespace Oria.Proofs.Nbt.NativeStore

open Oria.Verification Std.Do

private def raw : Nbt.Any := ⟨.compound, nbt% {x: 1, x: 2}⟩
private def cooked : Nbt.Any := ⟨.compound, nbt% {x: 2}⟩
private def doc : Nbt.Global (Array (Nbt.Value .compound)) := .init "states" (.key "seed") #[nbt% {x: 1, x: 2}]

/-- The two host documents denote the same native compound. -/
theorem duplicate_eq : SameTagValue raw cooked := nativeTag_shadow ⟨"x"⟩ (.int 1) (.int 2) .nil

private theorem actual : nativeTag raw = cooked := by
  refine duplicate_eq.trans ((nativeTag_field ⟨"x"⟩ (⟨.int, .int 2⟩ : Nbt.Any)).trans ?_)
  rw [nativeTag_int]; rfl

/-- A host array of raw compounds reads back the normalized native fields. -/
theorem initial_contents (s : Store) : (s.initialize doc).view doc = some #[nbt% {x: 2}] := by
  rw [Store.view_initialize]
  simp only [doc, Nbt.Global.init_initial, Nbt.Repr.array_encode, Array.map_singleton, Nbt.Repr.value_encode]
  have norm : nativeTag ⟨.list, .list (.cons raw.2 .nil)⟩ = ⟨.list, .list (.cons cooked.2 .nil)⟩ := by
    refine (nativeTag_element raw).trans ?_
    rw [actual]
  change (@Nbt.FromNbt.fromNbt (Array (Nbt.Value .compound)) Nbt.Repr.toFromNbt
    (nativeTag ⟨.list, .list (.cons raw.2 .nil)⟩)).toOption = _
  rw [norm, Nbt.Repr.array_decode]
  simp [Nbt.Decode.values, cooked, Nbt.Repr.value_decode]
  rfl

/-- Writing this compound to its native equivalent fails and preserves the store. -/
theorem unchanged {W : Type} (s : Store W) (k : StorageKey) (p : Selection) (atKey : s.select k p = some cooked)
    (r : Except Unit (Value .unit)) (t : Store W) :
    WriteStep k p raw s r t ↔ r = .error () ∧ t = s := by
  obtain ⟨u, replaced⟩ := Store.replace_of_select atKey (nativeTag raw)
  have unchanged : ∃ old, s.select k p = some old ∧ SameTagValue old raw := ⟨_, atKey, duplicate_eq.symm⟩
  simp [WriteStep, replaced, unchanged]

/-- Replacing a different tag succeeds and stores the normalized payload. -/
theorem changed {W : Type} (s : Store W) (k : StorageKey) (p : Selection) (atKey : s.select k p = some ⟨.int, .int 2⟩) :
    ∃ t, WriteStep k p raw s (.ok .unit) t ∧ t.select k p = some cooked := by
  obtain ⟨t, replaced⟩ := Store.replace_of_select atKey (nativeTag raw)
  have changed : ¬ ∃ old, s.select k p = some old ∧ SameTagValue old raw := by
    rintro ⟨old, key, same⟩
    rw [atKey] at key
    cases key
    have e := (show nativeTag ⟨.int, .int 2⟩ = nativeTag raw from same).trans actual
    rw [nativeTag_int] at e
    cases e
  refine ⟨t, ?_, ?_⟩
  · simp [WriteStep, replaced, changed]
  · simpa only [actual] using Store.select_replace_self replaced

/-- The real source snapshot followed by a write back to the same typed document
takes the unchanged-value exit for any schema on well-typed native contents. -/
theorem snapshot_write_back {W A : Type} [repr : Nbt.Repr A] (g : Nbt.Global A) (s : Store W) (c : Context (Store W))
    (rely : Store W → Store W → Prop) (raw : Nbt.Any) (v : Nbt.Value repr.schema.tag)
    (atRoot : s.select (.ofGlobal g) [] = some raw) (contents : nativeTag raw = ⟨_, v⟩) :
    Satisfies (denote (Store.model rely) c ((Nbt.snapshot g Nbt.Access.root).bind fun snap =>
      Nbt.set g Nbt.Access.root (.snapshot snap))) (onFailure (returning fun _ _ => False) (· = s)) s := by
  apply bind_wp
  rw [denote_snapshot _ _ _ _ (selectedPath_root c A)]
  apply (Store.satisfies_snapshot atRoot contents).mpr
  intro child snap _ seen
  have tag : writeTag child (Nbt.Source.snapshot snap) = some (nativeTag raw) := by
    simp only [writeTag, seen, Option.map_some, taggedValue, contents]
  rw [denote_set _ _ _ _ _ (selectedPath_root child A) tag, Store.satisfies_write]
  obtain ⟨_, set⟩ := Store.replace_of_select atRoot (nativeTag (nativeTag raw))
  rw [set]
  exact ⟨fun _ => rfl, fun different => False.elim (different ⟨raw, atRoot, (nativeTag_idempotent raw).symm⟩)⟩

end Oria.Proofs.Nbt.NativeStore
