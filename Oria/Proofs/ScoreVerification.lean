module

import Oria.Verification.Score
import Oria.Verification.Nbt

namespace Oria.Proofs.ScoreVerification

open Oria.Verification Std.Do

-- A declared word is a value even in a model with no interpretation of world effects.
example {σ : Type} (m : Model σ) (c : Context σ) (s : σ) :
    Satisfies (denote m c ((Score.constants "radices" #v[256,32768]).read 1))
      (returning fun v u => v = .i32 32768 ∧ u = s) s := by
  apply readConstScore_wp
  exact ⟨rfl, rfl⟩

-- A same-value assignment succeeds, retaining the complete state.
example {W : Type} (c : Context (Store W)) (s : Store W) (t : Score.Table .mutable 2)
    (rely : Store W → Store W → Prop) :
    Satisfies (denote (Store.model rely) c
      ((t.read 0).bind fun old => t.write 0 old)) (returning fun _ u => u = s) s := by
  apply bind_wp
  apply readScore_wp
  intro child old _ observed
  apply writeScore_wp observed
  exact s.setScore_current t 0

-- Native NBT assignment frames an entire managed score table on both native exits.
example {W A : Type} [Nbt.Repr A] (c : Context (Store W)) (s : Store W)
    (g : Nbt.Global A) (p : Nbt.Access (Val Int32) A Int32) (path : Selection)
    (t : Score.Table .mutable n) (v old : Int32) (rely : Store W → Store W → Prop)
    (known : selectedPath c p = some path) (before : s.viewAt c g p = some old) :
    Satisfies (denote (Store.model rely) c (Nbt.set g p (.i32 (I32.lit v))).ignore)
      (returning fun _ u => u.words t = s.words t) s := by
  apply setI32_ignore_wp known before (observe_i32 _ _)
  exact fun _ _ frame => frame.words_eq t

-- A checkpoint can change unrelated scores; holding one private cell suffices to read it back.
example {W : Type} (c : Context (Store W)) (s : Store W)
    (t : Score.Table .mutable 2) (v : Int32) :
    let owned := fun k : ScoreKey => k = .ofTable t 1
    let m := Store.model (Store.PreservesScores owned)
    Satisfies (denote m c ((t.write 1 (I32.lit v)).bind fun _ =>
      Task.checkpoint.bind fun _ => t.read 1)) (returning fun w _ => w = .i32 v) s := by
  dsimp only
  apply bind_wp
  apply writeScore_wp (observe_i32 _ _)
  intro c1 _ _ _
  apply bind_wp
  apply checkpoint_score_wp (owned := (· = ScoreKey.ofTable t 1)) (t := t) (i := 1)
    ⟨_, Store.PreservesScores.refl _ _⟩ (fun _ h => h) rfl
  intro u _ same c2 _ _ _
  apply readScore_wp
  change Value.i32 (u.score t 1) = Value.i32 v
  rw [same, Store.score_setScore_self]

end Oria.Proofs.ScoreVerification
