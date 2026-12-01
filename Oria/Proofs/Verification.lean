module

import Oria
import Oria.Verification.Nbt
import Oria.Verification.Recursion
meta import Oria
meta import Oria.Verification.Tactics

namespace Oria.Proofs.Verification

open Oria.Verification Std.Do

private def model := Model.pure Unit
private def scope := Context.empty Unit

/-- Pure source computations use a standard Lean Hoare triple. -/
theorem verified_pure : Triple (denote model scope (Prog.pure (I32.lit 42)))
    (assertion fun _ => True) (returning fun v _ => v = .i32 42) :=
  spec_pure model scope _ _ (observe_i32 _ _)

set_option mvcgen.warning false in
/-- Standard verification conditions can combine denoted source actions with host proofs. -/
theorem verified_with_mvcgen : Triple (do
    let v ← denote model scope (Prog.pure (I32.lit 42))
    pure (v.word + 1)) (assertion fun _ => True) (returning fun v _ => v = 43) := by
  mvcgen [verified_pure] <;> simp_all [assertion, returning, Value.word]

/-- Signed division is floor division, not truncated division. -/
theorem negative_quotient : Satisfies (denote model scope (I32.div (I32.lit (-1)) (I32.lit 2)))
    (returning fun v _ => v = .i32 (-1)) () := by
  rw [denote_div (observe_i32 _ _) (observe_i32 _ _), satisfies_division]
  rfl

/-- Recovery from zero division runs in the state left by the failed primitive. -/
theorem recover_division : Satisfies (denote model scope ((I32.div (I32.lit 7) (I32.lit 0)).ignore))
    (returning fun _ _ => True) () := by
  apply ignore_wp
  rw [denote_div (observe_i32 _ _) (observe_i32 _ _), satisfies_division, I32.divide_zero]
  trivial

@[mcfunction]
private def identity (x : Val Int32) : Prog .pure Int32 := Prog.pure x

/-- The generated call equation carries the actual name and exact operand telescope. -/
theorem call_contract (m : Model Unit) : denote m scope (identity.call (I32.lit 42)) =
    m.call identity.ref (.cons (.i32 42) .nil) := by
  let xs : Args Value identity.signature.args := .cons (.i32 42) .nil
  change denote m scope (identity.call (I32.lit 42)) = m.call identity.ref xs
  refine (identity.call.denote Unit m scope (I32.lit 42)).trans ?_
  have observe := observe_i32 scope 42
  rw [observe]
  exact m.callAction_known identity.ref xs

@[mcfunction]
private def constant : Prog .pure Int32 := Prog.pure (I32.lit 42)

/-- Installing the compiler recipe makes the actual source body available to a caller's WP. -/
theorem installed_call : Satisfies (denote (model.withDefinition constant.recipe) scope constant.call)
    (returning fun v _ => v = .i32 42) () := by
  have equation := constant.call.denote Unit (model.withDefinition constant.recipe) scope
  refine equation.symm ▸ ?_
  have applied := (model.withDefinition constant.recipe).callAction_known constant.ref
    (.nil : Args Value constant.signature.args)
  change (model.withDefinition constant.recipe).callAction constant.ref .nil = _ at applied
  refine applied.symm ▸ ?_
  change Satisfies ((model.withDefinition constant.recipe).call constant.ref .nil) _ _
  apply Model.withDefinition_closed_wp model 1024 ``constant constant
  · rfl
  · rfl
  · rw [constant, denote_pure, observe_i32, satisfies_value]
    rfl

/-- Shared command storage may change while the logical task keeps ownership of its
private document. The stability guarantee holds even when the surrounding world changes. -/
theorem private_store_frame {W A : Type} [Nbt.Repr A] (g : Nbt.Global A) (s : Store W) :
    Satisfies (denote (Store.model (Store.Preserves (· = StorageKey.ofGlobal g))) (Context.empty (Store W)) Task.checkpoint)
      (returning fun _ t => t.view g = s.view g) s :=
  checkpoint_view_wp ⟨s, .refl _ _⟩ (fun _ step => step.view_eq rfl) (fun _ _ kept => kept)

private theorem view_whole {W : Type} (ctx : Context (Store W)) (g : Nbt.Global Int32) (s : Store W) :
    s.viewAt ctx g Nbt.Access.root = s.view g := by
  simp [Store.viewAt, Store.view]

/-- An identical native write takes Failure even though the typed address exists. -/
theorem unchanged_write {W : Type} (g : Nbt.Global Int32) (s : Store W) (x : Int32)
    (before : s.view g = some x) :
    Satisfies (denote (Store.model (fun _ _ => True)) (Context.empty (Store W))
      (Nbt.set g Nbt.Access.root (.i32 (I32.lit x))))
      (onFailure (returning fun _ _ => False) (· = s)) s := by
  let c := Context.empty (Store W)
  have path := selectedPath_root c Int32
  have view : s.viewAt c g Nbt.Access.root = some x := (view_whole c g s).trans before
  have value := (Store.viewAt_int_iff path).mp view
  obtain ⟨t, update⟩ := Store.replace_of_select value (⟨.int, .int x⟩ : Nbt.Any)
  rw [denote_set _ _ _ _ _ (tag := ⟨.int, .int x⟩) path (by simp [writeTag, observe_i32, Value.word]),
    Store.satisfies_write, update]
  exact ⟨fun _ => rfl, fun changes => False.elim (changes ⟨_, value, sameTagValue_refl _⟩)⟩

/-- The typed ignored write has the same postcondition on change and native no-op. -/
theorem ignored_write {W : Type} (g : Nbt.Global Int32) (s : Store W) (old x : Int32)
    (before : s.view g = some old) :
    Satisfies (denote (Store.model (fun _ _ => True)) (Context.empty (Store W))
      (Nbt.set g Nbt.Access.root (.i32 (I32.lit x))).ignore)
      (returning fun _ t => t.view g = some x ∧ t.world = s.world) s := by
  let c := Context.empty (Store W)
  apply setI32_ignore_wp (selectedPath_root c Int32) ((view_whole c g s).trans before) (observe_i32 c x)
  intro t wrote frame
  exact ⟨(view_whole c g t).symm.trans wrote, frame.1⟩

private def twoEntries (self : Val Int32 → Prog .pure Int32) (x : Val Int32) : Prog .pure Int32 :=
  Prog.branch (I32.eq x (I32.lit 0)) (Prog.pure (I32.lit 42)) (self (I32.lit 0))

/-- The induction rule checks a real recursive source program with a finite entry bound. -/
theorem bounded_recursion : Satisfies (denote model (Context.empty Unit 2) (Prog.fix twoEntries (I32.lit 1)))
    (returning fun v _ => v = .i32 42) () := by
  apply fix1_wp (fun fuel arg _ => (if arg.word = 0 then 0 else 1) < fuel) (observe_i32 _ _)
  · simp [Value.word]
  · intro v s
    simp
  · intro fuel scope recur x value s _ observed remaining recurWP
    unfold twoEntries
    by_cases hz : value.word = 0
    · apply branch_wp (b := true)
      · rw [observe_eq, observed, observe_i32]
        change some (Value.bool (value.word == 0)) = some (Value.bool true)
        simp [hz]
      · change Satisfies (denote model scope (Prog.pure (I32.lit 42))) _ s
        rw [denote_pure, observe_i32, satisfies_value]
        rfl
    · apply branch_wp (b := false)
      · rw [observe_eq, observed, observe_i32]
        change some (Value.bool (value.word == 0)) = some (Value.bool false)
        simp [hz]
      · change Satisfies (denote model scope (recur (I32.lit 0))) _ s
        apply recurWP scope _ (.i32 0) s
        · exact Context.Extends.refl _
        · exact observe_i32 _ _
        · have lower : 1 < fuel + 1 := by simpa only [if_neg hz] using remaining
          change 0 < fuel
          omega

/-- Stepping tactics handle pure let-bindings, native division, and observation transport. -/
theorem stepping_tactics :
    Satisfies (denote model scope (show Prog .failure Int32 from do
      let x := (I32.lit 7) + (I32.lit 5)
      let q ← x / 3
      return q + x)) (returning fun v _ => v = .i32 16) () := by
  have hx : observe scope ((I32.lit 7) + (I32.lit 5)) = some (.i32 12) := by
    simp [HAdd.hAdd, seq_eq_bind_map, Value.word]; rfl
  prog_let c1 x xSeen := hx
  prog_div c2 q qSeen := xSeen, observe_i32 c1 3, (by decide : I32.divide 12 3 = some 4) carrying [xSeen]
  have hres : observe c2 (q + x) = some (.i32 16) := by
    simp [HAdd.hAdd, seq_eq_bind_map, Value.word, qSeen, xSeen]; rfl
  rw [denote_pure, hres, satisfies_value]
  rfl

end Oria.Proofs.Verification
