module

public import Oria
import Oria.Nbt.Deriving
meta import Oria.Nbt.Deriving
import Oria.Proofs.Nbt.NativeStore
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

set_option linter.deprecated.syntax false in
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

/-- The native remainder carries the divisor's sign and follows Failure on zero. -/
theorem signed_remainder : Satisfies (denote model scope (I32.mod (I32.lit 7) (I32.lit (-3))))
    (returning fun v _ => v = .i32 (-2)) () := by
  rw [denote_mod (observe_i32 _ _) (observe_i32 _ _), satisfies_modulo]
  rfl

example : Satisfies (denote model scope (I32.mod (I32.lit 17) (I32.lit 0)))
    (onFailure (returning fun _ _ => False) (fun _ => True)) () := by
  rw [denote_mod (observe_i32 _ _) (observe_i32 _ _), satisfies_modulo, I32.modulo_zero]
  trivial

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
  apply Model.withDefinition_closed_wp model 1024 constant.defined
  rw [constant, denote_pure, observe_i32, satisfies_value]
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
    Store.satisfies_write, nativeTag_int, update]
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
        · have lower : 1 < fuel + 1 := by simpa only [ite_eq_right hz] using remaining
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
  erw [denote_pure, hres, satisfies_value]
  rfl

/-! ### Calls at an arbitrary source telescope -/

public inductive Direction where | forward | backward
  deriving Oria.Object

@[value_type]
public structure Point where
  x : Int32
  y : Int32
  deriving Oria.Object

@[mcfunction]
private def keep (p : Val Point) (_mode : Val Direction) (_x _y : Val Int32) : Prog .pure Point := Prog.pure p

/-- The same checked four-argument definition accepts records, variants and scalar words. -/
theorem installed_four (p : Value Point.Oria.code) (dir : Value Direction.Oria.code) (x y : Int32) :
    Satisfies ((model.withDefinition keep.recipe).call keep.ref (.cons p (.cons dir (.cons (.i32 x) (.cons (.i32 y) .nil)))))
      (returning fun v _ => v = p) () := by
  apply Model.withDefinition_wp model 1024 keep.defined
  intro c _
  apply (bodyWP_param _ c keep ..).mpr
  intro a ha
  apply (bodyWP_param _ c (keep a) ..).mpr
  intro b _
  apply (bodyWP_param _ c (keep a b) ..).mpr
  intro x _
  apply (bodyWP_param _ c (keep a b x) ..).mpr
  intro y _
  apply (bodyWP_result _ c (keep a b x y) ..).mpr
  erw [keep, denote_pure, ha, satisfies_value]
  rfl

@[mcfunction]
private def difference (a b : Val Int32) : Prog .pure Int32 := Prog.pure (a-b)

/-- The logical telescope preserves operand order for a noncommutative operation. -/
theorem installed_difference (a b : Int32) :
    Satisfies ((model.withDefinition difference.recipe).call difference.ref (.cons (.i32 a) (.cons (.i32 b) .nil)))
      (returning fun v _ => v = .i32 (a-b)) () := by
  apply Model.withDefinition_wp model 1024 difference.defined
  intro c _
  apply (bodyWP_param _ c difference ..).mpr
  intro x hx
  apply (bodyWP_param _ c (difference x) ..).mpr
  intro y hy
  apply (bodyWP_result _ c (difference x y) ..).mpr
  have known : observe c (x-y) = some (.i32 (a-b)) := by
    simp [HSub.hSub, hx, hy, Value.word, seq_eq_bind_map]
  erw [difference, denote_pure, known, satisfies_value]; rfl

@[mcfunction]
private def viaIdentity (x : Val Int32) : Prog .pure Int32 := identity.call x

/-- Calling into a sibling spends one more shared entry and executes the sibling's real body. -/
theorem joint_call (x : Int32) :
    let ds := [viaIdentity.recipe, identity.recipe]
    Satisfies ((model.withDefinitions ds 2).call viaIdentity.ref (.cons (.i32 x) .nil))
      (returning fun v _ => v = .i32 x) () := by
  dsimp only
  let ds := [viaIdentity.recipe, identity.recipe]
  have member : MemberOf ds identity.ref identity :=
    (identity.defined.head []).skip viaIdentity.defined (by
      intro h
      change IR.DefKey.named ``viaIdentity = .named ``identity at h
      exact (by decide : ("viaIdentity" : String) ≠ "identity") (congrArg (fun key => match key with
        | IR.DefKey.named (.str _ tail) => tail | _ => "") h))
  apply model.withDefinitions_succ_wp 1 1024 (viaIdentity.defined.head [identity.recipe])
  intro c _
  apply (bodyWP_param _ c viaIdentity ..).mpr
  intro a ha
  apply (bodyWP_result _ c (viaIdentity a) ..).mpr
  unfold viaIdentity
  erw [identity.call.denote Unit (model.withDefinitions ds 1) c a, ha]
  change Satisfies ((model.withDefinitions ds 1).callAction identity.ref (.cons (some (.i32 x)) .nil)) _ ()
  have actual := (model.withDefinitions ds 1).callAction_known identity.ref (.cons (.i32 x) .nil)
  change (model.withDefinitions ds 1).callAction identity.ref (.cons (some (.i32 x)) .nil) = _ at actual
  refine actual.symm ▸ ?_
  apply model.withDefinitions_succ_wp 0 1024 member
  intro c _
  apply (bodyWP_param _ c identity ..).mpr
  intro a ha
  apply (bodyWP_result _ c (identity a) ..).mpr
  erw [identity, denote_pure, ha, satisfies_value]
  rfl

private structure Scratch where
  index : Int32
  deriving Nbt.Repr

private mcfunction_signature finishScratch : Val (Nbt.Ref Scratch) → Val Bool → Prog .pure Bool

@[mcfunction]
private def startScratch (x : Val (Nbt.Ref Scratch)) : Prog .pure Bool := finishScratch.call x (Bool.lit true)

@[mcfunction]
private def finishScratch (x : Val (Nbt.Ref Scratch)) (done : Val Bool) : Prog .pure Bool :=
  Prog.branch done (Prog.pure done) (startScratch.call x)

@[mcfunction]
private def regionIdentity {r : Region} (x : Val Int32 r) : Prog .pure Int32 r := Prog.pure x

example (x : Int32) : Satisfies ((model.withDefinition regionIdentity.recipe).call regionIdentity.ref (.cons (.i32 x) .nil))
    (returning fun v _ => v = .i32 x) () := by
  apply Model.withDefinition_wp model 1024 regionIdentity.defined
  intro c _
  apply (bodyWP_region _ c (@regionIdentity) ..).mpr
  apply (bodyWP_param _ c (@regionIdentity .any) ..).mpr
  intro a ha
  apply (bodyWP_result ..).mpr
  erw [regionIdentity, denote_pure, ha, satisfies_value]; rfl

mcfunction_signature decideFlag : Val Bool → Prog .pure Int32

@[mcfunction]
public def runFlag : Prog .pure Int32 := decideFlag.call (Bool.lit true)

@[mcfunction]
public def decideFlag (b : Val Bool) : Prog .pure Int32 := Prog.branch b (Prog.pure (I32.lit 41)) runFlag.call

private def linkedFlags := [decideFlag.recipe, runFlag.recipe]

/-- A genuine named cycle: the false branch calls the other recipe, which returns
through the true branch. The minimum successful joint call depth is three. -/
theorem installed_cycle :
    Satisfies ((model.withDefinitions linkedFlags 3).call decideFlag.ref (.cons (.bool false) .nil))
      (returning fun v _ => v = .i32 41) () := by
  have flag := decideFlag.defined.head [runFlag.recipe]
  have run : MemberOf linkedFlags runFlag.ref runFlag := (runFlag.defined.head []).skip decideFlag.defined (by
    intro h
    change IR.DefKey.named ``decideFlag = .named ``runFlag at h
    exact (by decide : ("decideFlag" : String) ≠ "runFlag") (congrArg
      (fun key => match key with | IR.DefKey.named (.str _ tail) => tail | _ => "") h))
  apply model.withDefinitions_succ_wp 2 1024 flag
  intro c _
  apply (bodyWP_param _ c decideFlag ..).mpr
  intro b hb
  apply (bodyWP_result _ c (decideFlag b) ..).mpr
  unfold decideFlag
  apply branch_wp hb
  change Satisfies (denote (model.withDefinitions linkedFlags 2) c runFlag.call) _ ()
  erw [runFlag.call.denote Unit _ c]
  have zero := (model.withDefinitions linkedFlags 2).callAction_known runFlag.ref (.nil : Args Value [])
  change (model.withDefinitions linkedFlags 2).callAction runFlag.ref .nil = _ at zero
  refine zero.symm ▸ ?_
  apply model.withDefinitions_succ_wp 1 1024 run
  intro c _
  apply (bodyWP_result _ c runFlag ..).mpr
  unfold runFlag
  erw [decideFlag.call.denote Unit _ c _, observe_bool]
  have one := (model.withDefinitions linkedFlags 1).callAction_known decideFlag.ref (.cons (.bool true) .nil)
  change (model.withDefinitions linkedFlags 1).callAction decideFlag.ref (.cons (some (.bool true)) .nil) = _ at one
  refine one.symm ▸ ?_
  apply model.withDefinitions_succ_wp 0 1024 flag
  intro c _
  apply (bodyWP_param _ c decideFlag ..).mpr
  intro b hb
  apply (bodyWP_result _ c (decideFlag b) ..).mpr
  unfold decideFlag
  apply branch_wp hb
  change Satisfies (denote _ c (Prog.pure (I32.lit 41))) _ ()
  erw [denote_pure, observe_i32, satisfies_value]; rfl

private abbrev Binary := Val Int32 → Val Int32 → Prog .pure Int32
private abbrev Ternary := Val Int32 → Val Int32 → Val Int32 → Prog .pure Int32
private def swapOnce (again : Binary) (x y : Val Int32) : Prog .pure Int32 :=
  Prog.branch (I32.eq x (I32.lit 0)) (Prog.pure y) (again (I32.lit 0) x)
private def rotateOnce (again : Ternary) (x y z : Val Int32) : Prog .pure Int32 :=
  Prog.branch (I32.eq x (I32.lit 0)) (Prog.pure y) (again (I32.lit 0) z y)

/-- The recursive edge passes a pair in a new argument order. -/
theorem pair_recursion : Satisfies (denote model (Context.empty Unit 2)
    (Prog.fix swapOnce (I32.lit 7) (I32.lit 9))) (returning fun v _ => v = .i32 7) () := by
  apply fix2_wp (fun n x y _ => (x = .i32 0 ∧ y = .i32 7 ∧ 0 < n) ∨ (x = .i32 7 ∧ 1 < n))
    (observe_i32 _ _) (observe_i32 _ _) (.inr ⟨rfl, by simp⟩) (by simp)
  intro n c f x y vx vy s _ hx hy inv ih
  unfold swapOnce
  rcases inv with ⟨rfl, rfl, _⟩ | ⟨rfl, hn⟩
  · apply branch_wp (b := true) (by rw [observe_eq, hx, observe_i32]; rfl)
    change Satisfies (denote model c (Prog.pure y)) _ s
    rw [denote_pure, hy, satisfies_value]; rfl
  · apply branch_wp (b := false) (by rw [observe_eq, hx, observe_i32]; rfl)
    exact ih c _ _ _ _ s (.refl _) (observe_i32 _ _) hx (.inl ⟨rfl, rfl, by omega⟩)

/-- A three-argument backedge rotates its captured words before returning. -/
theorem triple_recursion : Satisfies (denote model (Context.empty Unit 2)
    (Prog.fix rotateOnce (I32.lit 7) (I32.lit 8) (I32.lit 9))) (returning fun v _ => v = .i32 9) () := by
  apply fix3_wp (fun n x y z _ => (x = .i32 0 ∧ y = .i32 9 ∧ 0 < n) ∨ (x = .i32 7 ∧ z = .i32 9 ∧ 1 < n))
    (observe_i32 _ _) (observe_i32 _ _) (observe_i32 _ _) (.inr ⟨rfl, rfl, by simp⟩) (by simp)
  intro n c f x y z vx vy vz s _ hx hy hz inv ih
  unfold rotateOnce
  rcases inv with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, hn⟩
  · apply branch_wp (b := true) (by rw [observe_eq, hx, observe_i32]; rfl)
    change Satisfies (denote model c (Prog.pure y)) _ s
    rw [denote_pure, hy, satisfies_value]; rfl
  · apply branch_wp (b := false) (by rw [observe_eq, hx, observe_i32]; rfl)
    exact ih c _ _ _ _ _ _ s (.refl _) (observe_i32 _ _) hz hy (.inl ⟨rfl, rfl, by omega⟩)

private abbrev Flag := Val Bool → Prog .pure Int32
private abbrev PairOfFunctions := Prog .pure Int32 × Flag × Unit
private def alternating (p : PairOfFunctions) : PairOfFunctions :=
  (p.2.1 (Bool.lit true), fun flag => Prog.branch flag (Prog.pure (I32.lit 42)) p.1, ())
private abbrev noArgs : Signature := ⟨[], .i32, .pure⟩
private abbrev flagArg : Signature := ⟨[.bool], .i32, .pure⟩
private def contracts : Args (RecContract Unit) [noArgs, flagArg] :=
  .cons ⟨fun n _ _ => 1 < n, fun _ => returning fun v _ => v = .i32 42⟩
    (.cons ⟨fun n vs _ => match vs with | .cons (.bool flag) .nil => (if flag then 0 else 2) < n,
      fun _ => returning fun v _ => v = .i32 42⟩ .nil)

/-- The two members have different signatures and can both call the other. Their
joint proof uses one decreasing entry bound; the caller starts at depth two. -/
theorem local_mutual : Satisfies (denote model (Context.empty Unit 2)
    (Prog.letRec alternating Prod.fst)) (returning fun v _ => v = .i32 42) () := by
  apply letRec_wp alternating Prod.fst contracts
  · refine ⟨by simp, ?_, trivial⟩
    intro vs s
    cases vs with | cons b vs => cases b; cases vs; simp
  · intro n c refs _ ih
    obtain ⟨left, right, _⟩ := ih c (.refl _)
    refine ⟨?_, ?_, trivial⟩
    · intro vs s inv
      cases vs
      apply (bodyWP_result _ c _ _ _).mpr
      have ok := right (.cons (.bool true) .nil) s (by change 0 < n; change 1 < n+1 at inv; omega)
      exact (bodyWP_result ..).mp ((bodyWP_param _ c refs.2.1 ..).mp ok _ (observe_bool c true))
    · intro vs s inv
      cases vs with | cons b vs =>
        cases vs
        cases b with | bool flag =>
          apply (bodyWP_param _ c (alternating refs).2.1 ..).mpr
          intro x hx
          apply (bodyWP_result ..).mpr
          cases flag
          · apply branch_wp hx
            exact (bodyWP_result ..).mp (left .nil s (by change 1 < n; change 2 < n+1 at inv; omega))
          · apply branch_wp hx
            change Satisfies (denote model c (Prog.pure (I32.lit 42))) _ s
            rw [denote_pure, observe_i32, satisfies_value]; rfl
  · intro c refs _ ih
    exact (bodyWP_result ..).mp ((ih c (.refl _)).1 .nil () (by change 1 < (Context.empty Unit 2).recursionDepth; simp))

end Oria.Proofs.Verification
