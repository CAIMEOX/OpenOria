module

public import Oria.Datapack.Spec
public import Oria.Verification

/-!
# Verification of registered entries

A datapack registers nominal references. A source proof needs the definition behind
each reference, its public role, and a postcondition on both observable exits.
The plan uses the compiler's definition witnesses and the existing source predicate
transformer. The invariant is an ordinary Lean predicate on the chosen model state.
-/

namespace Oria.Verification.Datapack

open Oria.Datapack Oria.IR Std.Do

/-- The registration that can start an object computation. -/
public inductive Role where
  | entry (path : String)
  | onLoad
  | onTick
  | task (path : String)
  deriving DecidableEq, Repr

/-- Public role, exact declaration identity (including private names), and grade. -/
public structure Header where
  role : Role
  name : Lean.Name
  grade : Grade
  deriving DecidableEq, Repr

/-- Record the role, declaration identity and grade of a nullary Unit reference. -/
@[expose] public def Header.ofRef {g : Grade} (role : Role) (ref : DeclRef ⟨[], .unit, g⟩) : Header :=
  ⟨role, (match ref.key with | .named n => n), g⟩

/-- Read the ordered source-entry inventory of the actual pack. Aliases and repeated
hooks retain separate positions. -/
@[expose] public def inventory (spec : Spec) : List Header := spec.registrations.toList.map fun
  | .entry p ref => Header.ofRef (.entry p.render) ref
  | .task p ref _ => Header.ofRef (.task p.render) ref
  | .hook .load ref _ => Header.ofRef .onLoad ref
  | .hook .tick ref _ => Header.ofRef .onTick ref

/-- Both normal completion and recoverable Failure expose the resulting state. -/
@[expose] public def boundary {σ α : Type} (I : σ → Prop) : PostCond α (Shape σ) :=
  post (fun _ => I) I

/-- Source-side proof obligation and its soundness for one nominal compiler recipe. -/
public structure Body {g : Grade} (ref : DeclRef ⟨[], .unit, g⟩) where
  private mk ::
  recipe : McFunction.Internal.Recipe
  condition : {σ : Type} → Model σ → Nat → (σ → Prop) → Prop
  sound : ∀ {σ} (m : Model σ) depth I, condition m depth I →
    ∀ s, I s → Satisfies ((m.withDefinition recipe depth).call ref .nil) (boundary I) s

/-- A registered source body. Its public role can be inspected independently of
the definition. Nested calls and native effects use the supplied model. -/
public structure Source where
  role : Role
  grade : Grade
  ref : DeclRef ⟨[], .unit, grade⟩
  body : Body ref

/-- Inventory entry for a resolved body. -/
@[expose] public def Source.info (e : Source) : Header := Header.ofRef e.role e.ref

/-- Execute the root using its compiler recipe and the selected local recursion depth. -/
public def Source.action {σ : Type} (e : Source) (m : Model σ) (depth : Nat) : Action σ (Value .unit) :=
  (m.withDefinition e.body.recipe depth).call e.ref .nil

/-- The source WP required to preserve the state predicate. -/
@[expose] public def Source.condition {σ : Type} (e : Source) (m : Model σ) (depth : Nat) (I : σ → Prop) :=
  e.body.condition m depth I

/-- Build the root condition from the very builder certified by `@[mcfunction]`.
The source WP works for nullary definitions with or without an implicit region telescope. -/
@[expose] public def source {g : Grade} {F : Type u} [BuildFn F ⟨[], .unit, g⟩]
    (role : Role) (ref : DeclRef ⟨[], .unit, g⟩) {recipe : McFunction.Internal.Recipe}
    {f : F} (linked : Defines recipe ref f) : Source :=
  ⟨role, g, ref, private_decl% {
    recipe := recipe
    condition := fun m depth I => ∀ s, I s → ∀ ctx : Context _, ctx.Extends (.empty _ depth) →
      BodyWP m ctx f .nil (boundary I) s
    sound := fun m depth _ checked s hs => m.withDefinition_wp depth linked .nil (checked s hs) }⟩

/-- Opening a generated condition exposes the original builder in the source WP. -/
@[simp] public theorem source_condition {g : Grade} {F : Type u} [BuildFn F ⟨[], .unit, g⟩]
    (role : Role) (ref : DeclRef ⟨[], .unit, g⟩) {recipe : McFunction.Internal.Recipe}
    {f : F} (linked : Defines recipe ref f) {σ : Type} (m : Model σ) (depth : Nat) (I : σ → Prop) :
    (source role ref linked).condition m depth I ↔
      ∀ s, I s → ∀ ctx : Context σ, ctx.Extends (.empty σ depth) →
        BodyWP m ctx f .nil (boundary I) s := private_decl% Iff.rfl

/-- A plan covers every source registration, in registration order. -/
public structure Plan (spec : Spec) where
  sources : List Source
  covers : inventory spec = sources.map Source.info

/-- One proof for each registered source body. -/
@[expose] public def Conditions {σ : Type} (m : Model σ) (depth : Nat) (I : σ → Prop) :
    List Source → Prop
  | [] => True
  | e :: es => e.condition m depth I ∧ Conditions m depth I es

/-- The finite conjunction is equivalent to a source WP for every member. -/
public theorem Conditions.iff_forall {σ : Type} {m : Model σ} {depth : Nat} {I : σ → Prop}
    {xs : List Source} : Conditions m depth I xs ↔ ∀ e ∈ xs, e.condition m depth I := by
  induction xs with
  | nil => simp [Conditions]
  | cons e es ih => simp only [Conditions, List.forall_mem_cons, ih]

/-- Proof obligations at the ends of registered logical invocations. -/
@[expose] public def Plan.Preserves {spec : Spec} {σ : Type} (p : Plan spec) (m : Model σ)
    (I : σ → Prop) (depth : Nat := 1024) : Prop := Conditions m depth I p.sources

/-- Select obligations by registration role or public path for modular proofs. -/
@[expose] public def Plan.PreservesWhere {spec : Spec} {σ : Type} (p : Plan spec)
    (select : Role → Bool) (m : Model σ) (I : σ → Prop) (depth : Nat := 1024) : Prop :=
  Conditions m depth I (p.sources.filter fun e => select e.role)

/-- Combine a proved group with the exact complement of its obligations. -/
public theorem Plan.combine {spec : Spec} {σ : Type} {p : Plan spec} {select : Role → Bool}
    {m : Model σ} {I : σ → Prop} {depth : Nat}
    (group : p.PreservesWhere select m I depth)
    (remaining : p.PreservesWhere (fun r => !(select r)) m I depth) : p.Preserves m I depth := by
  apply Conditions.iff_forall.mpr
  intro e mem
  cases h : select e.role with
  | true => exact Conditions.iff_forall.mp group e (List.mem_filter.mpr ⟨mem, h⟩)
  | false => exact Conditions.iff_forall.mp remaining e (List.mem_filter.mpr ⟨mem, by simp [h]⟩)

/-- Select a proved entry condition from its actual position in the plan. -/
public theorem Conditions.member {σ : Type} {m : Model σ} {depth : Nat} {I : σ → Prop}
    {xs : List Source} (checked : Conditions m depth I xs) {e : Source} (h : e ∈ xs) :
    ∀ s, I s → Satisfies (e.action m depth) (boundary I) s := by
  exact e.body.sound m depth I (Conditions.iff_forall.mp checked e h)

/-- Execute any finite sequence of registered invocations. Either ordinary exit
passes its final state to the next externally chosen entry. -/
public def sequence {σ : Type} (m : Model σ) (depth : Nat) (xs : List Source) (Q : σ → Prop) :
    σ → Prop := xs.foldr (fun e next s => Satisfies (e.action m depth) (boundary next) s) Q

/-- Entry preservation composes for arbitrary orders, repetitions, and sequence lengths. -/
public theorem Plan.sequence_preserves {spec : Spec} {σ : Type} {p : Plan spec} {m : Model σ}
    {I : σ → Prop} {depth : Nat} (checked : p.Preserves m I depth) (xs : List Source)
    (registered : ∀ e ∈ xs, e ∈ p.sources) : ∀ s, I s → sequence m depth xs I s := by
  induction xs with
  | nil => exact fun _ h => h
  | cons e es ih =>
    intro s hs
    have keep := Conditions.member checked (registered e (.head _)) s hs
    have rest := ih (fun x hx => registered x (.tail _ hx))
    apply (e.action m depth).mono (boundary I) (boundary (sequence m depth es I)) _ s keep
    exact ⟨fun _ => rest, (fun _ _ h => h), (fun _ => rest), trivial⟩

/-- Every actual registration is represented by a source WP in a covered plan. -/
public theorem Plan.registered {spec : Spec} (p : Plan spec) {e : Header} (h : e ∈ inventory spec) :
    ∃ s ∈ p.sources, s.info = e := List.mem_map.mp (p.covers ▸ h)

/-- Sequence a stage which can return a value or fail after modifying shared state.
Both the intermediate failure and the final exits must satisfy the same invariant. -/
public theorem bind_boundary_wp {σ A B : Type} {a b : ObjTy} {g h : Grade} {r q : Region}
    [Object A a] [Object B b] {m : Model σ} {ctx : Context σ} {p : Prog g A r}
    {k : Val A r → Prog h B q} {s : σ} {I : σ → Prop} {P : Value a → σ → Prop}
    (first : Satisfies (denote m ctx p) (post P I) s)
    (next : ∀ v t, P v t → ∀ (c : Context σ) (x : Val A r), c.Extends ctx → observe c x = some v →
      Satisfies (denote m c (k x)) (boundary I) t) :
    Satisfies (denote m ctx (Prog.bind p k)) (boundary I) s := by
  apply bind_wp
  apply (denote m ctx p).mono _ _ _ s first
  exact ⟨next, (fun _ _ h => h.elim), (fun _ _ h => h), trivial⟩

/-- Require the invariant *before* handing control to the environment. After that
check every transition allowed by the original rely remains possible. Supply this
relation to the registered-store model before installing callee contracts. -/
@[expose] public def atSuspension {σ : Type} (I : σ → Prop) (rely : σ → σ → Prop) (s t : σ) :
    Prop := I s ∧ rely s t

/-- A predicate that survives every admitted environment step. -/
@[expose] public def Stable {σ : Type} (rely : σ → σ → Prop) (I : σ → Prop) : Prop :=
  ∀ s t, I s → rely s t → I t

/-- Stability under one peer step suffices for zero or arbitrarily many peer steps. -/
public theorem Stable.interleaving {σ : Type} {R : σ → σ → Prop} {I : σ → Prop} (h : Stable R I) :
    Stable (fun s t => s = t ∨ Relation.TransGen R s t) I := by
  rintro s t before (rfl | steps)
  · exact before
  · induction steps with
    | single step => exact h _ _ before step
    | tail _ step ih => exact h _ _ ih step

/-- A checked yield requires the pre-park invariant even if the entry later
repairs it. The original rely supplies every post-park state. -/
public theorem suspension_conditions {σ : Type} {I : σ → Prop} {R : σ → σ → Prop}
    {m : Model σ} (forced : Bool) (uses : ∀ s t, m.resume forced s t ↔ atSuspension I R s t)
    {ctx : Context σ} {s : σ} {Q : PostCond (Value .unit) (Shape σ)} :
    Satisfies (denote m ctx (if forced then Task.yield else Task.checkpoint)) Q s ↔
      I s ∧ (∃ t, R s t) ∧ ∀ t, R s t → (Q.1 .unit t).down := by
  rw [suspension_iff]
  constructor
  · rintro ⟨⟨t, moved⟩, stable⟩
    obtain ⟨before, step⟩ := (uses _ _).mp moved
    exact ⟨before, ⟨t, step⟩, fun u hu => stable u ((uses _ _).mpr ⟨before, hu⟩)⟩
  · rintro ⟨before, ⟨t, step⟩, stable⟩
    exact ⟨⟨t, (uses _ _).mpr ⟨before, step⟩⟩, fun u hu => stable u ((uses _ _).mp hu).2⟩

end Oria.Verification.Datapack
