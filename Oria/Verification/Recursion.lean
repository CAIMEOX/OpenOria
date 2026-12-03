module

public import Oria.Verification
import all Oria.Verification
import all Oria.Language.Builder
import all Oria.IR.Tree.Build
import all Oria.IR.Tree.Syntax
import all Oria.IR.Common.Local
import all Oria.Data.Sealed

set_option doc.verso true
set_option linter.missingDocs true

namespace Oria.Verification

open Oria.IR Oria.IR.Tree Std.Do

/-- Adding a lexical exit to a postcondition leaves its normal-return assertion unchanged.
This lets a tail subprogram use its ordinary contract inside a recursive block. -/
@[simp] public theorem onLeave_return {σ A : Type} {a : ObjTy} {r : Region} [Object A a]
    (target : Control.Internal.Target A r) (Q : PostCond (Value a) (Shape σ)) :
    (onLeave target Q).1 = Q.1 := private_decl% rfl

/-- A normal-return contract can be used inside a lexical block. The subprogram cannot
take a lexical exit, so the block's early-return target does not change its contract. -/
public theorem within_block {σ A : Type} {a : ObjTy} {r : Region} [Object A a]
    (target : Control.Internal.Target A r) {act : Action σ (Value a)} {P : Value a → σ → Prop} {s : σ}
    (h : Satisfies act (returning P) s) : Satisfies act (onLeave target (returning P)) s :=
  private_decl% (by
    apply act.mono _ _ _ s h
    exact ⟨fun _ _ ok => ok, fun _ _ impossible => impossible.elim,
      ExceptConds.entails.refl _⟩)

/-- Maximum number of entries in each local recursive group on a call path. -/
public def Context.recursionDepth {σ : Type} (ctx : Context σ) : Nat := private_decl% ctx.depth

/-- Closed contexts retain the requested recursion bound. -/
@[simp] public theorem Context.recursionDepth_empty (σ : Type) (fuel : Nat) :
    (Context.empty σ fuel).recursionDepth = fuel := private_decl% (by
  simp [Context.recursionDepth, Context.depth, Context.empty])

/-- Ordinary lexical binding retains the recursive-group entry bound. -/
public theorem Context.Extends.recursionDepth {σ : Type} {src dst : Context σ} (h : dst.Extends src) :
    dst.recursionDepth = src.recursionDepth := private_decl% h.2.2.2

private def enterLoop {σ : Type} {sig : Signature} (ctx : Context σ) (n : Nat) (h : ctx.next ≤ n)
    (rec : Args Value sig.args → Action σ (Value sig.result)) : Context σ :=
  Context.wrap { (reserve ctx n h).contents with recursion := bindRecursion ctx.recursion (Local.fresh n) rec }

@[simp] private theorem enterLoop_next {σ : Type} {sig : Signature} (ctx : Context σ) (n : Nat)
    (h : ctx.next ≤ n) (rec : Args Value sig.args → Action σ (Value sig.result)) :
    (enterLoop ctx n h rec).next = n + 1 := by simp [enterLoop, reserve, Context.next]

private theorem enterLoop_extends {σ : Type} {sig : Signature} (ctx : Context σ) (n : Nat) (hn : ctx.next ≤ n)
    (k : Args Value sig.args → Action σ (Value sig.result)) : (enterLoop ctx n hn k).Extends ctx := by
  simp only [Context.Extends, enterLoop, reserve, Context.next, Context.locals,
    Context.recursion, Context.depth, Context.contents_wrap]
  refine ⟨Nat.le_trans hn (Nat.le_succ _), fun _ _ _ h => h, ?_, trivial⟩
  intro s f values fs
  change bindRecursion ctx.recursion (Local.fresh n) k s f values = _
  by_cases eq : sig = s
  · subst s
    have different : (Local.fresh n : Local sig) ≠ f := fun h => by
      have serial := congrArg Local.serial h
      change n = f.serial at serial
      exact (Nat.ne_of_lt (Nat.lt_of_lt_of_le fs hn)) serial.symm
    simp [bindRecursion, different]
  · simp [bindRecursion, eq]

private theorem arguments_seen {σ α : Type} {as : List ObjTy} {env : Locals}
    {xs : Args Expr as} {vs : Args Value as} (h : observes env xs vs) (k : Args Value as → Action σ α) :
    arguments env xs k = k vs := by
  induction xs generalizing α with
  | nil => cases vs; rfl
  | cons x xs ih =>
    cases vs with | cons v vs =>
      change supply (expression env x) (fun v => arguments env xs (fun vs => k (.cons v vs))) = _
      rw [h.1]
      exact ih h.2 _

private def recursiveFn {F : Type u} {sig : Signature} [fn : BuildFn F sig] (key : Local sig) : F :=
  fn.reify (fun xs => pure (Tree.perform (.recur key xs)))

private theorem quote_fix {F : Type u} {sig : Signature} [fn : BuildFn F sig] (loop : F → F)
    (xs : Args Expr sig.args) (n : Nat) :
    let key : Local sig := Local.fresh n
    let ps := paramNames (n+1) sig.args
    let action := fn.lower (loop (recursiveFn key)) (ps.map Expr.local)
    (Build.runFrom n (fn.lower (@Prog.fix sig.grade sig.args sig.result F fn loop) xs)).1.rep =
      .fix key ps (Build.runFrom (n+1+sig.args.length) action).1.rep xs := by
  simp [Prog.fix, Build.fix, fresh_params, recursiveFn]

/-- Verify a local fixpoint of any arity. The invariant is indexed by remaining
entries and the complete typed argument telescope. Recursive uses in a descendant
scope use the same invariant and the preceding approximation. -/
public theorem fix_wp {σ : Type} {F : Type u} {sig : Signature} [fn : BuildFn F sig] {m : Model σ}
    {ctx : Context σ} {loop : F → F} {vs : Args Value sig.args} {s : σ} {Q : PostCond (Value sig.result) (Shape σ)}
    (I : Nat → Args Value sig.args → σ → Prop) (initial : I ctx.recursionDepth vs s)
    (base : ∀ vs s, ¬I 0 vs s)
    (step : ∀ (fuel : Nat) (scope : Context σ) (recur : F) (args : Args Value sig.args) (s : σ),
      scope.Extends ctx → I (fuel+1) args s →
      (∀ child : Context σ, child.Extends scope → ∀ more t, I fuel more t → BodyWP m child recur more Q t) →
      BodyWP m scope (loop recur) args Q s) :
    BodyWP m ctx (@Prog.fix sig.grade sig.args sig.result F fn loop) vs Q s := private_decl% (by
  intro xs seen n hn
  let key : Local sig := Local.fresh n
  let ps := paramNames (n+1) sig.args
  let recur : F := recursiveFn key
  let tree := (Build.runFrom (n+1+sig.args.length) (fn.lower (loop recur) (ps.map Expr.local))).1.rep
  let approx : Nat → Args Value sig.args → Action σ (Value sig.result) :=
    Nat.rec (fun _ => unavailable) (fun _ prev vals =>
      interpret m ctx.depth (bindRecursion ctx.recursion key prev) (bindArgs ctx.locals ps vals) tree)
  rw [quote_fix]
  change Satisfies (arguments ctx.locals xs (approx ctx.depth)) Q s
  rw [arguments_seen seen]
  suffices ∀ fuel args t, I fuel args t → Satisfies (approx fuel args) Q t from this _ _ _ initial
  intro fuel
  induction fuel with
  | zero => exact fun args t h => (base args t h).elim
  | succ fuel ih =>
    intro args t inv
    let c := enterLoop ctx n hn (approx fuel)
    let here := paramScope c args
    have room : c.next = n+1 := enterLoop_next ..
    have ext := (param_extends c args).trans (enterLoop_extends ctx n hn (approx fuel))
    have calls : ∀ child : Context σ, child.Extends here → ∀ more t, I fuel more t → BodyWP m child recur more Q t := by
      intro child grows more t ok operands observed start _
      have live : key.serial < here.next := by simp only [here, param_next, room, key, Local.fresh]; omega
      have lookup := grows.2.2.1 sig key more live
      simp only [recur, recursiveFn, BuildFn.lower_reify, Build.runFrom_pure, Tree.perform, interpret, primitive]
      rw [arguments_seen observed, lookup]
      have same : here.recursion sig key more = approx fuel more := by
        simp [here, param_recursion, c, enterLoop, Context.recursion, bindRecursion, key]
      rw [same]
      exact ih _ _ ok
    have inputs : observes here.locals (ps.map Expr.local) args := by simpa only [ps, ← room] using param_seen c args
    have checked := step fuel here recur args t ext inv calls (ps.map Expr.local) inputs
      (n+1+sig.args.length) (by simp only [here, param_next, room]; exact Nat.le_refl _)
    have depthEq : here.depth = ctx.depth := ext.2.2.2
    rw [depthEq] at checked
    simpa only [here, param_locals, param_recursion, room, c, enterLoop, reserve, Context.recursion,
      Context.locals, Context.next, Context.contents_wrap, approx, ps, tree, key] using checked)

/-- Apply the unary recursion rule to observed source arguments. The recursive contract
is valid in every lexical descendant and spends one group entry. -/
public theorem fix1_wp {σ A Z : Type} {a z : ObjTy} {g : Grade} {ra q : Region}
    [Object A a] [Object Z z] {m : Model σ} {ctx : Context σ}
    {loop : (Val A ra → Prog g Z q) → Val A ra → Prog g Z q}
    {xa : Val A ra} {va : Value a}
    {s : σ} {Q : PostCond (Value z) (Shape σ)}
    (I : Nat → Value a → σ → Prop)
    (ha : observe ctx xa = some va)
    (initial : I ctx.recursionDepth va s) (base : ∀ va s, ¬I 0 va s)
    (step : ∀ (fuel : Nat) (scope : Context σ) (recur : Val A ra → Prog g Z q) (xa : Val A ra) (va : Value a) (s : σ),
      scope.Extends ctx → observe scope xa = some va → I (fuel+1) va s →
      (∀ (child : Context σ) (xa : Val A ra) (va : Value a) (s : σ),
        child.Extends scope → observe child xa = some va → I fuel va s →
          Satisfies (denote m child (recur xa)) Q s) →
      Satisfies (denote m scope (loop recur xa)) Q s) :
    Satisfies (denote m ctx (Prog.fix loop xa)) Q s := by
  let Inv (n : Nat) (args : Args Value [a]) (t : σ) : Prop :=
    match args with | .cons va .nil => I n va t
  have h := fix_wp (sig := ⟨[a], z, g⟩) (m := m) (ctx := ctx) (loop := loop)
    (vs := (.cons va .nil)) (Q := Q) Inv initial (by
      intro args t
      cases args with | cons va args =>
        cases args
        exact base va t) (by
      intro n scope recur args t ext inv ih
      cases args with | cons va args =>
        cases args
        apply (bodyWP_param (sig := ⟨[], z, g⟩) m scope (loop recur) va _ Q _).mpr
        intro xa ha
        apply (bodyWP_result m scope _ Q _).mpr
        apply step n scope recur xa va t ext ha inv
        intro child xa va t grows ha ok
        have call := ih child grows (.cons va .nil) t ok
        have call := (bodyWP_param (sig := ⟨[], z, g⟩) m child (recur) va _ Q _).mp call xa ha
        exact (bodyWP_result m child _ Q _).mp call)
  have h := (bodyWP_param (sig := ⟨[], z, g⟩) m ctx (Prog.fix loop) va _ Q _).mp h xa ha
  exact (bodyWP_result m ctx _ Q _).mp h

/-- Apply the binary recursion rule to observed source arguments. The recursive contract
is valid in every lexical descendant and spends one group entry. -/
public theorem fix2_wp {σ A B Z : Type} {a b z : ObjTy} {g : Grade} {ra rb q : Region}
    [Object A a] [Object B b] [Object Z z] {m : Model σ} {ctx : Context σ}
    {loop : (Val A ra → Val B rb → Prog g Z q) → Val A ra → Val B rb → Prog g Z q}
    {xa : Val A ra} {va : Value a} {xb : Val B rb} {vb : Value b}
    {s : σ} {Q : PostCond (Value z) (Shape σ)}
    (I : Nat → Value a → Value b → σ → Prop)
    (ha : observe ctx xa = some va) (hb : observe ctx xb = some vb)
    (initial : I ctx.recursionDepth va vb s) (base : ∀ va vb s, ¬I 0 va vb s)
    (step : ∀ (fuel : Nat) (scope : Context σ) (recur : Val A ra → Val B rb → Prog g Z q) (xa : Val A ra) (xb : Val B rb) (va : Value a) (vb : Value b) (s : σ),
      scope.Extends ctx → observe scope xa = some va → observe scope xb = some vb → I (fuel+1) va vb s →
      (∀ (child : Context σ) (xa : Val A ra) (xb : Val B rb) (va : Value a) (vb : Value b) (s : σ),
        child.Extends scope → observe child xa = some va → observe child xb = some vb → I fuel va vb s →
          Satisfies (denote m child (recur xa xb)) Q s) →
      Satisfies (denote m scope (loop recur xa xb)) Q s) :
    Satisfies (denote m ctx (Prog.fix loop xa xb)) Q s := by
  let Inv (n : Nat) (args : Args Value [a, b]) (t : σ) : Prop :=
    match args with | .cons va (.cons vb .nil) => I n va vb t
  have h := fix_wp (sig := ⟨[a, b], z, g⟩) (m := m) (ctx := ctx) (loop := loop)
    (vs := (.cons va (.cons vb .nil))) (Q := Q) Inv initial (by
      intro args t
      cases args with | cons va args =>
        cases args with | cons vb args =>
          cases args
          exact base va vb t) (by
      intro n scope recur args t ext inv ih
      cases args with | cons va args =>
        cases args with | cons vb args =>
          cases args
          apply (bodyWP_param (sig := ⟨[b], z, g⟩) m scope (loop recur) va _ Q _).mpr
          intro xa ha
          apply (bodyWP_param (sig := ⟨[], z, g⟩) m scope (loop recur xa) vb _ Q _).mpr
          intro xb hb
          apply (bodyWP_result m scope _ Q _).mpr
          apply step n scope recur xa xb va vb t ext ha hb inv
          intro child xa xb va vb t grows ha hb ok
          have call := ih child grows (.cons va (.cons vb .nil)) t ok
          have call := (bodyWP_param (sig := ⟨[b], z, g⟩) m child (recur) va _ Q _).mp call xa ha
          have call := (bodyWP_param (sig := ⟨[], z, g⟩) m child (recur xa) vb _ Q _).mp call xb hb
          exact (bodyWP_result m child _ Q _).mp call)
  have h := (bodyWP_param (sig := ⟨[b], z, g⟩) m ctx (Prog.fix loop) va _ Q _).mp h xa ha
  have h := (bodyWP_param (sig := ⟨[], z, g⟩) m ctx (Prog.fix loop xa) vb _ Q _).mp h xb hb
  exact (bodyWP_result m ctx _ Q _).mp h

/-- Apply the ternary recursion rule to observed source arguments. The recursive contract
is valid in every lexical descendant and spends one group entry. -/
public theorem fix3_wp {σ A B C Z : Type} {a b c z : ObjTy} {g : Grade} {ra rb rc q : Region}
    [Object A a] [Object B b] [Object C c] [Object Z z] {m : Model σ} {ctx : Context σ}
    {loop : (Val A ra → Val B rb → Val C rc → Prog g Z q) → Val A ra → Val B rb → Val C rc → Prog g Z q}
    {xa : Val A ra} {va : Value a} {xb : Val B rb} {vb : Value b} {xc : Val C rc} {vc : Value c}
    {s : σ} {Q : PostCond (Value z) (Shape σ)}
    (I : Nat → Value a → Value b → Value c → σ → Prop)
    (ha : observe ctx xa = some va) (hb : observe ctx xb = some vb) (hc : observe ctx xc = some vc)
    (initial : I ctx.recursionDepth va vb vc s) (base : ∀ va vb vc s, ¬I 0 va vb vc s)
    (step : ∀ (fuel : Nat) (scope : Context σ) (recur : Val A ra → Val B rb → Val C rc → Prog g Z q) (xa : Val A ra) (xb : Val B rb) (xc : Val C rc) (va : Value a) (vb : Value b) (vc : Value c) (s : σ),
      scope.Extends ctx → observe scope xa = some va → observe scope xb = some vb → observe scope xc = some vc → I (fuel+1) va vb vc s →
      (∀ (child : Context σ) (xa : Val A ra) (xb : Val B rb) (xc : Val C rc) (va : Value a) (vb : Value b) (vc : Value c) (s : σ),
        child.Extends scope → observe child xa = some va → observe child xb = some vb → observe child xc = some vc → I fuel va vb vc s →
          Satisfies (denote m child (recur xa xb xc)) Q s) →
      Satisfies (denote m scope (loop recur xa xb xc)) Q s) :
    Satisfies (denote m ctx (Prog.fix loop xa xb xc)) Q s := by
  let Inv (n : Nat) (args : Args Value [a, b, c]) (t : σ) : Prop :=
    match args with | .cons va (.cons vb (.cons vc .nil)) => I n va vb vc t
  have h := fix_wp (sig := ⟨[a, b, c], z, g⟩) (m := m) (ctx := ctx) (loop := loop)
    (vs := (.cons va (.cons vb (.cons vc .nil)))) (Q := Q) Inv initial (by
      intro args t
      cases args with | cons va args =>
        cases args with | cons vb args =>
          cases args with | cons vc args =>
            cases args
            exact base va vb vc t) (by
      intro n scope recur args t ext inv ih
      cases args with | cons va args =>
        cases args with | cons vb args =>
          cases args with | cons vc args =>
            cases args
            apply (bodyWP_param (sig := ⟨[b, c], z, g⟩) m scope (loop recur) va _ Q _).mpr
            intro xa ha
            apply (bodyWP_param (sig := ⟨[c], z, g⟩) m scope (loop recur xa) vb _ Q _).mpr
            intro xb hb
            apply (bodyWP_param (sig := ⟨[], z, g⟩) m scope (loop recur xa xb) vc _ Q _).mpr
            intro xc hc
            apply (bodyWP_result m scope _ Q _).mpr
            apply step n scope recur xa xb xc va vb vc t ext ha hb hc inv
            intro child xa xb xc va vb vc t grows ha hb hc ok
            have call := ih child grows (.cons va (.cons vb (.cons vc .nil))) t ok
            have call := (bodyWP_param (sig := ⟨[b, c], z, g⟩) m child (recur) va _ Q _).mp call xa ha
            have call := (bodyWP_param (sig := ⟨[c], z, g⟩) m child (recur xa) vb _ Q _).mp call xb hb
            have call := (bodyWP_param (sig := ⟨[], z, g⟩) m child (recur xa xb) vc _ Q _).mp call xc hc
            exact (bodyWP_result m child _ Q _).mp call)
  have h := (bodyWP_param (sig := ⟨[b, c], z, g⟩) m ctx (Prog.fix loop) va _ Q _).mp h xa ha
  have h := (bodyWP_param (sig := ⟨[c], z, g⟩) m ctx (Prog.fix loop xa) vb _ Q _).mp h xb hb
  have h := (bodyWP_param (sig := ⟨[], z, g⟩) m ctx (Prog.fix loop xa xb) vc _ Q _).mp h xc hc
  exact (bodyWP_result m ctx _ Q _).mp h

/-- A member's precondition may depend on remaining sibling entries, arguments and state.
Its postcondition receives the same starting arguments. -/
public structure RecContract (σ : Type) (sig : Signature) where
  /-- Inputs admitted with this many group entries remaining. -/
  pre : Nat → Args Value sig.args → σ → Prop
  /-- Observable exits of this member. -/
  post : Args Value sig.args → PostCond (Value sig.result) (Shape σ)

/-- Pointwise WP contracts for the source tuple in a simultaneous local group. -/
@[expose] public def GroupWP {σ F : Type} {gs : List Signature} (m : Model σ) (c : Context σ) (n : Nat) :
    (family : RecFamily F gs) → Args (RecContract σ) gs → F → Prop
  | .nil, .nil, _ => True
  | .cons (F := F) (sig := sig) (inst := fn) rest, .cons h hs, (f, fs) =>
      (∀ vs s, h.pre n vs s → @BodyWP σ F sig fn m c f vs (h.post vs) s) ∧ GroupWP m c n rest hs fs

/-- Zero depth excludes all member entries. -/
@[expose] public def NoEntry {σ : Type} {gs : List Signature} : Args (RecContract σ) gs → Prop
  | .nil => True
  | .cons h hs => (∀ vs s, ¬h.pre 0 vs s) ∧ NoEntry hs

private abbrev Handler (σ : Type) (sig : Signature) := Args Value sig.args → Action σ (Value sig.result)

private def install {σ : Type} {gs : List Signature} (rs : Recursions σ) :
    Args Local gs → Args (Handler σ) gs → Recursions σ
  | .nil, .nil => rs
  | .cons key keys, .cons act acts => install (bindRecursion rs key act) keys acts

private def actionWP {σ : Type} {gs : List Signature} (n : Nat) :
    Args (RecContract σ) gs → Args (Handler σ) gs → Prop
  | .nil, .nil => True
  | .cons h hs, .cons act acts =>
      (∀ vs s, h.pre n vs s → Satisfies (act vs) (h.post vs) s) ∧ actionWP n hs acts

private def bottom {σ : Type} : (gs : List Signature) → Args (Handler σ) gs
  | [] => .nil
  | _ :: gs => .cons (fun _ => unavailable) (bottom gs)

private theorem bottom_wp {σ : Type} {gs : List Signature} (hs : Args (RecContract σ) gs) :
    NoEntry hs → actionWP 0 hs (bottom gs) := by
  induction hs with
  | nil => exact id
  | cons h hs ih => exact fun z => ⟨fun vs s yes => (z.1 vs s yes).elim, ih z.2⟩

private def advanceTo {σ : Type} (c : Context σ) (start : Nat) (h : c.next ≤ start) : Context σ :=
  Context.wrap {c.contents with next := start, fresh := fun a i hi => c.fresh a i (Nat.le_trans h hi)}

private theorem advance_ext {σ : Type} (c : Context σ) (n : Nat) (h : c.next ≤ n) :
    (advanceTo c n h).Extends c := by
  exact ⟨by simpa [advanceTo, Context.next], by simp [advanceTo, Context.locals],
    by simp [advanceTo, Context.recursion], by simp [advanceTo, Context.depth]⟩

private def groupScope {σ : Type} {gs : List Signature} (c : Context σ) : Args (Handler σ) gs → Context σ
  | .nil => c
  | .cons act rest => groupScope (enterLoop c c.next (Nat.le_refl _) act) rest

private theorem group_scope {σ : Type} {gs : List Signature} (c : Context σ) (acts : Args (Handler σ) gs) :
    let full := groupScope c acts
    full.Extends c ∧ full.next = c.next + gs.length ∧ full.locals = c.locals ∧
      full.recursion = install c.recursion (paramNames c.next gs) acts := by
  induction acts generalizing c with
  | nil => exact ⟨.refl _, rfl, rfl, rfl⟩
  | cons act rest ih =>
    let next := enterLoop c c.next (Nat.le_refl _) act
    obtain ⟨extension, bound, locals, recursive⟩ := ih next
    refine ⟨extension.trans (enterLoop_extends ..), ?_, ?_, ?_⟩
    · simpa [groupScope, next, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using bound
    · simpa [groupScope, next, enterLoop, reserve, Context.locals] using locals
    · simpa only [groupScope, next, paramNames, install, enterLoop_next, enterLoop, reserve,
        Context.next, Context.recursion, Context.contents_wrap] using recursive

private theorem references_wp {σ F : Type} {gs : List Signature} (m : Model σ) (c : Context σ)
    (fam : RecFamily F gs) (hs : Args (RecContract σ) gs) (acts : Args (Handler σ) gs) (n : Nat)
    (ok : actionWP n hs acts) (child : Context σ) (ext : child.Extends (groupScope c acts)) :
    GroupWP m child n fam hs (fam.references (paramNames c.next gs)) := by
  induction fam generalizing c with
  | nil => cases hs; cases acts; trivial
  | @cons F Fs sig sigs fn rest ih =>
    cases hs with | cons h hs =>
      cases acts with | cons act acts =>
        let next := enterLoop c c.next (Nat.le_refl _) act
        have grows : child.Extends next := ext.trans (group_scope next acts).1
        constructor
        · intro vs s pre xs seen start _
          simp only [BuildFn.lower_reify, Build.runFrom_pure,
            Tree.perform, interpret, primitive, arguments_seen seen]
          have live : (Local.fresh c.next : Local sig).serial < next.next := by simp [next, Local.fresh]
          have same := grows.2.2.1 sig (Local.fresh c.next) vs live
          rw [same]
          simpa [next, enterLoop, Context.recursion, bindRecursion] using ok.1 vs s pre
        · simpa only [groupScope, RecFamily.references, paramNames, next, enterLoop_next] using
            ih next hs acts ok.2 ext

private def actions {σ F : Type} {gs : List Signature} (m : Model σ) (depth : Nat)
    (inner : Recursions σ) (env : Locals) (start : Nat) :
    (family : RecFamily F gs) → Args Local gs → F → Args (Handler σ) gs
  | .nil, .nil, _ => .nil
  | .cons (sig := sig) (inst := fn) rest, .cons _ keys, (f, fs) =>
      let ps := paramNames start sig.args
      let (b, after) := Build.runFrom (start + sig.args.length) (fn.lower f (ps.map Expr.local))
      .cons (fun vs => interpret m depth inner (bindArgs env ps vs) b.rep) (actions m depth inner env after rest keys fs)

private theorem quote_members {σ F : Type} {gs : List Signature} (m : Model σ) (d : Nat) (inner outer : Recursions σ)
    (env : Locals) (start : Nat) (fam : RecFamily F gs) (keys : Args Local gs) (fs : F) :
    let ds := (Build.runFrom start (fam.members keys fs)).1.rep
    groupZero outer ds = install outer keys (bottom gs) ∧
    interpretMembers m d inner env outer ds = install outer keys (actions m d inner env start fam keys fs) := by
  induction fam generalizing outer start with
  | nil => cases keys; exact ⟨rfl,rfl⟩
  | @cons F Fs sig gs fn rest ih =>
    cases keys with | cons key keys =>
      rcases fs with ⟨f, fs⟩
      let x := Build.runFrom (start+sig.args.length) (fn.lower f ((paramNames start sig.args).map Expr.local))
      let k : Handler σ sig := fun vs => interpret m d inner (bindArgs env (paramNames start sig.args) vs) x.1.rep
      have b := ih (bindRecursion outer key (fun _ => unavailable)) x.2 keys fs
      have p := ih (bindRecursion outer key k) x.2 keys fs
      simpa only [RecFamily.members, Build.member, Build.runFrom_bind, Build.runFrom_pure,
        fresh_params, groupZero, interpretMembers, install, bottom, actions, x, k] using And.intro b.1 p.2

private theorem bodies_wp {σ F : Type} {gs : List Signature} (m : Model σ) (c : Context σ) (n start : Nat)
    (family : RecFamily F gs) (hs : Args (RecContract σ) gs) (keys : Args Local gs) (fs : F)
    (room : c.next ≤ start) (ok : ∀ child : Context σ, child.Extends c → GroupWP m child n family hs fs) :
    actionWP n hs (actions m c.depth c.recursion c.locals start family keys fs) := by
  induction family generalizing start with
  | nil => cases hs; cases keys; trivial
  | @cons F Fs sig gs fn rest ih =>
    cases keys with | cons key keys =>
      cases hs with | cons h hs =>
        rcases fs with ⟨f, fs⟩
        constructor
        · intro vs t pre
          let base := advanceTo c start room
          let here := paramScope base vs
          have ext := (param_extends base vs).trans (advance_ext c start room)
          have eq : base.next = start := by simp [base, advanceTo, Context.next]
          have checked := (ok here ext).1 vs t pre ((paramNames base.next sig.args).map Expr.local)
            (param_seen base vs) (start+sig.args.length) (by simp [here, param_next, eq])
          have depthEq : here.depth = c.depth := ext.2.2.2
          rw [depthEq] at checked
          simpa only [here, param_recursion, param_locals, eq, base, advanceTo, Context.next, Context.locals,
            Context.recursion, Context.contents_wrap, actions, Build.runFrom] using checked
        · apply ih _ hs keys fs (Nat.le_trans room (Nat.le_trans (Nat.le_add_right _ _) (Build.runFrom_advances ..)))
          exact fun child grows => (ok child grows).2

/-- Verify a simultaneous local group using contracts indexed by its signature telescope.
Every sibling receives the preceding depth's contracts in the same lexical scope.
The continuation receives all contracts at the requested entry depth. -/
public theorem letRec_wp {σ F A : Type} {gs : List Signature} {a : ObjTy} {g : Grade} {r : Region}
    [fam : RecFamily F gs] [Object A a] {m : Model σ} {ctx : Context σ}
    (bodies : F → F) (entry : F → Prog g A r) (hs : Args (RecContract σ) gs)
    (zero : NoEntry hs)
    (step : ∀ n (scope : Context σ) (refs : F), scope.Extends ctx →
      (∀ c : Context σ, c.Extends scope → GroupWP m c n fam hs refs) →
      GroupWP m scope (n+1) fam hs (bodies refs))
    {Q : PostCond (Value a) (Shape σ)} {s : σ}
    (finish : ∀ (scope : Context σ) (refs : F), scope.Extends ctx →
      (∀ c : Context σ, c.Extends scope → GroupWP m c ctx.recursionDepth fam hs refs) →
      Satisfies (denote m scope (entry refs)) Q s) :
    Satisfies (denote m ctx (Prog.letRec bodies entry)) Q s := private_decl% (by
  intro n hn
  let base := advanceTo ctx n hn
  have baseNext : base.next = n := by simp [base, advanceTo, Context.next]
  let keys := paramNames base.next gs
  let refs := fam.references keys
  let start := base.next + gs.length
  let fs := bodies refs
  let ds := Build.runFrom start (fam.members keys fs)
  let entries := fun (rs : Recursions σ) => actions m ctx.depth rs ctx.locals start fam keys fs
  let approx : Nat → Args (Handler σ) gs := Nat.rec (bottom gs) (fun _ prev => entries (install ctx.recursion keys prev))
  have envEq (d : Nat) :
      Nat.rec (motive := fun _ => Recursions σ) (groupZero ctx.recursion ds.1.rep)
        (fun _ prev => interpretMembers m ctx.depth prev ctx.locals ctx.recursion ds.1.rep) d =
      install ctx.recursion keys (approx d) := by
    induction d with
    | zero => exact (quote_members m ctx.depth ctx.recursion ctx.recursion ctx.locals start fam keys fs).1
    | succ d ih =>
      change interpretMembers m ctx.depth _ ctx.locals ctx.recursion ds.1.rep = _
      rw [ih]
      exact (quote_members m ctx.depth _ ctx.recursion ctx.locals start fam keys fs).2
  have valid : ∀ d, actionWP d hs (approx d) := by
    intro d
    induction d with
    | zero => exact bottom_wp hs zero
    | succ d ih =>
      let scope := groupScope base (approx d)
      obtain ⟨ext, next, ls, rs⟩ := group_scope base (approx d)
      have lifted := bodies_wp m scope (d+1) start fam hs keys fs (Nat.le_of_eq next) (by
        intro c grows
        apply step d c refs ((grows.trans ext).trans (advance_ext ctx n hn))
        intro child sees
        exact references_wp m base fam hs (approx d) d ih child (sees.trans grows))
      have depthEq : scope.depth = ctx.depth := (ext.trans (advance_ext ctx n hn)).2.2.2
      change scope.locals = base.locals at ls
      change scope.recursion = install base.recursion keys (approx d) at rs
      rw [depthEq, ls, rs] at lifted
      change actionWP (d+1) hs (entries (install ctx.recursion keys (approx d)))
      change actionWP (d+1) hs (actions m ctx.depth (install base.recursion keys (approx d)) base.locals start fam keys fs) at lifted
      simpa only [entries, base, advanceTo, Context.recursion, Context.locals, Context.contents_wrap] using lifted
  let scope := groupScope base (approx ctx.depth)
  obtain ⟨ext, next, ls, rs⟩ := group_scope base (approx ctx.depth)
  have lifted := finish scope refs (ext.trans (advance_ext ctx n hn))
    (fun c h => references_wp m base fam hs _ _ (valid ctx.depth) c h) ds.2
      (Nat.le_trans (Nat.le_of_eq next) (Build.runFrom_advances start _))
  have depthEq : scope.depth = ctx.depth := (ext.trans (advance_ext ctx n hn)).2.2.2
  change scope.locals = base.locals at ls
  change scope.recursion = install base.recursion keys (approx ctx.depth) at rs
  change Satisfies (atSupply m ctx n (Prog.letRec bodies entry)) Q s
  simp only [atSupply, Prog.letRec, Prog.quote_make, Build.group, Build.runFrom_bind, Build.runFrom_pure, fresh_params,
    ← baseNext, interpret]
  rw [envEq ctx.depth]
  change Satisfies (atSupply m scope ds.2 (entry refs)) Q s at lifted
  unfold atSupply at lifted
  rw [depthEq, ls, rs] at lifted
  simpa only [base, advanceTo, Context.recursion, Context.locals, Context.contents_wrap,
    ds, start, fs, refs, keys] using lifted)

end Oria.Verification
