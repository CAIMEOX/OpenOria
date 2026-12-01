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

private abbrev unarySig (a b : ObjTy) (g : Grade) : Signature := ⟨[a], b, g⟩

private def recur1 {A B : Type} {a b : ObjTy} {g : Grade} {r q : Region} [Object A a] [Object B b]
    (f : Local (unarySig a b g)) (x : Val A r) : Prog g B q :=
  makeProg (pure (.perform (.recur f (.cons x.expr .nil))))

private theorem quote_fix1 {A B : Type} {a b : ObjTy} {g : Grade} {r q : Region} [Object A a] [Object B b]
    (loop : (Val A r → Prog g B q) → Val A r → Prog g B q) (x : Val A r) (n : Nat) :
    let f : Local (unarySig a b g) := Local.fresh n
    let p : Local a := Local.fresh (n + 1)
    let arg : Val A r := makeVal (.local p)
    let body := (Build.runFrom (n + 2) (loop (recur1 f) arg).quote).1.rep
    (Build.runFrom n (Prog.fix loop x).quote).1.rep = .fix f (.cons p .nil) body (.cons x.expr .nil) := by
  have recursive (f : Local (unarySig a b g)) :
      (inferInstance : BuildFn (Val A r → Prog g B q) (unarySig a b g)).reify
        (fun vs => pure (Tree.perform (.recur f vs))) = recur1 f := by
    funext x
    rw [BuildFn.reify_argument, BuildFn.reify_program]
    rfl
  simp [Prog.fix, Build.fix, Build.freshArgs, Args.map, ofExpr, reveal, recursive]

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

/-- Prove a unary object recursion by induction on the remaining entry bound. Each
iteration receives its logical argument and an induction hypothesis for the *actual*
recursive call, usable in any lexical descendant. The zero-bound invariant must be
impossible. A decreasing variant can use an invariant of the form
{lean}`fun (fuel : Nat) (remaining : Nat) => remaining < fuel`. -/
public theorem fix1_wp {σ A B : Type} {a b : ObjTy} {g : Grade} {r q : Region}
    [Object A a] [Object B b] {m : Model σ} {ctx : Context σ}
    {loop : (Val A r → Prog g B q) → Val A r → Prog g B q} {x : Val A r}
    {v : Value a} {s : σ} {Q : PostCond (Value b) (Shape σ)}
    (I : Nat → Value a → σ → Prop)
    (known : observe ctx x = some v) (initial : I ctx.recursionDepth v s)
    (base : ∀ v s, ¬ I 0 v s)
    (step : ∀ (fuel : Nat) (scope : Context σ) (recur : Val A r → Prog g B q) (arg : Val A r) (v : Value a) (s : σ),
      scope.Extends ctx → observe scope arg = some v → I (fuel + 1) v s →
      (∀ (child : Context σ) (arg' : Val A r) (v' : Value a) (s' : σ),
        child.Extends scope → observe child arg' = some v' → I fuel v' s' →
          Satisfies (denote m child (recur arg')) Q s') →
      Satisfies (denote m scope (loop recur arg)) Q s) :
    Satisfies (denote m ctx (Prog.fix loop x)) Q s :=
  private_decl% (by
    intro n hn
    let sig := unarySig a b g
    let f : Local sig := Local.fresh n
    let p : Local a := Local.fresh (n + 1)
    let arg : Val A r := makeVal (.local p)
    let recur : Val A r → Prog g B q := recur1 f
    let body := (Build.runFrom (n + 2) (loop recur arg).quote).1.rep
    let approx : Nat → Args Value sig.args → Action σ (Value b) :=
      Nat.rec (fun _ => unavailable) (fun _ prev vs =>
        interpret m ctx.depth (bindRecursion ctx.recursion f prev)
          (bindArgs ctx.locals (.cons p .nil) vs) body)
    change Satisfies (atSupply m ctx n (Prog.fix loop x)) Q s
    unfold atSupply
    rw [quote_fix1]
    change expression ctx.locals x.expr = some v at known
    simp only [interpret, arguments, Args.traverseK, known]
    change Satisfies (approx ctx.depth (.cons v .nil)) Q s
    suffices allFuel : ∀ fuel v s, I fuel v s → Satisfies (approx fuel (.cons v .nil)) Q s from
      allFuel ctx.depth v s initial
    intro fuel
    induction fuel with
    | zero => exact fun v s h => (base v s h).elim
    | succ fuel ih =>
      intro value s inv
      let withRec := enterLoop ctx n hn (approx fuel)
      have room : withRec.next ≤ n + 1 := by simp [withRec]
      let here := extend withRec (n + 1) room value
      have ext := (extend_extends withRec _ room value).trans (enterLoop_extends ctx n hn (approx fuel))
      have obs : observe here arg = some value := by
        simp [observe, here, arg, p, extend, Context.locals, bindLocal, Local.fresh]
      have hypothesis : ∀ (child : Context σ) (arg' : Val A r) (v' : Value a) (s' : σ),
          child.Extends here → observe child arg' = some v' → I fuel v' s' →
            Satisfies (denote m child (recur arg')) Q s' := by
        intro child y vy sy extension seen invariant
        intro fresh _
        have lookup := extension.2.2.1 sig f (.cons vy .nil) (by simp [here, f, Local.fresh]; omega)
        change expression child.locals y.expr = some vy at seen
        simp only [atSupply, recur, recur1, Prog.quote_make, Build.runFrom_pure, interpret, Tree.perform,
          primitive, arguments, Args.traverseK, seen, supply]
        change Satisfies (child.recursion sig f (.cons vy .nil)) Q sy
        rw [lookup]
        have same : here.recursion sig f (.cons vy .nil) = approx fuel (.cons vy .nil) := by
          simp [here, extend, withRec, enterLoop, Context.recursion, bindRecursion, f]
        rw [same]
        exact ih _ _ invariant
      have h := step fuel here recur arg value s ext obs inv hypothesis (n + 2) (by simp [here])
      simpa only [Satisfies, atSupply, here, extend, withRec, enterLoop, reserve, Context.depth, Context.locals,
        Context.recursion, Context.contents_wrap, approx, bindArgs] using h)

end Oria.Verification
