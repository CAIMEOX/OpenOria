module

public import Oria.IR.Tree.Definition
public import Oria.Language.Object.Type
public import Oria.Language.Region
public import Oria.Language.ScoreGlobal
public import Oria.IR.Tree.Elaborated
public import Oria.Data.Sealed
import all Oria.IR.Tree.Elaborated
import all Oria.Data.Sealed

namespace Oria

universe u

open IR

/-- A staged object value indexed by its Lean source type. -/
public structure Val
    (A : Type) (r : Region := .any) {a : ObjTy} [Object A a] where
  private mk ::
  private representation : Sealed (A, r) (IR.Tree.Expr a)

set_option backward.privateInPublic true in
@[noinline] private def Val.expr {A : Type} {r : Region} {a : ObjTy} [Object A a]
    (value : Val A r) : IR.Tree.Expr a := value.representation.get

set_option backward.privateInPublic true in
/-- A graded object computation that quotes directly to structured Tree. -/
public structure Prog
    (g : Grade) (A : Type) (r : Region := .any) {a : ObjTy} [Object A a] where
  private mk ::
  private representation : Sealed (A, r) (IR.Tree.Build (IR.Tree.Tree g a))

private def Prog.quote {g : Grade} {A : Type} {r : Region} {a : ObjTy} [Object A a]
    (program : Prog g A r) : IR.Tree.Build (IR.Tree.Tree g a) := program.representation.get

/-- A command hole whose Tree expression is fixed while its source type remains hidden. -/
public structure EncodedVal (a : ObjTy) where
  private mk ::
  private representation : Sealed a (IR.Tree.Expr a)

private def EncodedVal.expr {a : ObjTy} (value : EncodedVal a) : IR.Tree.Expr a :=
  value.representation.get

namespace McFunction.Internal

/-- Inert compiler carrier. Its representation and eliminator are not public. -/
public structure Recipe where
  private mk ::
  private representation : Sealed () ElaboratedDef

end McFunction.Internal

set_option backward.privateInPublic true in
/-- Internal interpreter for a curried source function over one parameter telescope. -/
public class BuildFn (F : Type u) (sig : outParam Signature) where
  private mk ::
  private implementation : Sealed (F, sig)
    ((F → Args IR.Tree.Expr sig.args → IR.Tree.Build (IR.Tree.Tree sig.grade sig.result)) ×
      ((Args IR.Tree.Expr sig.args → IR.Tree.Build (IR.Tree.Tree sig.grade sig.result)) → F))
  private roundTrip : ∀ k xs, implementation.get.1 (implementation.get.2 k) xs = k xs

set_option backward.privateInPublic true in
@[noinline] private def BuildFn.lower {F : Type u} {sig : Signature} (fn : BuildFn F sig) :
    F → Args IR.Tree.Expr sig.args → IR.Tree.Build (IR.Tree.Tree sig.grade sig.result) :=
  (Sealed.get fn.implementation).1

set_option backward.privateInPublic true in
@[noinline] private def BuildFn.reify {F : Type u} {sig : Signature} (fn : BuildFn F sig) :
    (Args IR.Tree.Expr sig.args → IR.Tree.Build (IR.Tree.Tree sig.grade sig.result)) → F :=
  (Sealed.get fn.implementation).2

set_option backward.privateInPublic true in
@[noinline] private def makeVal {A : Type} {r : Region} {a : ObjTy} [Object A a]
    (expr : IR.Tree.Expr a) : Val A r :=
  ⟨Sealed.mk expr⟩

set_option backward.privateInPublic true in
@[noinline] private def makeProg {g : Grade} {A : Type} {r : Region} {a : ObjTy} [Object A a]
    (quote : IR.Tree.Build (IR.Tree.Tree g a)) : Prog g A r :=
  ⟨Sealed.mk quote⟩

private def makeEncodedVal {a : ObjTy} (expr : IR.Tree.Expr a) : EncodedVal a :=
  ⟨Sealed.mk expr⟩

@[simp] private theorem Val.expr_make {A : Type} {r : Region} {a : ObjTy} [Object A a]
    (expr : IR.Tree.Expr a) : (@makeVal A r a _ expr).expr = expr :=
  Sealed.get_mk expr

@[simp] private theorem Prog.quote_make {g : Grade} {A : Type} {r : Region} {a : ObjTy}
    [Object A a] (quote : IR.Tree.Build (IR.Tree.Tree g a)) : (@makeProg g A r a _ quote).quote = quote :=
  Sealed.get_mk quote

private def makeRecipe (elaborated : ElaboratedDef) : McFunction.Internal.Recipe :=
  ⟨Sealed.mk elaborated⟩

@[implicit_reducible] private def makeBuildFn {F : Type u} {sig : Signature}
    (lower :
      F →
      Args IR.Tree.Expr sig.args →
      IR.Tree.Build (IR.Tree.Tree sig.grade sig.result))
    (reify : (Args IR.Tree.Expr sig.args → IR.Tree.Build (IR.Tree.Tree sig.grade sig.result)) → F)
    (law : ∀ k xs, lower (reify k) xs = k xs) : BuildFn F sig :=
  ⟨Sealed.mk (lower, reify), by rw [Sealed.get_mk]; exact law⟩

private def ofExpr {A : Type} {r : Region} {a : ObjTy} [Object A a]
    (expr : IR.Tree.Expr a) : Val A r :=
  makeVal expr

private def reveal {A : Type} {r : Region} {a : ObjTy} {object : Object A a}
    (value : @Val A r a object) : IR.Tree.Expr a :=
  value.expr

/-- View a trusted native snapshot as its exact outer tag in the same region.
The cast changes the logical index; lowering retains the original word. -/
public def Nbt.asData {a : Type} [r : Nbt.Repr a] {k : Region} (v : Val (Nbt.Snapshot a) k) :
    Val (Nbt.Data (some r.schema.tag)) k :=
  private_decl% ofExpr (.unary .snapshotView (reveal v))

private def revealEncoded {a : ObjTy} (value : EncodedVal a) : IR.Tree.Expr a :=
  value.expr


public instance {A : Type} {r : Region} {a : ObjTy} {object : Object A a}
    (value : @Val A r a object) :
    CoeDep (@Val A r a object) value (EncodedVal a) where
  coe := private makeEncodedVal value.expr

/-- Forget a region guarantee while retaining the same object expression. -/
public instance {A : Type} {r : Region} {a : ObjTy} {object : Object A a} :
    CoeHead (@Val A r a object) (@Val A .any a object) where
  coe value := private makeVal value.expr

/-- Forget only the result guarantee, preserving the computation and its grade. -/
public instance {g : Grade} {A : Type} {r : Region} {a : ObjTy} {object : Object A a} :
    CoeHead (@Prog g A r a object) (@Prog g A .any a object) where
  coe program := private makeProg program.quote

private def revealRequest {route : Command.Signature}
    (request : Command.Call EncodedVal route) :
    Command.Call IR.Tree.Expr route :=
  request.map revealEncoded

private def perform {A : Type} {r : Region} {g : Grade} {a : ObjTy}
    [Object A a] (primitive : IR.Tree.Prim g a) : Prog g A r :=
  makeProg (pure (.perform primitive))

namespace Prog

/-- Transport a computation between equal grades. The do elaborator keeps this operation
explicit so source-level proofs can simplify grade normalization without opening the program. -/
@[expose] public def castGrade {g h : Grade} {A : Type} {a : ObjTy} {r : Region} [Object A a]
    (eq : g = h) (p : Prog g A r) : Prog h A r := eq ▸ p

public def weaken {g h : Grade} {A : Type} {a : ObjTy} {r : Region} [Object A a]
    (program : Prog g A r) (included : g.Below h := by decide) : Prog h A r :=
  makeProg (Functor.map (fun tree => tree.weaken included) program.quote)

public def pure {A : Type} {r : Region} {a : ObjTy} [Object A a]
    (value : Val A r) : Prog .pure A r :=
  makeProg (Pure.pure (IR.Tree.Tree.ret (reveal value)))

public def bind
    {g₁ g₂ : Grade}
    {A B : Type} {a b : ObjTy}
    {r q : Region}
    [Object A a] [Object B b]
    (program : Prog g₁ A r)
    (next : Val A r → Prog g₂ B q) :
    Prog (g₁.seq g₂) B q :=
  makeProg do
    let value ← program.quote
    IR.Tree.Build.bind value fun expression =>
      (next (ofExpr expression)).quote

/-- Execute a computation and retain its grade while discarding its logical result. -/
public def discard {g : Grade} {A : Type} {r : Region} {a : ObjTy} [Object A a]
    (program : Prog g A r) : Prog g Unit :=
  (Grade.seq_pure g) ▸ bind program (fun _ => pure (ofExpr .unit : Val Unit))

public def branch
    {g₁ g₂ : Grade}
    {A : Type} {r : Region} {a : ObjTy} [Object A a]
    (condition : Val Bool)
    (yes : Prog g₁ A r)
    (no : Prog g₂ A r) :
    Prog (g₁.join g₂) A r :=
  makeProg do
    let yes ← yes.quote
    let no ← no.quote
    Pure.pure (IR.Tree.Tree.branch (reveal condition) yes no)

end Prog

namespace Task

/-- Permit the runtime to park this computation when the current slice has insufficient fuel. -/
public def checkpoint : Prog .suspension Unit := perform (.checkpoint false)

/-- Continue this computation on the next game tick. -/
public def «yield» : Prog .suspension Unit := perform (.checkpoint true)

end Task

namespace Command

/-- Execute a native command; failure uses the computation's failure exit. -/
public def emit
    {route : Command.Signature}
    (request : Call EncodedVal route) :
    Prog request.grade Int32 := by
  simpa [revealRequest] using
    (perform (.command (revealRequest request)) : Prog _ Int32)

end Command

namespace Execute

private def scopedBody {g : Grade} {A : Type} {a : ObjTy} [Object A a]
    (scope : Scope EncodedVal) (body : Prog g A)
    (_supported : a = .unit ∨ a = .i32) (_synchronous : g.canSuspend = false) :
    Prog (scope.grade g) Unit :=
  makeProg do
    let tree ← body.quote
    let body ← IR.Tree.Build.bind tree fun value =>
      Pure.pure (IR.Tree.Tree.ret (if h : a = .i32 then h ▸ value else .i32 0))
    pure (IR.Tree.Tree.scoped (scope.map revealEncoded)
      ((Grade.seq_pure g) ▸ body))

/-- Run a Unit- or Int32-returning body per selected context. Failure stops that branch;
normal Unit completion supplies result zero. Lexical captures are retained. -/
public def forEach {g : Grade} {A : Type} {a : ObjTy} [Object A a]
    (steps : List (Step EncodedVal)) (body : Prog g A)
    (_supported : a = .unit ∨ a = .i32 := by first | exact Or.inl rfl | exact Or.inr rfl)
    (_synchronous : g.canSuspend = false := by decide) :
    Prog ((Scope.ofSteps steps).grade g) Unit :=
  scopedBody (Scope.ofSteps steps) body _supported _synchronous

/-- Resolve the selector once and run the synchronous body as its sole matching entity.
Zero or multiple matches skip the body. Failure ends its invocation, as in `forEach`. -/
public def asSingle {g : Grade} (selector : Oria.Command.Selector) (body : Prog g Unit)
    (_synchronous : g.canSuspend = false := by decide) :
    Prog ((Scope.ofSteps (v := EncodedVal) [.as selector]).grade g) Unit :=
  scopedBody {Scope.ofSteps [.as selector] with exactlyOne := true} body (.inl rfl) _synchronous

end Execute

namespace Option

public def none {A : Type} {a : ObjTy} [Object A a] : Prog .pure (Option A) :=
  perform (.construct .none .nil)

public def some {A : Type} {a : ObjTy} {object : Object A a}
    (value : @Val A .any a object) : Prog .pure (Option A) :=
  perform (.construct .some (.cons (reveal value) .nil))

/-- Eliminate an Option while binding its payload only in the success branch. -/
public def elim
    {noneGrade someGrade : Grade}
    {A B : Type} {a b : ObjTy} {r q : Region}
    [Object A a] [Object B b]
    (scrutinee : Val (Option A) r)
    (noneBranch : Prog noneGrade B q)
    (someBranch : Val A r → Prog someGrade B q) :
    Prog (noneGrade.join someGrade) B q :=
  makeProg do
    let noneBody ← noneBranch.quote
    IR.Tree.Build.caseUnary .none .some (reveal scrutinee) noneBody fun payload =>
      (someBranch (ofExpr payload)).quote

end Option


namespace Val

public def unit : Val Unit :=
  ofExpr .unit

end Val

namespace Bool

public def lit (value : Bool) : Val Bool :=
  ofExpr (.bool value)

public def not (value : Val Bool) : Val Bool := ofExpr (.unary .not (reveal value))

public def eq (left right : Val Bool) : Val Bool :=
  ofExpr (.binary .beq (reveal left) (reveal right))

public def and (left right : Val Bool) : Val Bool :=
  ofExpr (.ite (reveal left) (reveal right) (.bool false))

public def or (left right : Val Bool) : Val Bool :=
  ofExpr (.ite (reveal left) (.bool true) (reveal right))

end Bool

/-- Read a statically selected score. Constant tables produce a pure word. -/
@[expose] public def Score.Table.read {m n} (t : Score.Table m n) (i : Fin n) : Prog (Score.readGrade m) Int32 :=
  private_decl% (perform (A := Int32) (r := .any) (.memory (.scoreRead (t.slot i)) .nil))

/-- Replace one registered mutable word. Equal-value writes succeed. -/
@[expose] public def Score.Table.write {n} {r : Region} (t : Score.Table .mutable n) (i : Fin n) (v : Val Int32 r) :
    Prog Score.writeGrade Unit :=
  private_decl% (perform (A := Unit) (r := .any) (.memory (.scoreWrite (t.slot i)) (.cons (reveal v) .nil)))

private theorem score_read_eq {m n} (t : Score.Table m n) (i : Fin n) :
    t.read i = perform (A := Int32) (r := .any) (.memory (.scoreRead (t.slot i)) .nil) := rfl

private theorem score_write_eq {n r} (t : Score.Table .mutable n) (i : Fin n) (x : Val Int32 r) :
    t.write i x = perform (A := Unit) (r := .any) (.memory (.scoreWrite (t.slot i)) (.cons (reveal x) .nil)) := rfl

namespace I32

public def lit (value : Int32) : Val Int32 :=
  ofExpr (.i32 value)

public def neg {r : Region} (value : Val Int32 r) : Val Int32 :=
  ofExpr (.unary .neg (reveal value))

public def add {r q : Region} (left : Val Int32 r) (right : Val Int32 q) : Val Int32 :=
  ofExpr (.binary .add (reveal left) (reveal right))

public def sub {r q : Region} (left : Val Int32 r) (right : Val Int32 q) : Val Int32 :=
  ofExpr (.binary .sub (reveal left) (reveal right))

public def mul {r q : Region} (left : Val Int32 r) (right : Val Int32 q) : Val Int32 :=
  ofExpr (.binary .mul (reveal left) (reveal right))

/-- Native scoreboard division rounds down and exits through Failure on a zero divisor.
The signed overflow case wraps to `Int32.minValue`. -/
public def div {r q : Region} (left : Val Int32 r) (right : Val Int32 q) :
    Prog .failure Int32 :=
  perform (.divRem .quotient (reveal left) (reveal right))

/-- Native floor remainder, with Failure on a zero divisor. -/
public def mod {r q : Region} (left : Val Int32 r) (right : Val Int32 q) : Prog .failure Int32 :=
  perform (.divRem .remainder (reveal left) (reveal right))

/-- The smaller of two signed words. -/
public def min {r q : Region} (left : Val Int32 r) (right : Val Int32 q) : Val Int32 :=
  ofExpr (.binary .min (reveal left) (reveal right))

/-- The larger of two signed words. -/
public def max {r q : Region} (left : Val Int32 r) (right : Val Int32 q) : Val Int32 :=
  ofExpr (.binary .max (reveal left) (reveal right))

public def le {r q : Region} (left : Val Int32 r) (right : Val Int32 q) : Val Bool :=
  ofExpr (.binary .le (reveal left) (reveal right))

public def lt {r q : Region} (left : Val Int32 r) (right : Val Int32 q) : Val Bool :=
  ofExpr (.binary .lt (reveal left) (reveal right))

public def eq {r q : Region} (left : Val Int32 r) (right : Val Int32 q) : Val Bool :=
  ofExpr (.binary .eq (reveal left) (reveal right))

end I32

public instance {r q : Region} : HAdd (Val Int32 r) (Val Int32 q) (Val Int32) where
  hAdd := I32.add

public instance {r q : Region} : HSub (Val Int32 r) (Val Int32 q) (Val Int32) where
  hSub := I32.sub

public instance {r q : Region} : HMul (Val Int32 r) (Val Int32 q) (Val Int32) where
  hMul := I32.mul

public instance {r q : Region} : HDiv (Val Int32 r) (Val Int32 q) (Prog .failure Int32) where
  hDiv := I32.div

public instance {r q : Region} : HMod (Val Int32 r) (Val Int32 q) (Prog .failure Int32) where
  hMod := I32.mod

public instance {r : Region} : HMod (Val Int32 r) Nat (Prog .failure Int32) where
  hMod v n := I32.mod v (I32.lit (Int32.ofNat n))

public instance {r : Region} : HMod Nat (Val Int32 r) (Prog .failure Int32) where
  hMod n v := I32.mod (I32.lit (Int32.ofNat n)) v

public instance {r : Region} : HAdd (Val Int32 r) Nat (Val Int32) where
  hAdd v n := I32.add v (I32.lit (Int32.ofNat n))

public instance {r : Region} : HAdd Nat (Val Int32 r) (Val Int32) where
  hAdd n v := I32.add (I32.lit (Int32.ofNat n)) v

public instance {r : Region} : HSub (Val Int32 r) Nat (Val Int32) where
  hSub v n := I32.sub v (I32.lit (Int32.ofNat n))

public instance {r : Region} : HSub Nat (Val Int32 r) (Val Int32) where
  hSub n v := I32.sub (I32.lit (Int32.ofNat n)) v

public instance {r : Region} : HMul (Val Int32 r) Nat (Val Int32) where
  hMul v n := I32.mul v (I32.lit (Int32.ofNat n))

public instance {r : Region} : HMul Nat (Val Int32 r) (Val Int32) where
  hMul n v := I32.mul (I32.lit (Int32.ofNat n)) v

public instance {r : Region} : HDiv (Val Int32 r) Nat (Prog .failure Int32) where
  hDiv v n := I32.div v (I32.lit (Int32.ofNat n))

public instance {r : Region} : HDiv Nat (Val Int32 r) (Prog .failure Int32) where
  hDiv n v := I32.div (I32.lit (Int32.ofNat n)) v

public instance : Neg (Val Int32) where
  neg := I32.neg

public instance (n : Nat) : OfNat (Val Int32) n where
  ofNat := I32.lit (Int32.ofNat n)

@[simp] private theorem BuildFn.lower_reify {F : Type u} {sig : Signature} (fn : BuildFn F sig)
    (k : Args IR.Tree.Expr sig.args → IR.Tree.Build (IR.Tree.Tree sig.grade sig.result)) (xs : Args IR.Tree.Expr sig.args) :
    fn.lower (fn.reify k) xs = k xs := fn.roundTrip k xs

@[simp] private theorem ofExpr_reveal {A : Type} {r : Region} {a : ObjTy} [Object A a] (x : Val A r) :
    (ofExpr (reveal x) : Val A r) = x := by
  rcases x with ⟨payload⟩
  exact congrArg Val.mk (Sealed.mk_get payload)

private theorem BuildFn.lower_make {F : Type u} {sig : Signature}
    (l : F → Args IR.Tree.Expr sig.args → IR.Tree.Build (IR.Tree.Tree sig.grade sig.result))
    (r : (Args IR.Tree.Expr sig.args → IR.Tree.Build (IR.Tree.Tree sig.grade sig.result)) → F) :
    ∀ (law : ∀ k xs, l (r k) xs = k xs), (makeBuildFn l r law).lower = l := fun _ => congrArg Prod.fst (Sealed.get_mk (l, r))

private theorem BuildFn.reify_make {F : Type u} {sig : Signature}
    (l : F → Args IR.Tree.Expr sig.args → IR.Tree.Build (IR.Tree.Tree sig.grade sig.result))
    (r : (Args IR.Tree.Expr sig.args → IR.Tree.Build (IR.Tree.Tree sig.grade sig.result)) → F) :
    ∀ (law : ∀ k xs, l (r k) xs = k xs), (makeBuildFn l r law).reify = r := fun _ => congrArg Prod.snd (Sealed.get_mk (l, r))

@[implicit_reducible] private def programFn {A : Type} {r : Region} {a : ObjTy} {g : Grade} [Object A a] :
    BuildFn (Prog g A r) { args := [], result := a, grade := g } :=
  makeBuildFn (fun program arguments => match arguments with | .nil => program.quote)
    (fun quote => makeProg (quote .nil)) (by intro k xs; cases xs; exact Prog.quote_make _)

public instance {A : Type} {r : Region} {a : ObjTy} {g : Grade} [Object A a] :
    BuildFn (Prog g A r) { args := [], result := a, grade := g } :=
  private_decl% programFn

@[implicit_reducible] private def argumentFn {A : Type} {F : Type u} {r : Region} {a : ObjTy} {sig : Signature}
    [Object A a] [next : BuildFn F sig] : BuildFn (Val A r → F) { sig with args := a :: sig.args } :=
  makeBuildFn (fun build arguments => match arguments with
    | .cons expression rest => next.lower (build (ofExpr expression)) rest)
    (fun quote value => next.reify (fun rest => quote (.cons (reveal value) rest)))
    (by intro k xs; cases xs with | cons e es => simp [reveal, ofExpr])

public instance {A : Type} {F : Type u} {r : Region} {a : ObjTy} {sig : Signature}
    [Object A a] [next : BuildFn F sig] :
    BuildFn (Val A r → F) { sig with args := a :: sig.args } :=
  private_decl% argumentFn

@[simp] private theorem BuildFn.lower_program {A : Type} {r : Region} {a : ObjTy} {g : Grade}
    [Object A a] (p : Prog g A r) :
    (inferInstance : BuildFn (Prog g A r) ⟨[], a, g⟩).lower p .nil = p.quote := by
  change programFn.lower p .nil = p.quote
  rw [programFn, BuildFn.lower_make]

@[simp] private theorem BuildFn.reify_program {A : Type} {r : Region} {a : ObjTy} {g : Grade} [Object A a]
    (p : Args IR.Tree.Expr [] → IR.Tree.Build (IR.Tree.Tree g a)) :
    (inferInstance : BuildFn (Prog g A r) ⟨[], a, g⟩).reify p = makeProg (p .nil) := by
  change programFn.reify p = _
  rw [programFn, BuildFn.reify_make]

@[simp] private theorem BuildFn.lower_argument {A : Type} {F : Type u} {r : Region} {a : ObjTy} {sig : Signature}
    [Object A a] [next : BuildFn F sig] (f : Val A r → F) (x : IR.Tree.Expr a) (xs : Args IR.Tree.Expr sig.args) :
    (inferInstance : BuildFn (Val A r → F) { sig with args := a :: sig.args }).lower f (.cons x xs) =
      next.lower (f (ofExpr x)) xs := by
  change argumentFn.lower f (.cons x xs) = _
  rw [argumentFn, BuildFn.lower_make]
  rfl

@[simp] private theorem BuildFn.reify_argument {A : Type} {F : Type u} {r : Region} {a : ObjTy} {sig : Signature}
    [Object A a] [next : BuildFn F sig]
    (p : Args IR.Tree.Expr (a :: sig.args) → IR.Tree.Build (IR.Tree.Tree sig.grade sig.result)) (x : Val A r) :
    (inferInstance : BuildFn (Val A r → F) { sig with args := a :: sig.args }).reify p x =
      next.reify (fun xs => p (.cons (reveal x) xs)) := by
  change argumentFn.reify p x = _
  rw [argumentFn, BuildFn.reify_make]

@[implicit_reducible] private def regionFn {F : Region → Type u} {sig : Signature}
    [next : ∀ r, BuildFn (F r) sig] : BuildFn ({r : Region} → F r) sig :=
  makeBuildFn (fun build args => (next .any).lower (build (r := .any)) args)
    (fun quote {r} => (next r).reify quote) (fun k xs => (next .any).lower_reify k xs)

/-- Region polymorphism changes source guarantees without adding an object argument. -/
public instance {F : Region → Type u} {sig : Signature}
    [∀ r, BuildFn (F r) sig] : BuildFn ({r : Region} → F r) sig := private_decl% regionFn

@[simp] private theorem BuildFn.lower_region {F : Region → Type u} {sig : Signature}
    [next : ∀ r, BuildFn (F r) sig] (f : {r : Region} → F r) (xs : Args IR.Tree.Expr sig.args) :
    (inferInstance : BuildFn ({r : Region} → F r) sig).lower (@f) xs = (next .any).lower (@f .any) xs := by
  change regionFn.lower (@f) xs = _
  rw [regionFn, BuildFn.lower_make]

/-- Build one finite recursive definition over the source function's complete parameter telescope. -/
public def Prog.fix {g : Grade} {args : List ObjTy} {a : ObjTy} {F : Type u}
    [fn : BuildFn F ⟨args, a, g⟩] (body : F → F) : F :=
  fn.reify fun initial => IR.Tree.Build.fix
    (fun recur => fn.lower (body (fn.reify (fun values => Pure.pure (recur values))))) initial

/-- A source tuple of recursive functions, with one precise object signature per member.
The final unit marks the end of the telescope. -/
public class inductive RecFamily : (F : Type) → outParam (List Signature) → Type 1 where
  | nil : RecFamily Unit []
  | cons {F Fs : Type} {sig : Signature} {sigs : List Signature} [inst : BuildFn F sig] :
      RecFamily Fs sigs → RecFamily (F × Fs) (sig :: sigs)

public instance : RecFamily Unit [] := .nil
public instance {F Fs : Type} {sig : Signature} {sigs : List Signature} [BuildFn F sig]
    [rest : RecFamily Fs sigs] : RecFamily (F × Fs) (sig :: sigs) := .cons rest

private def RecFamily.references {F : Type} {gs : List Signature} : RecFamily F gs → Args Local gs → F
  | .nil, .nil => ()
  | .cons (sig := sig) (inst := fn) rest, .cons key keys =>
    (fn.reify (fun xs => pure (IR.Tree.Tree.perform (.recur key xs))), rest.references keys)

private def RecFamily.members {F : Type} {gs : List Signature} : RecFamily F gs → Args Local gs → F → IR.Tree.Build IR.Tree.Members
  | .nil, .nil, _ => IR.Tree.Build.noMembers
  | .cons (inst := fn) rest, .cons key keys, (f, fs) => IR.Tree.Build.member key (fn.lower f) (rest.members keys fs)

/-- Bind a simultaneous group of local functions in a lexical continuation. The bodies
and the continuation see the same typed tuple of recursive references. -/
public def Prog.letRec {F A : Type} {gs : List Signature} {a : ObjTy} {g : Grade} {r : Region}
    [group : RecFamily F gs] [Object A a] (bodies : F → F) (entry : F → Prog g A r) : Prog g A r :=
  private_decl% (makeProg (IR.Tree.Build.group
    (fun keys => group.members keys (bodies (group.references keys)))
    (fun keys => (entry (group.references keys)).quote)))

namespace Builder

/-- Quote one accepted source builder directly to a structured Tree definition. -/
private def quoteDefinition
    {F : Type u} {sig : Signature}
    (source : Lean.Name)
    (build : F)
    [builder : BuildFn F sig] :
    ElaboratedDef :=
  ⟨source, sig, IR.Tree.Def.build (builder.lower build)⟩

end Builder

namespace McFunction.Internal

/-- Capture a builder in an inert value for the compiler attribute. -/
public def capture
    {F : Type u} {sig : Signature}
    (source : Lean.Name)
    (build : F)
    [BuildFn F sig] : Recipe :=
  makeRecipe (Builder.quoteDefinition source build)

private def Recipe.compile (recipe : Recipe) : ElaboratedDef :=
  recipe.representation.get

end McFunction.Internal

end Oria
