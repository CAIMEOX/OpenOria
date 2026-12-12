module

public import Oria.Language.Control
public import Std.Do.Triple
import all Oria.Language.Builder
import all Oria.Language.Control
import all Oria.Language.Failure
import all Oria.Data.Sealed
import all Oria.IR.Common.Local
import all Oria.IR.Tree.Syntax
import all Oria.IR.Tree.Build
import all Oria.IR.Tree.Definition

set_option doc.verso true
set_option linter.missingDocs true

namespace Oria.Verification

open Oria.IR Oria.IR.Tree Std.Do

/-- Logical object values. Constructor payloads are independent of their machine layout. -/
public inductive Value : ObjTy → Type where
  | unit : Value .unit
  | bool : Bool → Value .bool
  | i32 : Int32 → Value .i32
  | nbt {t : Option Nbt.Tag} : Nbt.ValueAt t → Value (.nbt t)
  | snapshot {s : Nbt.Schema} : Nbt.Value s.tag → Value (.snapshot s)
  | nbtRef {s : Nbt.Schema} : Nat → Value (.nbtRef s)
  | ref {a : ObjTy} : Nat → Value (.ref a)
  | none {a : ObjTy} : Value (.option a)
  | some {a : ObjTy} : Value a → Value (.option a)
  | data {id : TypeId} {fields : List ObjTy} :
      CtorRef id fields → Args Value fields → Value (.data id)

private structure EscapePayload where
  kind : ObjTy
  key : Local kind
  value : Value kind

/-- A lexical return and its typed payload. Only the enclosing block can consume it. -/
public structure Escape where
  private mk ::
  private payload : Sealed Unit EscapePayload

private def newEscape {a : ObjTy} (key : Local a) (value : Value a) : Escape :=
  ⟨Sealed.mk ⟨a, key, value⟩⟩

/-- Normal return, lexical return, and recoverable Failure all retain the final state. -/
public abbrev Shape (σ : Type) : PostShape := .except Escape (.except Unit (.arg σ .pure))

/-- The standard predicate-transformer monad at the source-language postcondition shape. -/
public abbrev Action (σ α : Type) := PredTrans (Shape σ) α

/-- Use a source action directly with {name}`Std.Do.Triple` and {lit}`mvcgen`. -/
public instance {σ : Type} : WPMonad (Action σ) (Shape σ) where
  wp := id
  wp_pure _ := rfl
  wp_bind _ _ := rfl

/-- Failure preserves the state at the failing operation. -/
public def failure {σ α : Type} : Action σ α :=
  PredTrans.pushExcept <| (PredTrans.throw () : PredTrans (.except Unit (.arg σ .pure)) (Except Escape α))

/-- An unmodeled operation, invalid lexical reference, or exhausted recursion bound. Its
precondition is false even when the specification allows recoverable Failure. -/
public def unavailable {σ α : Type} : Action σ α := PredTrans.const fun _ => ⟨False⟩

/-- Lift a native operation with possibly many outcomes: at least one outcome must exist,
and every outcome must satisfy its normal or Failure postcondition. -/
@[expose] public def ofRelation {σ α : Type} (outcome : σ → Except Unit α → σ → Prop) : Action σ α where
  trans q s := ⟨(∃ r t, outcome s r t) ∧
    ∀ r t, outcome s r t → (match r with | .ok v => q.1 v t | .error u => q.2.2.1 u t).down⟩
  conjunctiveRaw := by
    intro p q
    apply SPred.bientails.of_eq
    funext s
    apply SPred.ext_nil
    change (_ ∧ _) ↔ (_ ∧ _)
    constructor
    · rintro ⟨existsResult, h⟩
      exact ⟨⟨existsResult, fun r t step => by cases r <;> exact (h _ _ step).1⟩,
        ⟨existsResult, fun r t step => by cases r <;> exact (h _ _ step).2⟩⟩
    · rintro ⟨⟨existsResult, p⟩, _, q⟩
      exact ⟨existsResult, fun r t step => by cases r <;> exact ⟨p _ _ step, q _ _ step⟩⟩

/-- A deterministic native operation which retains state on either result. -/
@[expose] public def ofState {σ α : Type} (run : σ → Except Unit α × σ) : Action σ α where
  trans q s := match run s with
    | (.ok v, t) => q.1 v t
    | (.error u, t) => q.2.2.1 u t
  conjunctiveRaw := by
    intro p q
    apply SPred.bientails.of_eq
    funext s
    cases h : run s with
    | mk result t => cases result <;> simp only [h, SPred.and_cons] <;> rfl

/-- An effect model for the source interpreter. Arithmetic, constructors, local binding,
and recovery are fixed by the language. An application supplies only the environmental
operations it uses. Uninterpreted operations have no justified executions. -/
public structure Model (σ : Type) where
  /-- Interference permitted at a checkpoint. The argument distinguishes forced suspension. -/
  resume : Bool → σ → σ → Prop := fun _ s t => s = t
  /-- Native memory operations. -/
  memory : ∀ {g fields a}, MemoryOp g fields a → Args Value fields → Action σ (Value a) :=
    fun _ _ => unavailable
  /-- Named calls in the current link environment. -/
  call : ∀ {sig}, DeclRef sig → Args Value sig.args → Action σ (Value sig.result) :=
    fun _ _ => unavailable
  /-- Native command contract in the current world. -/
  command : ∀ {route}, Command.Call Value route → Action σ (Value .i32) := fun _ => unavailable
  /-- Interpret context traversal around an I32 action. -/
  inContext : Execute.Scope Value → Action σ (Value .i32) → Action σ (Value .unit) :=
    fun _ _ => unavailable

/-- Pure computations use this model without introducing external operations. -/
public def Model.pure (σ : Type) : Model σ := {}

private abbrev Locals := (a : ObjTy) → Nat → Option (Value a)

private def bindLocal {a : ObjTy} (env : Locals) (x : Local a) (v : Value a) : Locals :=
  fun b n => if n = x.serial then if h : a = b then some (h ▸ v) else none else env b n

private def bindArgs {as : List ObjTy} (env : Locals) : Args Local as → Args Value as → Locals
  | .nil, .nil => env
  | .cons x xs, .cons v vs => bindArgs (bindLocal env x v) xs vs

private abbrev Recursions (σ : Type) :=
  (sig : Signature) → Local sig → Args Value sig.args → Action σ (Value sig.result)

private def bindRecursion {σ : Type} {sig : Signature} (env : Recursions σ) (x : Local sig)
    (k : Args Value sig.args → Action σ (Value sig.result)) : Recursions σ :=
  fun t y vs => if h : sig = t then if (h ▸ x) = y then (h ▸ k) vs else env t y vs else env t y vs

private def getFields {a : ObjTy} {as : List ObjTy} : Constructor a as → Value a → Option (Args Value as)
  | .data c, .data (fields := bs) d args =>
    if h : bs = as then if (h ▸ d) = c then some (h ▸ args) else none else none
  | .none, .none => some .nil
  | .some, .some x => some (.cons x .nil)
  | .none, .some _ | .some, .none => none

/-- Read the host Int32 carried by an I32 object value. -/
@[expose] public def Value.word : Value .i32 → Int32
  | .i32 x => x

/-- Read the host Boolean carried by a Boolean object value. -/
@[expose] public def Value.flag : Value .bool → Bool
  | .bool x => x

/-- Forget the logical schema while retaining its exact outer tag and native contents. -/
@[expose] public def snapshotData {s : Nbt.Schema} : Value (.snapshot s) → Value (.nbt (some s.tag))
  | .snapshot value => .nbt value

private def unary {a b : ObjTy} : UnaryOp a b → Value a → Value b
  | .snapshotView => snapshotData
  | .not => fun x => .bool (!x.flag)
  | .neg => fun x => .i32 (-x.word)

private def binary {a b c : ObjTy} : BinaryOp a b c → Value a → Value b → Value c
  | .add => fun x y => .i32 (x.word + y.word)
  | .sub => fun x y => .i32 (x.word - y.word)
  | .mul => fun x y => .i32 (x.word * y.word)
  | .min => fun x y => .i32 (min x.word y.word)
  | .max => fun x y => .i32 (max x.word y.word)
  | .le => fun x y => .bool (decide (x.word ≤ y.word))
  | .lt => fun x y => .bool (decide (x.word < y.word))
  | .eq => fun x y => .bool (x.word == y.word)
  | .beq => fun x y => .bool (x.flag == y.flag)

private def expression {a : ObjTy} (env : Locals) : Expr a → Option (Value a)
  | .local x => env a x.serial
  | .unit => some .unit
  | .bool x => some (.bool x)
  | .i32 x => some (.i32 x)
  | .unary op x => (expression env x).map (unary op)
  | .binary op x y => binary op <$> expression env x <*> expression env y
  | .ite guard yes no => do
    let b ← expression env guard
    if b.flag then expression env yes else expression env no
  | .project c x obj => do
    let fields ← getFields (.data c) (← expression env obj)
    pure (x.lookup fields)

mutual
  private def pattern {a : ObjTy} {as : List ObjTy} : Pattern a as → Value a → Option (Args Value as)
    | .any, _ => some .nil
    | .bind, v => some (.cons v .nil)
    | .i32 n, .i32 v => if n = v then some .nil else none
    | .ctor c ps, v => getFields c v >>= patterns ps

  private def patterns {as bs : List ObjTy} : Patterns as bs → Args Value as → Option (Args Value bs)
    | .nil, .nil => some .nil
    | .cons p ps, .cons v vs => Args.append <$> pattern p v <*> patterns ps vs
end

private def supply {σ α β : Type} (v : Option α) (next : α → Action σ β) : Action σ β :=
  v.elim unavailable next

private def arguments {σ β : Type} {as : List ObjTy} (env : Locals) (xs : Args Expr as)
    (k : Args Value as → Action σ β) : Action σ β :=
  xs.traverseK (fun x => supply (expression env x)) k

private def construct {a : ObjTy} {as : List ObjTy} : Constructor a as → Args Value as → Value a
  | .data c, xs => .data c xs
  | .none, .nil => .none
  | .some, .cons x .nil => .some x

private def recoveryPost {σ α : Type} (h : Action σ α) (q : PostCond α (Shape σ)) : PostCond α (Shape σ) :=
  (q.1, q.2.1, fun _ => h.apply q, q.2.2.2)

private def recover {σ α : Type} (p h : Action σ α) : Action σ α where
  trans q := p.apply (recoveryPost h q)
  conjunctiveRaw := by
    intro p' q'
    apply SPred.bientails.of_eq
    rw [← (p.conjunctive _ _).to_eq]
    apply congrArg p.apply
    simp only [recoveryPost, PostCond.and, ExceptConds.and]
    change (_, _, fun _ => h.apply (p' ∧ₚ q'), _) = _
    rw [(h.conjunctive p' q').to_eq]

private def escapePayload {a : ObjTy} (x : Local a) (e : EscapePayload) : Option (Value a) :=
  if h : e.kind = a then if (h ▸ e.key) = x then some (h ▸ e.value) else none else none

private def escapeValue {a : ObjTy} (x : Local a) (e : Escape) : Option (Value a) :=
  escapePayload x e.payload.get

@[simp] private theorem escapeValue_new {a : ObjTy} (x : Local a) (v : Value a) :
    escapeValue x (newEscape x v) = some v := by
  calc
    _ = escapePayload x ⟨a, x, v⟩ := congrArg (escapePayload x) (Sealed.get_mk _)
    _ = _ := by simp [escapePayload]

private def interceptPost {σ : Type} {a : ObjTy} (x : Local a) (q : PostCond (Value a) (Shape σ)) :
    PostCond (Value a) (Shape σ) :=
  (q.1, fun e => (escapeValue x e).elim (q.2.1 e) q.1, q.2.2)

private def intercept {σ : Type} {a : ObjTy} (x : Local a) (p : Action σ (Value a)) :
    Action σ (Value a) where
  trans q := p.apply (interceptPost x q)
  conjunctiveRaw := by
    intro p' q'
    apply SPred.bientails.of_eq
    rw [← (p.conjunctive _ _).to_eq]
    apply congrArg p.apply
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    funext e
    simp only [interceptPost, ExceptConds.and]
    cases escapeValue x e <;> rfl

private def memoryAction {σ : Type} (model : Model σ) {g : Grade} {as : List ObjTy} {a : ObjTy} :
    MemoryOp g as a → Args Value as → Action σ (Value a)
  | .scoreRead (mode := mode) slot, .nil =>
    match mode with
    | .constant => pure (.i32 slot.value)
    | .mutable => model.memory (.scoreRead slot) .nil
  | op, xs => model.memory op xs

private def primitive {σ : Type} {g : Grade} {a : ObjTy} (model : Model σ)
    (rs : Recursions σ) (env : Locals) : Prim g a → Action σ (Value a)
  | .divRem op x y => supply (expression env x) fun (.i32 x) =>
    supply (expression env y) fun (.i32 y) =>
      (op.eval x y).elim failure (pure ∘ Value.i32)
  | .checkpoint forced => ofRelation fun s r t => r = .ok .unit ∧ model.resume forced s t
  | .construct c xs => arguments env xs (pure ∘ construct c)
  | .memory op xs => arguments env xs (memoryAction model op)
  | .command req => req.traverseK (fun x => supply (expression env x)) model.command
  | .call f xs => arguments env xs (model.call f)
  | .recur f xs => arguments env xs (rs _ f)
  | .execute ec f xs => ec.traverseK (fun x => supply (expression env x)) fun ec =>
    model.inContext ec (arguments env xs (model.call f))

private def groupZero {σ : Type} (outer : Recursions σ) : MembersRep → Recursions σ
  | .nil => outer
  | .cons key _ _ rest => groupZero (bindRecursion outer key (fun _ => unavailable)) rest

mutual
  private def interpret {σ : Type} {g : Grade} {a : ObjTy} (model : Model σ)
      (depth : Nat) (rs : Recursions σ) (env : Locals) : TreeRep g a → Action σ (Value a)
    | .fail => failure
    | .ret e => supply (expression env e) pure
    | .perform p => primitive model rs env p
    | .bind x p k => interpret model depth rs env p >>= fun v =>
      interpret model depth rs (bindLocal env x v) k
    | .catching p h => recover (interpret model depth rs env p) (interpret model depth rs env h)
    | .branch c yes no => supply (expression env c) fun (.bool c) =>
      if c then interpret model depth rs env yes else interpret model depth rs env no
    | .weaken _ p => interpret model depth rs env p
    | .block x p => intercept x (interpret model depth rs env p)
    | .leave x e => supply (expression env e) fun v => PredTrans.throw (newEscape x v)
    | .matchMany xs rows => arguments env xs (interpretRows model depth rs env rows)
    | .scoped ec p => ec.traverseK (fun x => supply (expression env x)) fun ec =>
      model.inContext ec (interpret model depth rs env p)
    | .fix (sig := sig) f ps body xs => arguments env xs <|
      Nat.rec (motive := fun _ => Args Value sig.args → Action σ (Value sig.result)) (fun _ => unavailable)
        (fun _ k vs => interpret model depth (bindRecursion rs f k) (bindArgs env ps vs) body) depth
    | .group ds entry =>
      let init := groupZero rs ds
      let dispatch := Nat.rec (motive := fun _ => Recursions σ) init
        (fun _ prev => interpretMembers model depth prev env rs ds) depth
      interpret model depth dispatch env entry
  termination_by structural tree => tree

  private def interpretMembers {σ : Type} (m : Model σ) (depth : Nat) (inner : Recursions σ)
      (env : Locals) (outer : Recursions σ) : MembersRep → Recursions σ
    | .nil => outer
    | .cons key ps body rest => interpretMembers m depth inner env
        (bindRecursion outer key (fun vs => interpret m depth inner (bindArgs env ps vs) body)) rest
  termination_by structural ds => ds

  private def interpretRows {σ : Type} {as : List ObjTy} {gs : List Grade} {a : ObjTy} (model : Model σ)
      (depth : Nat) (rs : Recursions σ) (env : Locals) (rows : RowsRep as a gs) (vs : Args Value as) :
      Action σ (Value a) :=
    match rows with
    | .nil => failure
    | .cons (.mk ps xs body) rest =>
      match patterns ps vs with
      | none => interpretRows model depth rs env rest vs
      | some vs => interpret model depth rs (bindArgs env xs vs) body
  termination_by structural rows
end

private structure Lexical (σ : Type) where
  depth : Nat
  recursion : Recursions σ
  locals : Locals
  next : Nat
  fresh : ∀ a n, next ≤ n → locals a n = none

/-- An abstract lexical environment. Clients reason about observations in the scope, not
the supply, bindings or recursive handlers in its sealed representation. -/
public structure Context (σ : Type) where
  private mk ::
  private representation : Sealed σ (Lexical σ)

private def Context.contents {σ : Type} (ctx : Context σ) : Lexical σ := ctx.representation.get
private def Context.wrap {σ : Type} (ctx : Lexical σ) : Context σ := ⟨Sealed.mk ctx⟩
@[simp] private theorem Context.contents_wrap {σ : Type} (ctx : Lexical σ) :
    (Context.wrap ctx).contents = ctx := Sealed.get_mk _

private abbrev Context.depth {σ : Type} (ctx : Context σ) := ctx.contents.depth
private abbrev Context.recursion {σ : Type} (ctx : Context σ) := ctx.contents.recursion
private abbrev Context.locals {σ : Type} (ctx : Context σ) := ctx.contents.locals
private abbrev Context.next {σ : Type} (ctx : Context σ) := ctx.contents.next
private abbrev Context.fresh {σ : Type} (ctx : Context σ) := ctx.contents.fresh

/-- Start a closed computation with a bound on each runtime recursive group. Host staging
recursion and ordinary lexical steps consume none of this bound. -/
public def Context.empty (σ : Type) (recursionDepth : Nat := 1024) : Context σ :=
  private_decl% (Context.wrap ⟨recursionDepth, fun _ _ _ => unavailable, fun _ _ => none, 0, fun _ _ _ => rfl⟩)

/-- Every value available in the original scope is available with the same meaning in the new scope. -/
public def Context.Extends {σ : Type} (dst src : Context σ) : Prop :=
  private_decl% (src.next ≤ dst.next ∧
    (∀ a n v, src.locals a n = some v → dst.locals a n = some v) ∧
    (∀ sig (name : Local sig) args, name.serial < src.next →
      dst.recursion sig name args = src.recursion sig name args) ∧ dst.depth = src.depth)

/-- A lexical environment can reuse its own observations and recursive contracts. -/
public theorem Context.Extends.refl {σ : Type} (ctx : Context σ) : ctx.Extends ctx :=
  private_decl% ⟨Nat.le_refl _, fun _ _ _ h => h, fun _ _ _ _ => rfl, rfl⟩

/-- Nested extensions retain all previously scoped values and recursive calls. -/
public theorem Context.Extends.trans {σ : Type} {a b c : Context σ} (bc : c.Extends b) (ab : b.Extends a) :
    c.Extends a := private_decl% ⟨Nat.le_trans ab.1 bc.1,
    fun _ _ _ h => bc.2.1 _ _ _ (ab.2.1 _ _ _ h),
    fun _ _ _ h => (bc.2.2.1 _ _ _ (Nat.lt_of_lt_of_le h ab.1)).trans (ab.2.2.1 _ _ _ h),
    bc.2.2.2.trans ab.2.2.2⟩

private def reserve {σ : Type} (ctx : Context σ) (n : Nat) (h : ctx.next ≤ n) : Context σ :=
  Context.wrap { ctx.contents with
    next := n + 1
    fresh := fun a k hk => ctx.fresh a k (Nat.le_trans h (Nat.le_trans (Nat.le_succ _) hk)) }

@[simp] private theorem reserve_next {σ : Type} (ctx : Context σ) (n : Nat) (h : ctx.next ≤ n) :
    (reserve ctx n h).next = n + 1 := by simp [reserve, Context.next]

private theorem reserve_extends {σ : Type} (ctx : Context σ) (n : Nat) (h : ctx.next ≤ n) :
    (reserve ctx n h).Extends ctx := by
  simp only [Context.Extends, reserve, Context.next, Context.locals, Context.recursion, Context.depth, Context.contents_wrap]
  exact ⟨Nat.le_trans h (Nat.le_succ _), fun _ _ _ elem => elem, fun _ _ _ _ => trivial, trivial⟩

private def extend {σ : Type} {a : ObjTy} (ctx : Context σ) (n : Nat) (h : ctx.next ≤ n)
    (v : Value a) : Context σ :=
  Context.wrap { ctx.contents with
    next := n + 1
    locals := bindLocal ctx.locals (Local.fresh n) v
    fresh := fun b k hk => by
      have different : k ≠ n := by omega
      simpa [bindLocal, Local.fresh, different] using
        ctx.fresh b k (Nat.le_trans h (Nat.le_trans (Nat.le_succ _) hk)) }

@[simp] private theorem extend_next {σ : Type} {a : ObjTy} (ctx : Context σ) (n : Nat) (h : ctx.next ≤ n)
    (v : Value a) : (extend ctx n h v).next = n + 1 := by simp [extend, Context.next]

private theorem extend_extends {σ : Type} {a : ObjTy} (ctx : Context σ) (n : Nat) (h : ctx.next ≤ n)
    (v : Value a) : (extend ctx n h v).Extends ctx := by
  simp only [Context.Extends, extend, Context.next, Context.locals, Context.recursion, Context.depth, Context.contents_wrap]
  refine ⟨Nat.le_trans h (Nat.le_succ _), ?_, fun _ _ _ _ => trivial, trivial⟩
  intro b k y hv
  by_cases eq : k = n
  · subst k; simp [ctx.fresh b n h] at hv
  · simpa [bindLocal, Local.fresh, eq] using hv

set_option backward.privateInPublic true in
private def observeExpr {σ : Type} {a : ObjTy} (ctx : Context σ) (e : Expr a) : Option (Value a) :=
  expression ctx.locals e

@[simp] private theorem observeExpr_eq {σ : Type} {a : ObjTy} (ctx : Context σ) (e : Expr a) :
    observeExpr ctx e = expression ctx.locals e := rfl

set_option backward.privateInPublic true in
set_option backward.privateInPublic.warn false in
/-- Observe a staged value at a lexical point. The result is absent for an out-of-scope value
or an ill-typed projection. The observation does not expose any compiler syntax. -/
@[expose] public def observe {σ A : Type} {a : ObjTy} {r : Region} [Object A a]
    (ctx : Context σ) (v : Val A r) : Option (Value a) :=
  observeExpr ctx v.expr

private def allSupplies {σ α : Type} (lo : Nat) (p : Nat → Action σ α) : Action σ α where
  trans q s := ⟨∀ n, lo ≤ n → ((p n).apply q s).down⟩
  conjunctiveRaw := by
    intro p' q'
    apply SPred.bientails.of_eq
    funext s
    apply SPred.ext_nil
    change (∀ n, lo ≤ n → _) ↔ (∀ n, lo ≤ n → _) ∧ (∀ n, lo ≤ n → _)
    simp only [fun n => congrFun ((p n).conjunctive p' q').to_eq s]
    exact ⟨fun h => ⟨fun n hn => (h n hn).1, fun n hn => (h n hn).2⟩,
      fun h n hn => ⟨h.1 n hn, h.2 n hn⟩⟩

private theorem allSupplies_const {σ α : Type} (lo : Nat) (p : Action σ α) : allSupplies lo (fun _ => p) = p := by
  apply PredTrans.ext; intro q; funext s; apply SPred.ext_nil
  exact ⟨fun h => h lo (Nat.le_refl _), fun h _ _ => h⟩

private def atSupply {σ A : Type} {g : Grade} {a : ObjTy} {r : Region} [Object A a]
    (m : Model σ) (ctx : Context σ) (n : Nat) (p : Prog g A r) : Action σ (Value a) :=
  interpret m ctx.depth ctx.recursion ctx.locals (Build.runFrom n p.quote).1.rep

/-- Interpret the exact sealed program that quotes to the compiler's source Tree. The
predicate transformer ranges over all fresh supplies for this scope, so the observable
specification is uniform in binder identities. -/
public def denote {σ A : Type} {g : Grade} {a : ObjTy} {r : Region} [Object A a]
    (m : Model σ) (ctx : Context σ) (p : Prog g A r) : Action σ (Value a) :=
  private_decl% allSupplies ctx.next (fun n => atSupply m ctx n p)

/-- Evaluate a predicate transformer at a concrete initial state with a normal-return
postcondition. Both Failure and an uncaught lexical return are ruled out. -/
@[expose] public def Returns {σ α : Type} (act : Action σ α) (s : σ) (q : α → σ → Prop) : Prop :=
  (act.apply (PostCond.noThrow (fun v t => ⟨q v t⟩)) s).down

/-- Use a plain Lean state predicate as the precondition of a standard triple. -/
@[expose] public def assertion {σ : Type} (p : σ → Prop) : Assertion (Shape σ) :=
  fun s => ⟨p s⟩

/-- A normal-return postcondition with explicit final state. -/
@[expose] public def returning {σ α : Type} (p : α → σ → Prop) : PostCond α (Shape σ) :=
  PostCond.noThrow fun a s => ⟨p a s⟩

/-- Pointwise form of a standard postcondition, convenient in ordinary Lean proofs. -/
@[expose] public def Satisfies {σ α : Type} (act : Action σ α) (q : PostCond α (Shape σ)) (s : σ) : Prop :=
  (act.apply q s).down

/-- Constructor for a postcondition with an explicit Failure branch. An uncaught lexical
return is ruled out. -/
@[expose] public def post {σ α : Type} (success : α → σ → Prop) (failed : σ → Prop) :
    PostCond α (Shape σ) :=
  (fun x s => ⟨success x s⟩, fun _ _ => ⟨False⟩, fun _ s => ⟨failed s⟩, PUnit.unit)

/-- A logical return whose operand must be in scope. -/
public def valueAction {σ α : Type} (v : Option α) : Action σ α :=
  supply v pure

@[simp] private theorem expression_local {a : ObjTy} (env : Locals) (x : Local a) :
    expression env (.local x) = env a x.serial := rfl

/-- The value of a Unit literal. -/
@[simp] public theorem observe_unit {σ : Type} (ctx : Context σ) :
    observe ctx Val.unit = some .unit :=
  private_decl% (by simp [observe, Val.unit, ofExpr, expression])

/-- The value of an I32 literal. -/
@[simp] public theorem observe_i32 {σ : Type} (ctx : Context σ) (x : Int32) :
    observe ctx (I32.lit x) = some (.i32 x) :=
  private_decl% (by simp [observe, I32.lit, ofExpr, expression])

/-- Natural literals in object expressions use the same wrapping conversion as the builder. -/
@[simp] public theorem observe_nat {σ : Type} (ctx : Context σ) (n : Nat) :
    observe ctx (OfNat.ofNat (α := Val Int32) n) = some (.i32 (Int32.ofNat n)) :=
  observe_i32 ctx _

/-- The value of a Boolean literal. -/
@[simp] public theorem observe_bool {σ : Type} (ctx : Context σ) (x : Bool) :
    observe ctx (Oria.Bool.lit x) = some (.bool x) :=
  private_decl% (by simp [observe, Oria.Bool.lit, ofExpr, expression])

private theorem observe_unary {σ A B : Type} {a b : ObjTy} {r : Region} [Object A a] [Object B b]
    (ctx : Context σ) (op : UnaryOp a b) (x : Val A r) :
    observe ctx (ofExpr (r := .any) (.unary op (reveal x)) : Val B) = (observe ctx x).map (unary op) := by
  simp [observe, ofExpr, reveal, expression]

private theorem observe_binary {σ A B C : Type} {a b c : ObjTy} {r q : Region}
    [Object A a] [Object B b] [Object C c] (ctx : Context σ) (op : BinaryOp a b c)
    (x : Val A r) (y : Val B q) :
    observe ctx (ofExpr (r := .any) (.binary op (reveal x) (reveal y)) : Val C) =
      (binary op <$> observe ctx x <*> observe ctx y) := by
  simp [observe, ofExpr, reveal, expression]

/-- Signed I32 negation, including wrapping at the minimum value. -/
@[simp] public theorem observe_neg {σ : Type} {r : Region} (ctx : Context σ) (x : Val Int32 r) :
    observe ctx (I32.neg x) = (observe ctx x).map (fun a => .i32 (-a.word)) :=
  private_decl% observe_unary ctx .neg x

/-- Boolean negation is strict in its single operand. -/
@[simp] public theorem observe_not {σ : Type} (ctx : Context σ) (x : Val Bool) :
    observe ctx (Oria.Bool.not x) = (observe ctx x).map (fun a => .bool (!a.flag)) :=
  private_decl% observe_unary ctx .not x

/-- I32 addition uses host {name}`Int32` wrapping addition. -/
@[simp] public theorem observe_add {σ : Type} {r q : Region} (ctx : Context σ)
    (x : Val Int32 r) (y : Val Int32 q) :
    observe ctx (I32.add x y) =
      ((fun a b => Value.i32 (a.word + b.word)) <$> observe ctx x <*> observe ctx y) :=
  private_decl% observe_binary ctx .add x y

/-- I32 subtraction uses host {name}`Int32` wrapping subtraction. -/
@[simp] public theorem observe_sub {σ : Type} {r q : Region} (ctx : Context σ)
    (x : Val Int32 r) (y : Val Int32 q) :
    observe ctx (I32.sub x y) =
      ((fun a b => Value.i32 (a.word - b.word)) <$> observe ctx x <*> observe ctx y) :=
  private_decl% observe_binary ctx .sub x y

/-- I32 multiplication uses host {name}`Int32` wrapping multiplication. -/
@[simp] public theorem observe_mul {σ : Type} {r q : Region} (ctx : Context σ)
    (x : Val Int32 r) (y : Val Int32 q) :
    observe ctx (I32.mul x y) =
      ((fun a b => Value.i32 (a.word * b.word)) <$> observe ctx x <*> observe ctx y) :=
  private_decl% observe_binary ctx .mul x y

/-- Signed minimum observes both operands. -/
@[simp] public theorem observe_min {σ : Type} {r q : Region} (ctx : Context σ) (x : Val Int32 r) (y : Val Int32 q) :
    observe ctx (I32.min x y) = ((fun a b => Value.i32 (min a.word b.word)) <$> observe ctx x <*> observe ctx y) :=
  private_decl% observe_binary ctx .min x y

/-- Signed maximum observes both operands. -/
@[simp] public theorem observe_max {σ : Type} {r q : Region} (ctx : Context σ) (x : Val Int32 r) (y : Val Int32 q) :
    observe ctx (I32.max x y) = ((fun a b => Value.i32 (max a.word b.word)) <$> observe ctx x <*> observe ctx y) :=
  private_decl% observe_binary ctx .max x y

/-- Object less-than uses the signed order. -/
@[simp] public theorem observe_lt {σ : Type} {r q : Region} (ctx : Context σ) (x : Val Int32 r) (y : Val Int32 q) :
    observe ctx (I32.lt x y) =
      ((fun a b => Value.bool (decide (a.word < b.word))) <$> observe ctx x <*> observe ctx y) :=
  private_decl% observe_binary ctx .lt x y

/-- Object less-than-or-equal uses the signed order. -/
@[simp] public theorem observe_le {σ : Type} {r q : Region} (ctx : Context σ)
    (x : Val Int32 r) (y : Val Int32 q) :
    observe ctx (I32.le x y) =
      ((fun a b => Value.bool (decide (a.word ≤ b.word))) <$> observe ctx x <*> observe ctx y) :=
  private_decl% observe_binary ctx .le x y

/-- Object I32 equality compares the two logical words. -/
@[simp] public theorem observe_eq {σ : Type} {r q : Region} (ctx : Context σ) (x : Val Int32 r) (y : Val Int32 q) :
    observe ctx (I32.eq x y) =
      ((fun a b => Value.bool (a.word == b.word)) <$> observe ctx x <*> observe ctx y) :=
  private_decl% observe_binary ctx .eq x y

/-- Object Boolean equality compares the two logical Booleans. -/
@[simp] public theorem observe_bool_eq {σ : Type} (ctx : Context σ) (x y : Val Bool) :
    observe ctx (Oria.Bool.eq x y) =
      ((fun a b => Value.bool (a.flag == b.flag)) <$> observe ctx x <*> observe ctx y) :=
  private_decl% observe_binary ctx .beq x y

/-- A false conjunction guard does not observe its right operand. -/
@[simp] public theorem observe_and {σ : Type} (ctx : Context σ) (x y : Val Bool) :
    observe ctx (Oria.Bool.and x y) =
      (observe ctx x >>= fun a => if a.flag then observe ctx y else some (.bool false)) :=
  private_decl% (by simp [observe, Oria.Bool.and, ofExpr, reveal, expression])

/-- A true disjunction guard does not observe its right operand. -/
@[simp] public theorem observe_or {σ : Type} (ctx : Context σ) (x y : Val Bool) :
    observe ctx (Oria.Bool.or x y) =
      (observe ctx x >>= fun a => if a.flag then some (.bool true) else observe ctx y) :=
  private_decl% (by simp [observe, Oria.Bool.or, ofExpr, reveal, expression])

/-- Forgetting a region annotation does not change the value. -/
@[simp] public theorem observe_forget {σ A : Type} {a : ObjTy} [Object A a] {r : Region}
    (ctx : Context σ) (v : Val A r) : observe ctx (v : Val A .any) = observe ctx v :=
  private_decl% (by
    change expression ctx.locals (@makeVal A .any a _ v.expr).expr = expression ctx.locals v.expr
    rw [Val.expr_make])

/-- Pure return leaves the state untouched and produces the observed value. -/
@[simp] public theorem denote_pure {σ A : Type} {a : ObjTy} {r : Region} [Object A a]
    (m : Model σ) (ctx : Context σ) (v : Val A r) :
    denote m ctx (Prog.pure v) = valueAction (observe ctx v) :=
  private_decl% (by
    simp [denote, atSupply, Prog.pure, Tree.ret, interpret, valueAction, observe, reveal, allSupplies_const])

/-- A declared constant score denotes its initial word independently of the world model. -/
public theorem denote_constantScore {σ : Type} (m : Model σ) (ctx : Context σ)
    {n : Nat} (t : Score.Table .constant n) (i : Fin n) :
    denote m ctx (t.read i) = valueAction (some (.i32 (t.initial.get i))) := private_decl% (by
  rw [score_read_eq]
  simp [denote, atSupply, perform, Tree.perform, interpret, primitive,
    arguments, Args.traverseK, memoryAction, valueAction, supply, allSupplies_const]
  rfl)

/-- Reading a mutable score uses the model's scalar memory operation at the exact source address. -/
public theorem denote_mutableScore {σ : Type} (m : Model σ) (ctx : Context σ)
    {n : Nat} (t : Score.Table .mutable n) (i : Fin n) :
    denote m ctx (t.read i) = m.memory (.scoreRead (t.slot i)) .nil := private_decl% (by
  rw [score_read_eq]
  simp [denote, atSupply, perform, Tree.perform, interpret, primitive,
    arguments, Args.traverseK, memoryAction, allSupplies_const])

/-- Writing an observed word invokes the model's total scalar assignment at its source address. -/
public theorem denote_writeScore {σ : Type} {m : Model σ} {ctx : Context σ}
    {n : Nat} {t : Score.Table .mutable n} {i : Fin n} {x : Val Int32 r} {v : Int32}
    (seen : observe ctx x = some (.i32 v)) :
    denote m ctx (t.write i x) = m.memory (.scoreWrite (t.slot i)) (.cons (.i32 v) .nil) := private_decl% (by
  change expression ctx.locals (reveal x) = some (.i32 v) at seen
  rw [score_write_eq]
  simp [denote, atSupply, perform, Tree.perform, interpret, primitive, memoryAction,
    arguments, Args.traverseK, supply, seen, allSupplies_const])

/-- Exact normal-return rule for a known staged value. -/
public theorem spec_pure {σ A : Type} {a : ObjTy} {r : Region} [Object A a]
    (m : Model σ) (ctx : Context σ) (v : Val A r) (x : Value a) (h : observe ctx v = some x) :
    Triple (denote m ctx (Prog.pure v)) (assertion fun _ => True) (returning fun y _ => y = x) :=
  private_decl% (by simp [denote_pure, h, valueAction, supply, Triple, wp, returning, assertion])

/-- A literal word supplies the most precise normal postcondition to {lit}`mvcgen`. -/
@[spec] public theorem spec_i32 {σ : Type} (m : Model σ) (ctx : Context σ) (x : Int32) :
    Triple (denote m ctx (Prog.pure (I32.lit x))) (assertion fun _ => True) (returning fun v _ => v = .i32 x) :=
  spec_pure m ctx _ _ (observe_i32 ctx x)

/-- Grade subsumption changes the static bound, not the computation. -/
@[simp] public theorem denote_weaken {σ A : Type} {g h : Grade} {a : ObjTy} {r : Region} [Object A a]
    (m : Model σ) (ctx : Context σ) (p : Prog g A r) (ok : g.Below h) :
    denote m ctx (p.weaken ok) = denote m ctx p :=
  private_decl% (by
    simp [denote, atSupply, Prog.weaken, Tree.weaken, interpret])

/-- Failure selects the failure postcondition without changing state. -/
@[simp] public theorem denote_fail {σ A : Type} {a : ObjTy} {r : Region} [Object A a]
    (m : Model σ) (ctx : Context σ) : denote m ctx (Prog.fail : Prog .failure A r) = failure :=
  private_decl% (by simp [denote, atSupply, Prog.fail, Tree.fail, interpret, allSupplies_const])

/-- Only the observed branch needs to establish the postcondition. -/
public theorem branch_wp {σ A : Type} {g h : Grade} {a : ObjTy} {r : Region} [Object A a]
    {m : Model σ} {ctx : Context σ} {c : Val Bool} {yes : Prog g A r} {no : Prog h A r}
    {b : Bool} {Q : PostCond (Value a) (Shape σ)} {s : σ} (known : observe ctx c = some (.bool b))
    (step : Satisfies (if b then denote m ctx yes else denote m ctx no) Q s) :
    Satisfies (denote m ctx (Prog.branch c yes no)) Q s :=
  private_decl% (by
    change expression ctx.locals (reveal c) = some (.bool b) at known
    intro n hn
    simp only [atSupply, Prog.branch, Prog.quote_make, Build.runFrom_bind,
      Build.runFrom_pure, Tree.branch, interpret, known, supply]
    cases b
    · exact step _ (Nat.le_trans hn (Build.runFrom_advances n yes.quote))
    · exact step n hn)

private theorem expression_extends {e : Expr a} {l m : Locals}
    (h : ∀ a n v, l a n = some v → m a n = some v) {v : Value a} (hv : expression l e = some v) :
    expression m e = some v := by
  induction e with
  | «local» x => exact h _ _ _ hv
  | unit | bool | i32 => exact hv
  | unary op x ih =>
    cases hx : expression l x with
    | none => simp [expression, hx] at hv
    | some y => simpa [expression, hx, ih hx] using hv
  | binary op x y ihx ihy =>
    cases hx : expression l x <;> cases hy : expression l y <;>
      simp [expression, hx, hy, seq_eq_bind_map] at hv
    simpa [expression, ihx hx, ihy hy, seq_eq_bind_map] using hv
  | ite c x y ihc ihx ihy =>
    cases hc : expression l c with
    | none => simp [expression, hc] at hv
    | some b => cases b with | bool b =>
      cases b
      · simp [expression, hc] at hv
        simpa [expression, ihc hc, Value.flag] using ihy hv
      · simp [expression, hc] at hv
        simpa [expression, ihc hc, Value.flag] using ihx hv
  | project c x obj ih =>
    cases ho : expression l obj with
    | none => simp [expression, ho] at hv
    | some v => simpa [expression, ih ho] using (by simpa [expression, ho] using hv :
        (getFields (.data c) v >>= fun fields => pure (x.lookup fields)) = some _)

/-- Bindings preserve all previously known staged expressions. -/
public theorem observe_extends {σ A : Type} {a : ObjTy} {r : Region} [Object A a]
    {ctx next : Context σ} (extension : next.Extends ctx) {x : Val A r} {v : Value a}
    (known : observe ctx x = some v) : observe next x = some v :=
  private_decl% expression_extends extension.2.1 known

/-- Sequence two source computations. The continuation receives a new lexical scope, a
value in that scope, and its logical meaning. Failure and lexical exits bypass it. -/
public theorem bind_wp {σ A B : Type} {a b : ObjTy} {g h : Grade} {r q : Region}
    [Object A a] [Object B b] {m : Model σ} {ctx : Context σ} {p : Prog g A r}
    {k : Val A r → Prog h B q} {Q : PostCond (Value b) (Shape σ)} {s : σ}
    (step : Satisfies (denote m ctx p)
      (fun v t => ⟨∀ (next : Context σ) (x : Val A r), next.Extends ctx → observe next x = some v →
        Satisfies (denote m next (k x)) Q t⟩, Q.2) s) :
    Satisfies (denote m ctx (Prog.bind p k)) Q s :=
  private_decl% (by
    intro n hn
    let first := Build.runFrom n p.quote
    have h := Nat.le_trans hn (Build.runFrom_advances n p.quote)
    have hp := step n hn
    change ((interpret m ctx.depth ctx.recursion ctx.locals first.1.rep).apply _ s).down at hp
    change ((atSupply m ctx n (Prog.bind p k)).apply Q s).down
    simp only [atSupply, Prog.bind, Prog.quote_make, Build.runFrom_bind, Build.bind,
      Build.runFrom_fresh, Build.runFrom_pure, Tree.bindLocal, interpret, PredTrans.apply_Bind_bind]
    apply (interpret m ctx.depth ctx.recursion ctx.locals first.1.rep).mono _ _ _ s hp
    refine ⟨?_, ExceptConds.entails.refl _⟩
    intro v t ih
    let next := extend ctx first.2 h v
    let x : Val A r := ofExpr (.local (Local.fresh first.2))
    have known : observe next x = some v := by
      simp [observe, next, x, ofExpr, extend, Context.locals, bindLocal]
    have finished := (ih next x (extend_extends ctx first.2 h v) known) (first.2 + 1) (by simp [next])
    simpa only [atSupply, next, extend, Context.depth, Context.recursion, Context.locals, Context.contents_wrap] using finished)

/-- Sequence a verified normal-return subprogram with its caller. An explicit
intermediate assertion lets recursive proofs use a fixed postcondition. -/
public theorem bind_normal_wp {σ A B : Type} {a b : ObjTy} {g h : Grade} {r q : Region}
    [Object A a] [Object B b] {m : Model σ} {ctx : Context σ} {p : Prog g A r}
    {k : Val A r → Prog h B q} {Q : PostCond (Value b) (Shape σ)} {s : σ} (P : Value a → σ → Prop)
    (first : Satisfies (denote m ctx p) (returning P) s)
    (next : ∀ v t, P v t → ∀ (c : Context σ) (x : Val A r), c.Extends ctx → observe c x = some v →
      Satisfies (denote m c (k x)) Q t) : Satisfies (denote m ctx (Prog.bind p k)) Q s := by
  apply bind_wp
  apply (denote m ctx p).mono _ _ _ s first
  exact ⟨fun v t h => next v t h, fun _ _ h => h.elim, fun _ _ h => h.elim, trivial⟩

/-- Apply a successful value action to an arbitrary postcondition. -/
@[simp] public theorem satisfies_value {σ α : Type} (v : α) (q : PostCond α (Shape σ)) (s : σ) :
    Satisfies (valueAction (some v)) q s ↔ (q.1 v s).down := Iff.rfl

/-- Apply Failure to an arbitrary postcondition. -/
@[simp] public theorem satisfies_failure {σ α : Type} (q : PostCond α (Shape σ)) (s : σ) :
    Satisfies failure q s ↔ (q.2.2.1 () s).down := Iff.rfl

/-- Make the failure continuation explicit while keeping normal and lexical returns. -/
@[expose] public def onFailure {σ α : Type} (q : PostCond α (Shape σ)) (p : σ → Prop) :
    PostCond α (Shape σ) := (q.1, q.2.1, fun _ s => ⟨p s⟩, q.2.2.2)

/-- A handler starts in the state left by the failing body. A lexical return is not Failure. -/
public theorem catch_wp {σ A : Type} {g h : Grade} {a : ObjTy} {r : Region} [Object A a]
    {m : Model σ} {ctx : Context σ} {p : Prog g A r} {handler : Prog h A r}
    {Q : PostCond (Value a) (Shape σ)} {s : σ}
    (body : Satisfies (denote m ctx p) (onFailure Q (Satisfies (denote m ctx handler) Q)) s) :
    Satisfies (denote m ctx (Prog.catchFailure p handler)) Q s :=
  private_decl% (by
    intro n hn
    have hp := body n hn
    let first := Build.runFrom n p.quote
    change ((interpret m ctx.depth ctx.recursion ctx.locals first.1.rep).apply _ s).down at hp
    change ((atSupply m ctx n (Prog.catchFailure p handler)).apply Q s).down
    simp only [atSupply, Prog.catchFailure, Prog.quote_make, Build.runFrom_bind, Build.runFrom_pure,
      Tree.catching, interpret, recover, PredTrans.apply, recoveryPost]
    apply (interpret m ctx.depth ctx.recursion ctx.locals first.1.rep).mono _ _ _ s hp
    refine ⟨fun _ _ hv => hv, ?_⟩
    exact ⟨fun _ _ hv => hv, ⟨fun _ t hv => hv _ (Nat.le_trans hn (Build.runFrom_advances n p.quote)), trivial⟩⟩)

/-- Transport along equality of two grade indices does not affect denotation. -/
@[simp] public theorem denote_cast {σ A : Type} {a : ObjTy} {g h : Grade} {r : Region}
    [Object A a] (m : Model σ) (ctx : Context σ) (eq : g = h) (p : Prog g A r) :
    denote m ctx (eq ▸ p : Prog h A r) = denote m ctx p := by cases eq; rfl

/-- The do elaborator's grade normalization is unobservable. -/
@[simp] public theorem denote_castGrade {σ A : Type} {a : ObjTy} {g h : Grade} {r : Region}
    [Object A a] (m : Model σ) (ctx : Context σ) (eq : g = h) (p : Prog g A r) :
    denote m ctx (Prog.castGrade eq p) = denote m ctx p := by cases eq; rfl

/-- Use a Unit postcondition after discarding the normal result. -/
public theorem discard_wp {σ A : Type} {g : Grade} {a : ObjTy} {r : Region} [Object A a]
    {m : Model σ} {ctx : Context σ} {p : Prog g A r} {Q : PostCond (Value .unit) (Shape σ)} {s : σ}
    (h : Satisfies (denote m ctx p) (fun _ => Q.1 .unit, Q.2) s) :
    Satisfies (denote m ctx p.discard) Q s :=
  private_decl% (by
    have val : (ofExpr .unit : Val Unit) = Val.unit := rfl
    simp only [Prog.discard, denote_cast, val]
    exact bind_wp (by
      intro n hn
      have hp := h n hn
      apply (atSupply m ctx n p).mono (fun _ => Q.1 .unit, Q.2) _ _ s hp
      refine ⟨?_, ExceptConds.entails.refl _⟩
      intro v t hv _ _ _ _
      simpa only [denote_pure, observe_unit, satisfies_value] using hv))

/-- Ignoring a computation accepts either of its normal and Failure exits with the state
left by that exit. Missing semantics or exhaustion is not recoverable Failure. -/
public theorem ignore_wp {σ A : Type} {g : Grade} {a : ObjTy} {r : Region} [Object A a]
    {m : Model σ} {ctx : Context σ} {p : Prog g A r} {Q : PostCond (Value .unit) (Shape σ)} {s : σ}
    (h : Satisfies (denote m ctx p) (onFailure (fun _ => Q.1 .unit, Q.2) (fun t => (Q.1 .unit t).down)) s) :
    Satisfies (denote m ctx p.ignore) Q s :=
  private_decl% (by
    simp only [Prog.ignore, denote_cast]
    apply catch_wp; apply discard_wp
    have unit : Satisfies (denote m ctx (Prog.pure Val.unit)) Q = fun t => (Q.1 .unit t).down := by
      funext t; apply propext; simp only [denote_pure, observe_unit, satisfies_value]
    rw [unit]
    exact h)

/-- Native signed floor division on two resolved words. -/
public def division {σ : Type} (x y : Int32) : Action σ (Value .i32) :=
  (I32.divide x y).elim failure (pure ∘ Value.i32)

/-- The builder's division shares the {name}`Oria.I32.divide` model with Cont. -/
public theorem denote_div {σ : Type} {r q : Region} {m : Model σ} {ctx : Context σ}
    {x : Val Int32 r} {y : Val Int32 q} {a b : Int32}
    (hx : observe ctx x = some (.i32 a)) (hy : observe ctx y = some (.i32 b)) :
    denote m ctx (I32.div x y) = division a b :=
  private_decl% (by
    change expression ctx.locals (reveal x) = some (.i32 a) at hx
    change expression ctx.locals (reveal y) = some (.i32 b) at hy
    simp [denote, atSupply, I32.div, perform, Tree.perform, interpret, primitive, hx, hy, supply,
      division, DivOp.eval, allSupplies_const])

/-- Division of a known word takes the precise result or Failure branch. -/
@[simp] public theorem satisfies_division {σ : Type} (x y : Int32) (Q : PostCond (Value .i32) (Shape σ)) (s : σ) :
    Satisfies (division x y) Q s ↔
      match I32.divide x y with
      | some r => (Q.1 (.i32 r) s).down
      | none => (Q.2.2.1 () s).down := by
  cases h : I32.divide x y <;> simp [division, h, Satisfies] <;> rfl

/-- Native signed floor remainder on two observed words. -/
public def modulo {σ : Type} (x y : Int32) : Action σ (Value .i32) :=
  (I32.modulo x y).elim failure (pure ∘ Value.i32)

/-- Source remainder uses the same success and payload as the target scoreboard. -/
public theorem denote_mod {σ : Type} {r q : Region} {m : Model σ} {ctx : Context σ}
    {x : Val Int32 r} {y : Val Int32 q} {a b : Int32}
    (hx : observe ctx x = some (.i32 a)) (hy : observe ctx y = some (.i32 b)) :
    denote m ctx (I32.mod x y) = modulo a b :=
  private_decl% (by
    change expression ctx.locals (reveal x) = some (.i32 a) at hx
    change expression ctx.locals (reveal y) = some (.i32 b) at hy
    simp [denote, atSupply, I32.mod, perform, Tree.perform, interpret, primitive, hx, hy, supply,
      modulo, DivOp.eval, allSupplies_const])

/-- Run the normal continuation on a remainder and the Failure continuation on zero division. -/
@[simp] public theorem satisfies_modulo {σ : Type} (x y : Int32) (Q : PostCond (Value .i32) (Shape σ)) (s : σ) :
    Satisfies (modulo x y) Q s ↔
      match I32.modulo x y with
      | some r => (Q.1 (.i32 r) s).down
      | none => (Q.2.2.1 () s).down := by
  cases h : I32.modulo x y <;> simp [modulo, h, Satisfies] <;> rfl

/-- Exact source rule for a suspension point. A model must allow at least one
resumption and every such state must satisfy the continuation. -/
public theorem suspension_iff {σ : Type} (forced : Bool) {m : Model σ} {ctx : Context σ}
    {Q : PostCond (Value .unit) (Shape σ)} {s : σ} :
    Satisfies (denote m ctx (if forced then Task.yield else Task.checkpoint)) Q s ↔
      (∃ t, m.resume forced s t) ∧ ∀ t, m.resume forced s t → (Q.1 .unit t).down :=
  private_decl% (by
    constructor
    · intro checked
      have atPoint := checked ctx.next (Nat.le_refl _)
      cases forced <;>
        simp only [Bool.false_eq_true, ↓reduceIte, atSupply, Task.checkpoint, Task.yield,
          perform, Prog.quote_make, Build.runFrom_pure, Tree.perform, interpret, primitive] at atPoint <;>
        obtain ⟨⟨_, t, _, moved⟩, after⟩ := atPoint <;>
        exact ⟨⟨t, moved⟩, fun u hu => after (.ok .unit) u ⟨rfl, hu⟩⟩
    · rintro ⟨⟨t, moved⟩, after⟩ n _
      cases forced <;>
        simp only [Bool.false_eq_true, ↓reduceIte, atSupply, Task.checkpoint, Task.yield,
          perform, Prog.quote_make, Build.runFrom_pure, Tree.perform, interpret, primitive] <;>
        refine ⟨⟨.ok .unit, t, rfl, moved⟩, ?_⟩ <;>
        rintro r u ⟨eq, hu⟩ <;> subst r <;> exact after u hu)

/-- A checkpoint permits every modeled resumption. -/
public theorem checkpoint_wp {σ : Type} {m : Model σ} {ctx : Context σ}
    {Q : PostCond (Value .unit) (Shape σ)} {s : σ}
    (existsResume : ∃ t, m.resume false s t) (stable : ∀ t, m.resume false s t → (Q.1 .unit t).down) :
    Satisfies (denote m ctx Task.checkpoint) Q s :=
  (suspension_iff false).mpr ⟨existsResume, stable⟩

/-- Forced yield uses the same theorem with the forced-resumption relation. -/
public theorem yield_wp {σ : Type} {m : Model σ} {ctx : Context σ}
    {Q : PostCond (Value .unit) (Shape σ)} {s : σ}
    (existsResume : ∃ t, m.resume true s t) (stable : ∀ t, m.resume true s t → (Q.1 .unit t).down) :
    Satisfies (denote m ctx Task.yield) Q s :=
  (suspension_iff true).mpr ⟨existsResume, stable⟩

/-- A postcondition for a block body, treating a return to this target like normal completion. -/
public def onLeave {σ A : Type} {a : ObjTy} {r : Region} [Object A a]
    (t : Control.Internal.Target A r) (Q : PostCond (Value a) (Shape σ)) : PostCond (Value a) (Shape σ) :=
  private_decl% interceptPost t.key.get Q

/-- Verify a block in an extended scope, with a postcondition for its lexical return. -/
public theorem block_wp {σ A : Type} {g : Grade} {a : ObjTy} {r : Region} [Object A a]
    {m : Model σ} {ctx : Context σ} {body : Control.Internal.Target A r → Prog g A r}
    {Q : PostCond (Value a) (Shape σ)} {s : σ}
    (h : ∀ (next : Context σ) (t : Control.Internal.Target A r), next.Extends ctx →
      Satisfies (denote m next (body t)) (onLeave t Q) s) :
    Satisfies (denote m ctx (Control.Internal.block body)) Q s :=
  private_decl% (by
    intro n hn
    let t : Control.Internal.Target A r := ⟨Sealed.mk (Local.fresh n)⟩
    have ht : t.key.get = Local.fresh n := Sealed.get_mk _
    have hp := h (reserve ctx n hn) t (reserve_extends ctx n hn) (n + 1) (by simp)
    change Satisfies (atSupply m (reserve ctx n hn) (n + 1) (body t)) (onLeave t Q) s at hp
    simpa only [atSupply, reserve, Context.depth, Context.recursion, Context.locals, Context.contents_wrap,
      onLeave, ht, Satisfies, Control.Internal.block, Prog.quote_make,
      Build.block, Build.runFrom_bind, Build.runFrom_pure, Build.runFrom_fresh, interpret, intercept, PredTrans.apply]
      using hp)

/-- An early return skips the ordinary continuation of the block body. -/
public theorem leave_wp {σ A B : Type} {a b : ObjTy} {r q : Region} [Object A a] [Object B b]
    {m : Model σ} {ctx : Context σ} {t : Control.Internal.Target A r} {x : Val A r} {v : Value a}
    {Q : PostCond (Value a) (Shape σ)} {R : Value b → Assertion (Shape σ)} {s : σ}
    (known : observe ctx x = some v) (h : (Q.1 v s).down) :
    Satisfies (denote m ctx (Control.Internal.leave t x : Prog .pure B q)) (R, (onLeave t Q).2) s :=
  private_decl% (by
    intro n _
    change expression ctx.locals (reveal x) = some v at known
    simp only [atSupply, Control.Internal.leave, Prog.quote_make, Build.runFrom_pure, Tree.leave,
      interpret, known, supply]
    change ((interceptPost t.key.get Q).2.1 (newEscape t.key.get v) s).down
    simpa [interceptPost] using h)

/-- Assemble a logical constructor result from observed fields. An out-of-scope operand
prevents a proof of normal execution. -/
public def constructorAction {σ : Type} {a : ObjTy} {as : List ObjTy}
    (c : Constructor a as) (xs : Args (fun a => Option (Value a)) as) : Action σ (Value a) :=
  private_decl% (xs.traverseK supply (pure ∘ construct c))

private theorem arguments_map {σ β : Type} {as : List ObjTy} (env : Locals) (xs : Args Expr as)
    (k : Args Value as → Action σ β) : arguments env xs k = (xs.map (expression env)).traverseK supply k := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change supply (expression env x) (fun v => arguments env xs (fun vs => k (.cons v vs))) = _
    simp only [Args.map, Args.traverseK, ih]

/-- Apply a named callee's model contract to the observed object arguments. -/
public def Model.callAction {σ : Type} {sig : Signature} (m : Model σ)
    (f : DeclRef sig) (xs : Args (fun a => Option (Value a)) sig.args) : Action σ (Value sig.result) :=
  private_decl% (xs.traverseK supply (m.call f))

private theorem traverse_observed {σ α : Type} {as : List ObjTy} (xs : Args Value as)
    (k : Args Value as → Action σ α) : (xs.map (fun x => some x)).traverseK supply k = k xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ih _

/-- Known call operands are passed unchanged to the callee's contract. -/
@[simp] public theorem Model.callAction_known {σ : Type} {sig : Signature} (m : Model σ)
    (f : DeclRef sig) (xs : Args Value sig.args) :
    m.callAction f (xs.map (fun x => some x)) = m.call f xs :=
  private_decl% traverse_observed xs (m.call f)

set_option backward.privateInPublic true in
private theorem denote_named_call {σ A : Type} {sig : Signature} {r : Region} [Object A sig.result]
    (m : Model σ) (ctx : Context σ) (f : DeclRef sig) (xs : Args Expr sig.args) :
    denote m ctx (makeProg (pure (Tree.perform (.call f xs))) : Prog sig.grade A r) =
      m.callAction f (xs.map (observeExpr ctx)) := by
  simp [denote, atSupply, Tree.perform, interpret, primitive, allSupplies_const,
    Model.callAction, arguments_map]
  rfl

private def functionBody {σ : Type} (m : Model σ) (depth : Nat) {sig : Signature}
    (d : Tree.Def sig) (vs : Args Value sig.args) : Action σ (Value sig.result) :=
  interpret m depth (fun _ _ _ => unavailable) (bindArgs (fun _ _ => none) d.params vs) d.body.rep

private def installedCall {σ : Type} (m : Model σ) (depth : Nat) (d : ElaboratedDef)
    {sig : Signature} (ref : DeclRef sig) (vs : Args Value sig.args) : Action σ (Value sig.result) :=
  if h : sig = d.signature then
    if ref.key = .named d.source then h.symm ▸ functionBody m depth d.definition (h ▸ vs)
    else m.call ref vs
  else m.call ref vs

/-- Interpret a closed compiler recipe under the existing model. This binds the name to
the exact source definition, whose parameters receive the actual logical arguments.
Install dependencies before callers. Unresolved and signature-mismatched calls use the
prior model. Joint installations use the shared depth bound of a definition group. -/
public def Model.withDefinition {σ : Type} (m : Model σ) (recipe : McFunction.Internal.Recipe)
    (recursionDepth : Nat := 1024) : Model σ :=
  private_decl% { m with call := fun ref vs => installedCall m recursionDepth recipe.compile ref vs }

private def paramNames {α : Type} (n : Nat) : (as : List α) → Args Local as
  | [] => .nil
  | _ :: as => .cons (Local.fresh n) (paramNames (n+1) as)

private theorem fresh_params {α : Type} (n : Nat) (as : List α) :
    Build.runFrom n (Build.freshArgs as) = (paramNames n as, n + as.length) := by
  induction as generalizing n with
  | nil => rfl
  | cons a as ih =>
    simp [Build.freshArgs, paramNames, ih, Nat.add_comm, Nat.add_left_comm]

private def paramScope {σ : Type} {as : List ObjTy} (ctx : Context σ) : Args Value as → Context σ
  | .nil => ctx
  | .cons v vs => paramScope (extend ctx ctx.next (Nat.le_refl _) v) vs

private theorem param_extends {σ : Type} {as : List ObjTy} (ctx : Context σ) (vs : Args Value as) :
    (paramScope ctx vs).Extends ctx := by
  induction vs generalizing ctx with
  | nil => exact .refl _
  | cons v vs ih => exact (ih _).trans (extend_extends ctx _ _ v)

private theorem param_next {σ : Type} {as : List ObjTy} (ctx : Context σ) (vs : Args Value as) :
    (paramScope ctx vs).next = ctx.next + as.length := by
  induction vs generalizing ctx with
  | nil => rfl
  | cons v vs ih => simp only [paramScope, ih, extend_next, List.length_cons]; omega

private theorem param_locals {σ : Type} {as : List ObjTy} (ctx : Context σ) (vs : Args Value as) :
    (paramScope ctx vs).locals = bindArgs ctx.locals (paramNames ctx.next as) vs := by
  induction vs generalizing ctx with
  | nil => rfl
  | cons v vs ih =>
    simp only [paramScope, ih, paramNames, bindArgs, extend, Context.next, Context.locals, Context.contents_wrap]

private theorem param_recursion {σ : Type} {as : List ObjTy} (ctx : Context σ) (vs : Args Value as) :
    (paramScope ctx vs).recursion = ctx.recursion := by
  induction vs generalizing ctx with
  | nil => rfl
  | cons v vs ih => simp only [paramScope, ih, extend, Context.recursion, Context.contents_wrap]

private def observes {as : List ObjTy} (env : Locals) : Args Expr as → Args Value as → Prop
  | .nil, .nil => True
  | .cons x xs, .cons v vs => expression env x = some v ∧ observes env xs vs

private theorem param_seen {σ : Type} {as : List ObjTy} (ctx : Context σ) (vs : Args Value as) :
    observes (paramScope ctx vs).locals ((paramNames ctx.next as).map Expr.local) vs := by
  induction vs generalizing ctx with
  | nil => trivial
  | cons v vs ih =>
    let c := extend ctx ctx.next (Nat.le_refl _) v
    constructor
    · apply expression_extends (param_extends c vs).2.1
      simp [c, expression, extend, Context.locals, bindLocal, Local.fresh]
    · simpa only [paramScope, c, extend_next] using ih c

/-- Source WP for a curried builder on a telescope of logical arguments. Object parameters
are introduced with {lit}`bodyWP_param`; the final program uses the ordinary source WP. -/
public def BodyWP {σ : Type} {F : Type u} {sig : Signature} [fn : BuildFn F sig] (m : Model σ)
    (ctx : Context σ) (f : F) (vs : Args Value sig.args) (Q : PostCond (Value sig.result) (Shape σ)) (s : σ) : Prop :=
  private_decl% (∀ xs, observes ctx.locals xs vs → ∀ n, ctx.next ≤ n →
    Satisfies (interpret m ctx.depth ctx.recursion ctx.locals (Build.runFrom n (fn.lower f xs)).1.rep) Q s)

/-- A region telescope quotes its body at the common object region. Its arguments,
lexical context, postcondition, and state are preserved. -/
public theorem bodyWP_region {σ : Type} {F : Region → Type u} {sig : Signature}
    [∀ r, BuildFn (F r) sig] (m : Model σ) (ctx : Context σ) (f : {r : Region} → F r)
    (vs : Args Value sig.args) (Q : PostCond (Value sig.result) (Shape σ)) (s : σ) :
    BodyWP (F := {r : Region} → F r) m ctx (@f) vs Q s ↔ BodyWP m ctx (@f .any) vs Q s :=
  private_decl% (by simp only [BodyWP, BuildFn.lower_region])

/-- After binding all parameters, verify the actual source computation. -/
@[simp] public theorem bodyWP_result {σ A : Type} {a : ObjTy} {g : Grade} {r : Region} [Object A a]
    (m : Model σ) (ctx : Context σ) (p : Prog g A r) (Q : PostCond (Value a) (Shape σ)) (s : σ) :
    BodyWP m ctx p .nil Q s ↔ Satisfies (denote m ctx p) Q s := private_decl% (by
  constructor
  · intro h n hn
    simpa only [atSupply, BuildFn.lower_program, Satisfies] using h .nil trivial n hn
  · intro h xs _ n hn
    cases xs
    simpa only [atSupply, BuildFn.lower_program, Satisfies] using h n hn)

/-- Introduce one staged parameter with its logical observation in the callee scope. -/
public theorem bodyWP_param {σ A : Type} {F : Type u} {a : ObjTy} {r : Region} {sig : Signature}
    [Object A a] [BuildFn F sig] (m : Model σ) (ctx : Context σ) (f : Val A r → F)
    (v : Value a) (vs : Args Value sig.args) (Q : PostCond (Value sig.result) (Shape σ)) (s : σ) :
    BodyWP (sig := {sig with args := a :: sig.args}) m ctx f (.cons v vs) Q s ↔ ∀ x, observe ctx x = some v → BodyWP m ctx (f x) vs Q s :=
  private_decl% (by
    constructor
    · intro checked x hx xs hs n hn
      have h := checked (.cons (reveal x) xs) ⟨hx, hs⟩ n hn
      simpa only [BuildFn.lower_argument, ofExpr_reveal] using h
    · intro checked xs hs n hn
      cases xs with
      | cons e es =>
        have hx : observe ctx (ofExpr e : Val A r) = some v := by
          simpa only [observe, observeExpr_eq, ofExpr, Val.expr_make] using hs.1
        simpa only [BuildFn.lower_argument] using checked (ofExpr e) hx es hs.2 n hn)

/-- The attribute's checked association between a recipe, its typed name, and the
actual source builder. Each attributed function exports this fact as {lit}`f.defined`. -/
public def Defines {F : Type u} {sig : Signature} [BuildFn F sig] (recipe : McFunction.Internal.Recipe)
    (ref : DeclRef sig) (f : F) : Prop := private_decl% (∃ name, ref.key = .named name ∧
      recipe.compile = Builder.quoteDefinition name f)

/-- The builder captured by the compiler supplies its own definition witness. Attribute-generated declarations use this lemma. -/
public theorem Defines.capture {F : Type u} {sig : Signature} [BuildFn F sig] (name : Lean.Name) (f : F) :
    Defines (McFunction.Internal.capture name f) (⟨.named name⟩ : DeclRef sig) f :=
  private_decl% ⟨name, rfl, Sealed.get_mk _⟩

private theorem quoted_body_wp {σ : Type} {F : Type u} {sig : Signature} [fn : BuildFn F sig]
    (m : Model σ) (depth : Nat) (name : Lean.Name) (f : F) (vs : Args Value sig.args)
    {Q : PostCond (Value sig.result) (Shape σ)} {s : σ}
    (spec : ∀ ctx : Context σ, ctx.Extends (Context.empty σ depth) → BodyWP m ctx f vs Q s) :
    Satisfies (functionBody m depth (Builder.quoteDefinition name f).definition vs) Q s := by
  let c := Context.empty σ depth
  have atScope := spec (paramScope c vs) (param_extends c vs)
    ((paramNames c.next sig.args).map Expr.local) (param_seen c vs) _ (Nat.le_of_eq (param_next c vs))
  have depthEq := (param_extends c vs).2.2.2
  change (paramScope c vs).depth = c.depth at depthEq
  rw [depthEq] at atScope
  simpa only [c, param_locals, param_recursion, Context.empty, Context.depth, Context.next,
    Context.recursion, Context.locals, Context.contents_wrap, Nat.zero_add, Builder.quoteDefinition,
    functionBody, Tree.Def.build, Build.parameters, Build.runFrom_bind, Build.runFrom_pure, fresh_params] using atScope

/-- Unfold an installed named definition at its actual logical arguments. The callee starts
in its own lexical scope at the specified local recursion depth. -/
public theorem Model.withDefinition_wp {σ : Type} {F : Type u} {sig : Signature} [BuildFn F sig]
    (m : Model σ) (fuel : Nat) {recipe : McFunction.Internal.Recipe} {ref : DeclRef sig} {f : F}
    (defined : Defines recipe ref f) (vs : Args Value sig.args) {Q : PostCond (Value sig.result) (Shape σ)} {s : σ}
    (spec : ∀ ctx : Context σ, ctx.Extends (Context.empty σ fuel) → BodyWP m ctx f vs Q s) :
    Satisfies ((m.withDefinition recipe fuel).call ref vs) Q s := private_decl% (by
  obtain ⟨name, named, built⟩ := defined
  change Satisfies (installedCall m fuel recipe.compile ref vs) Q s
  rw [built]
  simpa only [installedCall, Builder.quoteDefinition, named, dite_true, ite_true] using quoted_body_wp m fuel name f vs spec)

private def namedKey {sig : Signature} (r : DeclRef sig) := match r.key with | .named n => n
private def locate (defs : List McFunction.Internal.Recipe) (n : Lean.Name) : Option ElaboratedDef :=
  defs.findSome? fun r => if r.compile.source = n then some r.compile else none

/-- A named lookup in a group selects the compiler recipe of this source definition. -/
public def MemberOf {F : Type u} {sig : Signature} [BuildFn F sig] (defs : List McFunction.Internal.Recipe)
    (r : DeclRef sig) (f : F) : Prop :=
  private_decl% (locate defs (namedKey r) = some (Builder.quoteDefinition (namedKey r) f))

/-- Insert the function's checked recipe at the head of the link environment. -/
public theorem Defines.head {F : Type u} {sig : Signature} [BuildFn F sig]
    {d : McFunction.Internal.Recipe} {r : DeclRef sig} {f : F} (h : Defines d r f)
    (ds : List McFunction.Internal.Recipe) : MemberOf (d :: ds) r f := private_decl% (by
  obtain ⟨name, key, eq⟩ := h
  simp [MemberOf, locate, namedKey, key, eq, Builder.quoteDefinition])

/-- A different source name does not shadow this group member. -/
public theorem MemberOf.skip {F : Type u} {G : Type v} {sig other : Signature} [BuildFn F sig] [BuildFn G other]
    {d : McFunction.Internal.Recipe} {r : DeclRef sig} {r' : DeclRef other} {f : F} {g : G}
    {ds : List McFunction.Internal.Recipe} (h : MemberOf ds r f) (first : Defines d r' g) (ne : r'.key ≠ r.key) :
    MemberOf (d :: ds) r f := private_decl% (by
  obtain ⟨n, key, eq⟩ := first
  have different : n ≠ namedKey r := by
    rcases r with ⟨⟨name⟩⟩
    intro same
    exact ne (key.trans (congrArg DefKey.named same))
  simpa [MemberOf, locate, eq, Builder.quoteDefinition, different] using h)

private def groupCall {σ : Type} (base : Model σ) (inner : Option (Model σ))
    (localDepth : Nat) (defs : List McFunction.Internal.Recipe) {sig : Signature}
    (r : DeclRef sig) (vs : Args Value sig.args) : Action σ (Value sig.result) :=
  match locate defs (namedKey r) with
  | none => base.call r vs
  | some d => match inner with
    | none => unavailable
    | some inner => if h : sig = d.signature then h.symm ▸ functionBody inner localDepth d.definition (h ▸ vs)
                    else unavailable

/-- Jointly install named bodies. Every call into the group consumes one unit of the
shared call-depth bound; foreign calls retain the base model at all depths. Lookup
uses the first declaration of a name and checks its complete signature. -/
public def Model.withDefinitions {σ : Type} (m : Model σ) (defs : List McFunction.Internal.Recipe)
    (depth : Nat) (localDepth : Nat := 1024) : Model σ :=
  private_decl% (Nat.rec (motive := fun _ => Model σ)
    {m with call := fun r vs => groupCall m none localDepth defs r vs}
    (fun _ prev => {m with call := fun r vs => groupCall m (some prev) localDepth defs r vs}) depth)

/-- Unfold a member under the preceding joint approximation. -/
public theorem Model.withDefinitions_succ_wp {σ : Type} {F : Type u} {sig : Signature} [BuildFn F sig]
    (m : Model σ) {defs : List McFunction.Internal.Recipe} (depth localDepth : Nat) {r : DeclRef sig} {f : F}
    (member : MemberOf defs r f) (vs : Args Value sig.args) {Q : PostCond (Value sig.result) (Shape σ)} {s : σ}
    (spec : ∀ c : Context σ, c.Extends (Context.empty σ localDepth) →
      BodyWP (m.withDefinitions defs depth localDepth) c f vs Q s) :
    Satisfies ((m.withDefinitions defs (depth+1) localDepth).call r vs) Q s := private_decl% (by
  change Satisfies (groupCall m (some (m.withDefinitions defs depth localDepth)) localDepth defs r vs) Q s
  unfold groupCall
  change locate defs (namedKey r) = some _ at member
  rw [member]
  simpa [Builder.quoteDefinition] using
    quoted_body_wp (m.withDefinitions defs depth localDepth) localDepth (namedKey r) f vs spec)

/-- Prove an indexed family of named contracts simultaneously by induction on group
entries. The induction hypothesis covers every listed member, including siblings. -/
public theorem Model.withDefinitions_induction {σ ι : Type} (m : Model σ) (defs : List McFunction.Internal.Recipe)
    (localDepth : Nat) {sig : ι → Signature} {F : ι → Type u} [∀ i, BuildFn (F i) (sig i)]
    (ref : (i : ι) → DeclRef (sig i)) (body : (i : ι) → F i) (linked : ∀ i, MemberOf defs (ref i) (body i))
    (I : (i : ι) → Nat → Args Value (sig i).args → σ → Prop)
    (Q : (i : ι) → Args Value (sig i).args → PostCond (Value (sig i).result) (Shape σ))
    (zero : ∀ i vs s, ¬I i 0 vs s)
    (step : ∀ n, (∀ i vs s, I i n vs s → Satisfies ((m.withDefinitions defs n localDepth).call (ref i) vs) (Q i vs) s) →
      ∀ i vs s, I i (n+1) vs s → ∀ c : Context σ, c.Extends (Context.empty σ localDepth) →
        BodyWP (m.withDefinitions defs n localDepth) c (body i) vs (Q i vs) s) :
    ∀ n i vs s, I i n vs s → Satisfies ((m.withDefinitions defs n localDepth).call (ref i) vs) (Q i vs) s := by
  intro n
  induction n with
  | zero => exact fun i vs s h => (zero i vs s h).elim
  | succ n ih => exact fun i vs s h => m.withDefinitions_succ_wp n localDepth (linked i) vs (step n ih i vs s h)

/-- Use a closed source body's WP to unfold a call installed from its compiler recipe.
The recipe executes with its original local supply, which the source WP already covers. -/
public theorem Model.withDefinition_closed_wp {σ A : Type} {g : Grade} {a : ObjTy} {r : Region}
    [Object A a] (m : Model σ) (fuel : Nat) {body : Prog g A r}
    {recipe : McFunction.Internal.Recipe} {ref : DeclRef ⟨[], a, g⟩}
    (defined : Defines recipe ref body)
    {Q : PostCond (Value a) (Shape σ)} {s : σ}
    (spec : Satisfies (denote m (Context.empty σ fuel) body) Q s) :
    Satisfies ((m.withDefinition recipe fuel).call ref .nil) Q s := private_decl% (by
  obtain ⟨source, named, captured⟩ := defined
  have checked := spec 0 (by simp [Context.empty, Context.next])
  have built : recipe.compile =
      ⟨source, ⟨[], a, g⟩, ⟨.nil, (Build.runFrom 0 body.quote).1⟩⟩ := by
    calc
      _ = Builder.quoteDefinition source body := captured
      _ = _ := by
        simp [Builder.quoteDefinition, Tree.Def.build, Build.parameters, Build.freshArgs, Args.map]
  change Satisfies (installedCall m fuel recipe.compile ref .nil) Q s
  rw [built]
  simp only [installedCall, named, dite_true, ite_true, functionBody, bindArgs]
  simpa only [Satisfies, atSupply, Context.empty, Context.depth, Context.recursion, Context.locals,
    Context.contents_wrap] using checked)

-- The deriving elaborator imports these proof adapters explicitly. Their private names
-- are available to generated kernel terms, never to the ordinary source namespace.
set_option backward.privateInPublic true in
private theorem denote_constructor {σ A : Type} {a : ObjTy} {as : List ObjTy} [Object A a]
    (m : Model σ) (ctx : Context σ) (c : Constructor a as) (xs : Args Expr as) :
    denote m ctx (makeProg (pure (Tree.perform (.construct c xs))) : Prog .pure A) =
      constructorAction c (xs.map (observeExpr ctx)) := by
  simp [denote, atSupply, Tree.perform, interpret, primitive, allSupplies_const,
    constructorAction, arguments_map]
  rfl

/-- One typed field of a logical record or variant. -/
public def Value.field {a : ObjTy} {as : List ObjTy} (v : Value a)
    (c : Constructor a as) (i : Fin as.length) : Option (Value (as.get i)) :=
  private_decl% ((getFields c v).map (fun xs => xs.get i))

/-- Projecting the matching constructor returns precisely its selected field. -/
@[simp] public theorem Value.field_data {id : TypeId} {as : List ObjTy} (c : CtorRef id as)
    (xs : Args Value as) (i : Fin as.length) : (Value.data c xs).field (.data c) i = .some (xs.get i) :=
  private_decl% (by simp [Value.field, getFields])

set_option backward.privateInPublic true in
private theorem observe_project {σ A B : Type} {id : TypeId} {as : List ObjTy} {r : Region}
    [Object A (.data id)] (i : Fin as.length) [Object B (as.get i)]
    (ctx : Context σ) (c : CtorRef id as) (x : Val A r) :
    observe ctx (makeVal (.project c (Scope.Var.ofIndex Unit i) x.expr) : Val B r) =
      (observe ctx x >>= fun v => v.field (.data c) i) := by
  simp only [observe, observeExpr_eq, expression, Val.expr_make, Scope.Var.lookup_ofIndex]
  congr 1
  funext value
  change ((getFields (.data c) value).bind (fun xs => some (xs.get i))) = (getFields (.data c) value).map (fun xs => xs.get i)
  cases getFields (.data c) value <;> rfl

/-- Constructing the empty option is a pure logical return. -/
@[simp] public theorem denote_none {σ A : Type} {a : ObjTy} [Object A a] (m : Model σ) (ctx : Context σ) :
    denote m ctx (Oria.Option.none (A := A)) = valueAction (some (Value.none (a := a))) :=
  private_decl% (denote_constructor (A := Option A) m ctx .none .nil)

/-- Constructing a present option preserves its observed payload. -/
@[simp] public theorem denote_some {σ A : Type} {a : ObjTy} [Object A a] (m : Model σ) (ctx : Context σ)
    (x : Val A) : denote m ctx (Oria.Option.some x) = valueAction ((observe ctx x).map Value.some) :=
  private_decl% (by
    unfold Oria.Option.some
    unfold perform
    rw [denote_constructor]
    change constructorAction .some (.cons (observe ctx x) .nil) = _
    cases observe ctx x <;> simp [constructorAction, Args.traverseK, supply, construct, valueAction])

/-- Capturing Failure produces an ordinary option value without rolling back the state. -/
public theorem attempt_wp {σ A : Type} {g : Grade} {a : ObjTy} {r : Region} [Object A a]
    {m : Model σ} {ctx : Context σ} {p : Prog g A r} {Q : PostCond (Value (.option a)) (Shape σ)} {s : σ}
    (h : Satisfies (denote m ctx p)
      (fun v => Q.1 (.some v), (onFailure Q (fun t => (Q.1 .none t).down)).2) s) :
    Satisfies (denote m ctx p.attempt) Q s :=
  private_decl% (by
    simp only [Prog.attempt, denote_cast]
    apply catch_wp
    have empty : Satisfies (denote m ctx (Oria.Option.none (A := A))) Q = fun t => (Q.1 .none t).down := by
      funext t; apply propext; simp only [denote_none, satisfies_value]
    rw [empty]
    apply bind_wp
    intro n hn
    have hp := h n hn
    apply (atSupply m ctx n p).mono (fun v => Q.1 (.some v), (onFailure Q (fun t => (Q.1 .none t).down)).2) _ _ s hp
    refine ⟨?_, ExceptConds.entails.refl _⟩
    intro v t holds child x _ seen
    simp only [denote_some, observe_forget, seen, Option.map_some, satisfies_value]
    exact holds)

/-- A constructor applied to known fields returns those fields in order. -/
@[simp] public theorem constructorAction_known {σ : Type} {id : TypeId} {as : List ObjTy}
    (c : CtorRef id as) (xs : Args Value as) :
    (constructorAction (.data c) (xs.map (fun x => some x)) : Action σ _) = valueAction (some (.data c xs)) :=
  private_decl% (by
    unfold constructorAction valueAction
    rw [traverse_observed]
    rfl)

end Oria.Verification
