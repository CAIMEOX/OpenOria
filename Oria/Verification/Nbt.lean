module

public import Oria.Verification.Storage
public import Oria.Language.TypedNbt
import all Oria.Verification.Storage
import all Oria.Verification
import all Oria.Language.TypedNbt
import all Oria.Language.Builder
import all Oria.Nbt.Description
import all Oria.Nbt.Decode
import all Oria.Data.Sealed
import all Oria.IR.Tree.Build
import all Oria.IR.Tree.Syntax
import all Oria.IR.Common.Nbt.Path

set_option doc.verso true
set_option linter.missingDocs true

namespace Oria.Verification

open Oria.IR Oria.IR.Tree Std.Do

private def operands {σ : Type} {as : List ObjTy} (ctx : Context σ) : Args Expr as → Option (Args Value as)
  | .nil => some .nil
  | .cons x xs => do
    let v ← expression ctx.locals x
    pure (.cons v (← operands ctx xs))

private theorem observe_encoded {σ A : Type} {r a} [Object A a] (ctx : Context σ) (x : Val A r) :
    expression ctx.locals (revealEncoded (x : EncodedVal a)) = observe ctx x := by
  change expression ctx.locals (EncodedVal.expr (makeEncodedVal x.expr)) = _
  simp only [EncodedVal.expr, makeEncodedVal, Sealed.get_mk]
  rfl

/-- Viewing a typed snapshot at its outer tag preserves its source denotation in every scope. -/
@[simp] public theorem observe_asData {σ A : Type} [r : Nbt.Repr A] {k : Region}
    (ctx : Context σ) (snap : Val (Nbt.Snapshot A) k) :
    observe ctx (Nbt.asData snap) = (observe ctx snap).map snapshotData :=
  private_decl% (by simp [observe, Nbt.asData, ofExpr, reveal, expression, unary])

private theorem arguments_operands {σ α : Type} {as : List ObjTy} (ctx : Context σ) (xs : Args Expr as)
    (k : Args Value as → Action σ α) : arguments ctx.locals xs k = supply (operands ctx xs) k := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change supply (expression ctx.locals x) (fun v => arguments ctx.locals xs (fun vs => k (.cons v vs))) = _
    simp only [ih, operands]
    cases hx : expression ctx.locals x
    · rfl
    · cases operands ctx xs <;> rfl

private theorem operands_append {σ : Type} {as bs : List ObjTy} (ctx : Context σ)
    (xs : Args EncodedVal as) (ys : Args EncodedVal bs) :
    operands ctx ((xs.append ys).map revealEncoded) = (do
      let left ← operands ctx (xs.map revealEncoded)
      let right ← operands ctx (ys.map revealEncoded)
      pure (left.append right)) := by
  induction xs with
  | nil =>
    change operands ctx (ys.map revealEncoded) =
      (operands ctx (ys.map revealEncoded) >>= fun right => some (Args.nil.append right))
    cases operands ctx (ys.map revealEncoded) <;> rfl
  | cons x xs ih =>
    simp only [Args.append, Args.map, operands, ih]
    cases expression ctx.locals (revealEncoded x) <;>
      cases operands ctx (xs.map revealEncoded) <;>
      cases operands ctx (ys.map revealEncoded) <;> rfl

private theorem get_append_left {as bs : List ObjTy} (xs : Args Value as) (ys : Args Value bs)
    (i : Fin as.length) :
    HEq ((xs.append ys).get ⟨i, by simp [i.isLt, Nat.lt_add_right]⟩) (xs.get i) := by
  induction xs with
  | nil => exact i.elim0
  | cons x xs ih => exact Fin.cases (by rfl) (fun j => ih j) i

private theorem lookup_left {as bs : List ObjTy} {a : ObjTy} (x : Scope.Var Unit as a)
    (xs : Args Value as) (ys : Args Value bs) :
    (Scope.Renaming.appendLeft Unit as bs x).lookup (xs.append ys) = x.lookup xs := by
  let v := Scope.Renaming.appendLeft Unit as bs x
  have index : v.index = ⟨x.index, by simp [x.index.isLt, Nat.lt_add_right]⟩ :=
    Fin.ext (Scope.Renaming.appendLeft_index x)
  have atIndex : HEq ((xs.append ys).get v.index) (xs.get x.index) := by
    rw [index]
    exact get_append_left xs ys x.index
  apply eq_of_heq
  exact (eqRec_heq (φ := Value) _ _).trans <| atIndex.trans (eqRec_heq (φ := Value) _ _).symm

private theorem lookup_right {as bs : List ObjTy} {a : ObjTy} (x : Scope.Var Unit bs a)
    (xs : Args Value as) (ys : Args Value bs) :
    (Scope.Renaming.appendRight Unit as bs x).lookup (xs.append ys) = x.lookup ys := by
  induction xs with
  | nil => rfl
  | cons x' xs ih =>
    change ((x.weakenMany _).weaken _).lookup (.cons x' (xs.append ys)) = x.lookup ys
    rw [Scope.Var.lookup_weaken]
    exact ih

private theorem lookup_single {as : List ObjTy} {a : ObjTy} (xs : Args Value as) (v : Value a) :
    ((Scope.Var.head (Γ := []) (a := a) (o := Unit)).weakenMany as).lookup
      (xs.append (.cons v .nil)) = v :=
  (lookup_right Scope.Var.head xs (.cons v .nil)).trans (Scope.Var.lookup_head v .nil)

private theorem resolve_left {as bs : List ObjTy} (p : IR.Nbt.Path (Scope.Var Unit as .i32))
    (xs : Args Value as) (ys : Args Value bs) :
    resolve (p.map (fun x => Scope.Renaming.appendLeft Unit as bs x)) (xs.append ys) = resolve p xs := by
  simp [resolve, IR.Nbt.Path.map, List.map_map, Function.comp_def, Nbt.PathSegment.map_comp, lookup_left]

private theorem resolve_right {as bs : List ObjTy} (p : IR.Nbt.Path (Scope.Var Unit bs .i32))
    (xs : Args Value as) (ys : Args Value bs) :
    resolve (p.map (fun x => Scope.Renaming.appendRight Unit as bs x)) (xs.append ys) = resolve p ys := by
  simp [resolve, IR.Nbt.Path.map, List.map_map, Function.comp_def, Nbt.PathSegment.map_comp, lookup_right]

private theorem memoryAction_nbt {σ : Type} (m : Model σ) {as : List ObjTy} {a : ObjTy}
    (op : IR.Nbt.Op as a) : memoryAction m (.nbt op) = m.memory (.nbt op) := by
  funext xs; cases xs <;> rfl

private theorem denote_memory {σ A : Type} {g : Grade} {as : List ObjTy} {a : ObjTy} [Object A a]
    (m : Model σ) (ctx : Context σ) (op : MemoryOp g as a) (xs : Args EncodedVal as) :
    denote m ctx (perform (.memory op (xs.map revealEncoded)) : Prog g A) =
      supply (operands ctx (xs.map revealEncoded)) (memoryAction m op) := by
  simp [denote, atSupply, perform, Tree.perform, interpret, primitive, allSupplies_const, arguments_operands]

private def selectionAction {W A B α : Type} [Nbt.Repr A] [Nbt.Repr B]
    (ctx : Context (Store W)) (g : Nbt.Global A) (p : Nbt.Access (Val Int32) A B)
    (k : Selection → Action (Store W) α) : Action (Store W) α :=
  let ⟨_, _, path, args⟩ := Nbt.selection (.global g) p
  supply (operands ctx (args.map revealEncoded)) (k ∘ resolve path)

private def segment {i : Type} (eval : i → Option (Value .i32)) : Nbt.PathSegment i → Option (Nbt.PathSegment Int)
  | .key key => some (.key key)
  | .index x => (eval x).map (fun v => .index v.word.toInt)
  | .all => some .all
  | .matching impossible => nomatch impossible

/-- Resolve a singular source access in its lexical context, independently of the
document to which it is applied. Only the captured index expressions need to be in scope. -/
public def selectedPath {σ A B : Type} [Nbt.Repr A] [Nbt.Repr B]
    (ctx : Context σ) (p : Nbt.Access (Val Int32) A B) : Option Selection :=
  private_decl% (p.raw.mapM (segment (observe ctx)))

private theorem capture_path {σ : Type} (ctx : Context σ) (ss : List (Nbt.PathSegment (EncodedVal .i32))) :
    (let ⟨_, path, xs⟩ := IR.Nbt.abstractPath.go ss
     (operands ctx (xs.map revealEncoded)).map (fun vs => path.map (·.map (fun x => (x.lookup vs).word.toInt)))) =
      ss.mapM (segment (expression ctx.locals ∘ revealEncoded)) := by
  induction ss with
  | nil => rfl
  | cons head rest ih =>
    cases head with
    | matching impossible => nomatch impossible
    | key k | all | index x =>
      simp only [IR.Nbt.abstractPath.go]
      generalize eq : IR.Nbt.abstractPath.go rest = captured at *
      obtain ⟨as, path, args⟩ := captured
      dsimp only at ih ⊢
      rw [List.mapM_cons, ← ih]
      first
      | cases operands ctx (args.map revealEncoded) <;> rfl
      | simp only [Args.map, operands, segment, Function.comp_apply]
        cases expression ctx.locals (revealEncoded x) with
        | none => rfl
        | some v =>
          cases operands ctx (args.map revealEncoded) with
          | none => rfl
          | some vs =>
            simp [List.map_map, Function.comp_def, Scope.Var.lookup_weaken]
            simp only [Nbt.PathSegment.map, Nbt.PathSegment.bimap, Scope.Var.lookup_head]

private theorem selectedPath_selection {W A B : Type} [Nbt.Repr A] [Nbt.Repr B]
    (ctx : Context (Store W)) (g : Nbt.Global A) (p : Nbt.Access (Val Int32) A B) :
    (let ⟨_, _, path, args⟩ := Nbt.selection (.global g) p
     (operands ctx (args.map revealEncoded)).map (resolve path)) = selectedPath ctx p := by
  unfold selectedPath
  let input := p.raw.map (·.map fun (x : Val Int32) => (x : EncodedVal .i32))
  have eq := capture_path ctx input
  have mapped : input.mapM (segment (expression ctx.locals ∘ revealEncoded)) =
      p.raw.mapM (segment (observe ctx)) := by
    simp only [input, List.mapM_map, Function.comp_def]
    congr 1
    funext step
    cases step <;> simp [segment, Nbt.PathSegment.map, Nbt.PathSegment.bimap, observe_encoded]
  rw [← mapped, ← eq]
  simp only [Nbt.selection, Nbt.base, IR.Nbt.Path.ofSegments, IR.Nbt.Path.map, IR.Nbt.abstractPath,
    Scope.Var.weakenMany, Args.append, input]
  generalize same : IR.Nbt.abstractPath.go input = packed
  obtain ⟨as, steps, xs⟩ := packed
  have identity : (fun x : Nbt.PathSegment (Scope.Var Unit as .i32) => x.map id) = id := by
    funext x
    exact Nbt.PathSegment.map_id x
  change Option.map (resolve ⟨steps.map (·.map id), Nbt.Repr.schema (a := B), .required⟩) _ = _
  rw [identity, List.map_id]
  rfl

private theorem global_base {A B : Type} [Nbt.Repr A] [Nbt.Repr B] {g : Nbt.Global A}
    {p : Nbt.Access (Val Int32) A B} {as : List ObjTy} {base : IR.Nbt.Base as}
    {q : IR.Nbt.Path (Scope.Var Unit as .i32)} {xs : Args EncodedVal as}
    (h : Nbt.selection (.global g) p = ⟨as, base, q, xs⟩) : base = .global g.definition.ref := by
  simp only [Nbt.selection, Nbt.base, IR.Nbt.Base.rename] at h
  cases h
  rfl

/-- The native tag supplied by a literal or an observed scalar at the write site. -/
@[expose] public def writeTag {σ : Type} (ctx : Context σ) :
    {A : Type} → {r : Nbt.Repr A} → @Nbt.Source A r → Option Nbt.Any
  | _, _, @Nbt.Source.literal _ r v => some (@Nbt.ToNbt.toNbt _ r.toToNbt v)
  | _, _, .i32 x => (observe ctx x).map fun v => ⟨.int, .int v.word⟩
  | a, r, @Nbt.Source.snapshot _ _ k x => (observe (A := Nbt.Snapshot a) (a := .snapshot r.schema) (r := k) ctx x).map
      (taggedValue (s := r.schema))
  | _, _, @Nbt.Source.native _ _ t k x _ => (observe (A := Nbt.Data (some t)) (a := .nbt (some t)) (r := k) ctx x).map nativeValueTag
  | _, _, .quoted _ => none

private theorem put_global {W A B C : Type} [Nbt.Repr A] [Nbt.Repr B] [Nbt.Repr C]
    (rely : Store W → Store W → Prop) (ctx : Context (Store W)) (g : Nbt.Global A)
    (p : Nbt.Access (Val Int32) A B) (value : Nbt.Source C) (mode : IR.Nbt.Modify)
    {path : Selection} {tag : Nbt.Any}
    (known : selectedPath ctx p = some path) (payload : writeTag ctx value = some tag) :
    denote (Store.model rely) ctx (Nbt.put (.global g) p value mode) =
      Store.modifyAction mode (.ofGlobal g) path tag := by
  replace known := (selectedPath_selection ctx g p).trans known
  unfold Nbt.put
  generalize eq : Nbt.selection (.global g) p = out at known ⊢
  obtain ⟨as, base, q, xs⟩ := out
  have root := global_base eq
  subst base
  dsimp only at known
  cases seen : operands ctx (xs.map revealEncoded) with
  | none => simp [seen] at known
  | some vs =>
    have resolved : resolve q vs = path := by simpa [seen] using known
    cases value with
    | literal v =>
      have same : Nbt.ToNbt.toNbt v = tag := Option.some.inj payload
      subst tag
      simp only [Nbt.source, IR.Nbt.abstractWrite]
      erw [denote_memory, memoryAction_nbt, operands_append, seen]
      simp [operands, Args.map, supply, Store.model, globalMemory, globalNbtMemory, IR.Nbt.Base.rename,
        resolve_left, resolved, writeValue, IR.Nbt.Write.map, fromRef, StorageKey.ofGlobal]
    | i32 x =>
      cases observed : observe ctx x with
      | none => simp [writeTag, observed] at payload
      | some word =>
        have same : (⟨.int, .int word.word⟩ : Nbt.Any) = tag := by simpa [writeTag, observed] using payload
        subst tag
        have expr := (observe_encoded ctx x).trans observed
        simp only [Nbt.source, IR.Nbt.abstractWrite]
        erw [denote_memory, memoryAction_nbt, operands_append, seen]
        simp [operands, Args.map, supply, Store.model, globalMemory, globalNbtMemory, IR.Nbt.Base.rename,
          resolve_left, resolved, writeValue, IR.Nbt.Write.map, fromRef, StorageKey.ofGlobal, expr, lookup_single]
    | snapshot x =>
      cases observed : observe ctx x with
      | none => simp [writeTag, observed] at payload
      | some word =>
        have same : taggedValue word = tag := by simpa [writeTag, observed] using payload
        subst tag
        have expr := (observe_encoded ctx x).trans observed
        simp only [Nbt.source, IR.Nbt.abstractWrite]
        erw [denote_memory, memoryAction_nbt, operands_append, seen]
        simp [operands, Args.map, supply, Store.model, globalMemory, globalNbtMemory, IR.Nbt.Base.rename,
          resolve_left, resolved, writeValue, IR.Nbt.Write.map, fromRef, StorageKey.ofGlobal, expr, lookup_single]
    | native x _ =>
      cases observed : observe ctx x with
      | none => simp [writeTag, observed] at payload
      | some word =>
        have same : nativeValueTag word = tag := by simpa [writeTag, observed] using payload
        subst tag
        have expr := (observe_encoded ctx x).trans observed
        simp only [Nbt.source, IR.Nbt.abstractWrite]
        erw [denote_memory, memoryAction_nbt, operands_append, seen]
        simp [operands, Args.map, supply, Store.model, globalMemory, globalNbtMemory, IR.Nbt.Base.rename,
          resolve_left, resolved, writeValue, IR.Nbt.Write.map, fromRef, StorageKey.ofGlobal, expr, lookup_single]
    | quoted xs => cases payload

/-- Verify a source {name}`Nbt.set` with its chosen address and native payload. The
underlying action distinguishes an update, an unchanged value, and an invalid selection. -/
public theorem denote_set {W A B : Type} [Nbt.Repr A] [Nbt.Repr B]
    (rely : Store W → Store W → Prop) (ctx : Context (Store W)) (g : Nbt.Global A)
    (p : Nbt.Access (Val Int32) A B) (value : Nbt.Source B) {path : Selection} {tag : Nbt.Any}
    (known : selectedPath ctx p = some path) (payload : writeTag ctx value = some tag) :
    denote (Store.model rely) ctx (Nbt.set g p value) = Store.writeAction (.ofGlobal g) path tag :=
  private_decl% put_global rely ctx g p value .set known payload

/-- Verify a source {name}`Nbt.append` using the native list append action. -/
public theorem denote_append {W A B : Type} [Nbt.Repr A] [Nbt.Repr B]
    (rely : Store W → Store W → Prop) (ctx : Context (Store W)) (g : Nbt.Global A)
    (p : Nbt.Access (Val Int32) A (Array B)) (value : Nbt.Source B) {path : Selection} {tag : Nbt.Any}
    (known : selectedPath ctx p = some path) (payload : writeTag ctx value = some tag) :
    denote (Store.model rely) ctx (Nbt.append g p value) = Store.modifyAction .append (.ofGlobal g) path tag :=
  private_decl% put_global rely ctx g p value .append known payload

/-- Verify a source {name}`Nbt.prepend` using the native list prepend action. -/
public theorem denote_prepend {W A B : Type} [Nbt.Repr A] [Nbt.Repr B]
    (rely : Store W → Store W → Prop) (ctx : Context (Store W)) (g : Nbt.Global A)
    (p : Nbt.Access (Val Int32) A (Array B)) (value : Nbt.Source B) {path : Selection} {tag : Nbt.Any}
    (known : selectedPath ctx p = some path) (payload : writeTag ctx value = some tag) :
    denote (Store.model rely) ctx (Nbt.prepend g p value) = Store.modifyAction .prepend (.ofGlobal g) path tag :=
  private_decl% put_global rely ctx g p value .prepend known payload

private theorem transfer_global {W A B C D : Type} [Nbt.Repr A] [Nbt.Repr B] [Nbt.Repr C] [Nbt.Repr D]
    (rely : Store W → Store W → Prop) (ctx : Context (Store W))
    (dst : Nbt.Global A) (p : Nbt.Access (Val Int32) A B)
    (src : Nbt.Global C) (q : Nbt.Access (Val Int32) C D) (mode : IR.Nbt.Modify)
    {dp sp : Selection} (atDst : selectedPath ctx p = some dp) (atSrc : selectedPath ctx q = some sp) :
    denote (Store.model rely) ctx (Nbt.transfer (.global dst) p (.global src) q mode) =
      Store.copyAction (.ofGlobal dst) (.ofGlobal src) dp sp mode := by
  replace atDst := (selectedPath_selection ctx dst p).trans atDst
  replace atSrc := (selectedPath_selection ctx src q).trans atSrc
  unfold Nbt.transfer
  generalize d : Nbt.selection (.global dst) p = dsl at atDst ⊢
  generalize s : Nbt.selection (.global src) q = ssl at atSrc ⊢
  obtain ⟨as, dBase, dest, xs⟩ := dsl
  obtain ⟨bs, sBase, source, ys⟩ := ssl
  have := global_base d; have := global_base s
  subst dBase; subst sBase
  dsimp only at atDst atSrc
  cases left : operands ctx (xs.map revealEncoded) with
  | none => simp [left] at atDst
  | some vs =>
    cases right : operands ctx (ys.map revealEncoded) with
    | none => simp [right] at atSrc
    | some ws =>
      have dest' : resolve dest vs = dp := by simpa [left] using atDst
      have src' : resolve source ws = sp := by simpa [right] using atSrc
      erw [denote_memory, memoryAction_nbt, operands_append, left, right]
      simp [supply, Store.model, globalMemory, globalNbtMemory, IR.Nbt.Base.rename, resolve_left, resolve_right,
        dest', src', fromRef, StorageKey.ofGlobal]

/-- Verify {name}`Nbt.copy` using the values at the two source-selected addresses.
Read the copied tag before writing; the addresses may be equal. -/
public theorem denote_copy {W A B C : Type} [Nbt.Repr A] [Nbt.Repr B] [Nbt.Repr C]
    (rely : Store W → Store W → Prop) (ctx : Context (Store W))
    (dst : Nbt.Global A) (p : Nbt.Access (Val Int32) A B)
    (src : Nbt.Global C) (q : Nbt.Access (Val Int32) C B)
    {dp sp : Selection} (atDst : selectedPath ctx p = some dp) (atSrc : selectedPath ctx q = some sp) :
    denote (Store.model rely) ctx (Nbt.copy dst p src q) = Store.copyAction (.ofGlobal dst) (.ofGlobal src) dp sp .set :=
  private_decl% transfer_global rely ctx dst p src q .set atDst atSrc

/-- Verify {name}`Nbt.appendFrom` with the source read before the destination is changed. -/
public theorem denote_appendFrom {W A B C : Type} [Nbt.Repr A] [Nbt.Repr B] [Nbt.Repr C]
    (rely : Store W → Store W → Prop) (ctx : Context (Store W))
    (dst : Nbt.Global A) (p : Nbt.Access (Val Int32) A (Array B))
    (src : Nbt.Global C) (q : Nbt.Access (Val Int32) C B)
    {dp sp : Selection} (atDst : selectedPath ctx p = some dp) (atSrc : selectedPath ctx q = some sp) :
    denote (Store.model rely) ctx (Nbt.appendFrom dst p src q) =
      Store.copyAction (.ofGlobal dst) (.ofGlobal src) dp sp .append :=
  private_decl% transfer_global rely ctx dst p src q .append atDst atSrc

/-- Verify {name}`Nbt.prependFrom` with the source read before the destination is changed. -/
public theorem denote_prependFrom {W A B C : Type} [Nbt.Repr A] [Nbt.Repr B] [Nbt.Repr C]
    (rely : Store W → Store W → Prop) (ctx : Context (Store W))
    (dst : Nbt.Global A) (p : Nbt.Access (Val Int32) A (Array B))
    (src : Nbt.Global C) (q : Nbt.Access (Val Int32) C B)
    {dp sp : Selection} (atDst : selectedPath ctx p = some dp) (atSrc : selectedPath ctx q = some sp) :
    denote (Store.model rely) ctx (Nbt.prependFrom dst p src q) =
      Store.copyAction (.ofGlobal dst) (.ofGlobal src) dp sp .prepend :=
  private_decl% transfer_global rely ctx dst p src q .prepend atDst atSrc

/-- Verify {name}`Nbt.appendAll` by appending the source elements in order. An empty source list fails. -/
public theorem denote_appendAll {W A B C : Type} [Nbt.Repr A] [Nbt.Repr B] [Nbt.Repr C]
    (rely : Store W → Store W → Prop) (ctx : Context (Store W))
    (dst : Nbt.Global A) (p : Nbt.Access (Val Int32) A (Array B))
    (src : Nbt.Global C) (q : Nbt.Access (Val Int32) C (Array B))
    {dp sp : Selection} (atDst : selectedPath ctx p = some dp) (atSrc : selectedPath ctx q = some sp) :
    denote (Store.model rely) ctx (Nbt.appendAll dst p src q) =
      Store.copyAction (.ofGlobal dst) (.ofGlobal src) dp sp .appendAll :=
  private_decl% transfer_global rely ctx dst p src q .appendAll atDst atSrc

/-- Observe a typed global field or list element as its Lean value. Out-of-scope indices,
missing selections and mismatched tags have no typed view. -/
@[expose] public def Store.viewAt {W A B : Type} [Nbt.Repr A] [Nbt.Repr B] (s : Store W)
    (ctx : Context (Store W)) (g : Nbt.Global A) (p : Nbt.Access (Val Int32) A B) : Option B := do
  let path ← selectedPath ctx p
  let value ← s.select (.ofGlobal g) path
  (Nbt.FromNbt.fromNbt value).toOption

/-- The typed root selection does not introduce a field or an index. -/
@[simp] public theorem selectedPath_root {σ : Type} (ctx : Context σ) (A : Type) [Nbt.Repr A] :
    selectedPath ctx (Nbt.Access.root : Nbt.Access (Val Int32) A A) = some [] :=
  private_decl% (by simp [selectedPath])

/-- A field selector contributes exactly its derived native key. -/
@[simp] public theorem selectedPath_field {σ A B : Type} [Nbt.Repr A] [Nbt.Repr B]
    (ctx : Context σ) (f : Nbt.Field A B) : selectedPath ctx (Nbt.Access.field f) = some [.key f.key] :=
  private_decl% (by simp [selectedPath, segment])

/-- Composing two typed accesses concatenates the two resolved native paths. -/
@[simp] public theorem selectedPath_then {σ A B C : Type} [Nbt.Repr A] [Nbt.Repr B] [Nbt.Repr C]
    (ctx : Context σ) (p : Nbt.Access (Val Int32) A B) (q : Nbt.Access (Val Int32) B C) :
    selectedPath ctx (p.then q) = (do let l ← selectedPath ctx p; let r ← selectedPath ctx q; pure (l ++ r)) :=
  private_decl% (by simp [selectedPath])

/-- An array access appends the observed signed index to the prefix. -/
@[simp] public theorem selectedPath_at {σ A B : Type} [Nbt.Repr A] [Nbt.Repr B]
    (ctx : Context σ) (p : Nbt.Access (Val Int32) A (Array B)) (i : Val Int32) :
    selectedPath ctx (p.at i) = (do
      let path ← selectedPath ctx p
      let v ← observe ctx i
      pure (path ++ [.index v.word.toInt])) :=
  private_decl% (by
    simp only [selectedPath, Nbt.Access.raw_at, List.mapM_append, List.mapM_cons, List.mapM_nil, segment]
    cases p.raw.mapM (segment (observe ctx)) <;> cases observe ctx i <;> rfl)

/-- A typed read through a derived field follows the decoded owner. -/
public theorem Store.viewAt_field {W A B : Type} [Nbt.Repr A] [Nbt.Repr B] {s : Store W}
    {ctx : Context (Store W)} {g : Nbt.Global A} {x : A} (f : Nbt.Field A B) (seen : s.view g = some x) :
    s.viewAt ctx g (Nbt.Access.field f) = some (f.get x) := by
  rw [Store.viewAt, selectedPath_field]
  change decodeView (s.select (.ofGlobal g) ([] ++ [.key f.key])) = _
  apply Store.select_field_view f
  rw [Store.select_root]
  exact seen

/-- A typed read through a nonnegative captured index follows the decoded host array. -/
public theorem Store.viewAt_at {W A B : Type} [Nbt.Repr A] [Nbt.Repr B] {s : Store W}
    {ctx : Context (Store W)} {g : Nbt.Global A} {p : Nbt.Access (Val Int32) A (Array B)} {xs : Array B}
    {index : Val Int32} {word : Int32} {i : Nat}
    (seen : s.viewAt ctx g p = some xs) (obs : observe ctx index = some (.i32 word)) (nonneg : word.toInt = Int.ofNat i) :
    s.viewAt ctx g (p.at index) = xs[i]? := by
  rw [Store.viewAt, selectedPath_at, obs]
  rw [Store.viewAt] at seen
  cases h : selectedPath ctx p with
  | none => simp [h] at seen
  | some path =>
    rw [h] at seen
    change decodeView (s.select (.ofGlobal g) (path ++ [.index word.toInt])) = _
    rw [nonneg]
    exact Store.select_index_view seen i

private theorem selectedAction {W A B α : Type} [Nbt.Repr A] [Nbt.Repr B]
    (ctx : Context (Store W)) (g : Nbt.Global A) (p : Nbt.Access (Val Int32) A B)
    (k : Selection → Action (Store W) α) : selectionAction ctx g p k = supply (selectedPath ctx p) k := by
  rw [← selectedPath_selection ctx g p]
  unfold selectionAction
  split
  next as base path args eq =>
    cases operands ctx (args.map revealEncoded) <;> rfl

private theorem inspect_global {W A B : Type} [Nbt.Repr A] [Nbt.Repr B]
    (rely : Store W → Store W → Prop) (ctx : Context (Store W)) (g : Nbt.Global A)
    (p : Nbt.Access (Val Int32) A B) (numeric : Bool) :
    denote (Store.model rely) ctx (Nbt.inspect (.global g) p numeric) =
      selectionAction ctx g p (fun path => Store.readAction (.ofGlobal g) path numeric) := by
  unfold Nbt.inspect selectionAction Nbt.selection Nbt.base
  dsimp only
  erw [denote_memory, memoryAction_nbt]
  rfl

/-- Installing a named callee preserves the denotation of a typed global word read.
Its operands and native memory action both belong to the caller's original model. -/
public theorem readI32_withDefinition {σ A : Type} [Nbt.Repr A] (m : Model σ)
    (recipe : McFunction.Internal.Recipe) (depth : Nat) (ctx : Context σ)
    (g : Nbt.Global A) (p : Nbt.Access (Val Int32) A Int32) :
    denote (m.withDefinition recipe depth) ctx (Nbt.readI32 g p) = denote m ctx (Nbt.readI32 g p) :=
  private_decl% (by
    change denote _ ctx (Nbt.inspect (.global g) p true) = denote _ ctx (Nbt.inspect (.global g) p true)
    unfold Nbt.inspect Nbt.selection Nbt.base
    dsimp only
    erw [denote_memory, denote_memory, memoryAction_nbt])

/-- A typed global read observes exactly the selected IntTag, or uses the native Failure exit
for a missing element. The frame is unchanged. -/
public theorem denote_readI32 {W A : Type} [Nbt.Repr A] (rely : Store W → Store W → Prop)
    (ctx : Context (Store W)) (g : Nbt.Global A) (p : Nbt.Access (Val Int32) A Int32)
    {path : Selection} (known : selectedPath ctx p = some path) :
    denote (Store.model rely) ctx (Nbt.readI32 g p) = Store.readAction (.ofGlobal g) path true :=
  private_decl% (by
    change denote (Store.model rely) ctx (Nbt.inspect (.global g) p true) = _
    rw [inspect_global, selectedAction, known]
    rfl)

/-- A typed list measurement keeps its exact source address and the state at entry. -/
public theorem denote_length {W A B : Type} [Nbt.Repr A] [Nbt.Repr B] (rely : Store W → Store W → Prop)
    (ctx : Context (Store W)) (g : Nbt.Global A) (p : Nbt.Access (Val Int32) A (Array B))
    {path : Selection} (known : selectedPath ctx p = some path) :
    denote (Store.model rely) ctx (Nbt.length g p) = Store.readAction (.ofGlobal g) path false :=
  private_decl% (by
    change denote (Store.model rely) ctx (Nbt.inspect (.global g) p false) = _
    rw [inspect_global, selectedAction, known]
    rfl)

/-- The string length operation observes the selected native UTF-16 length. -/
public theorem denote_stringLength {W A : Type} [Nbt.Repr A] (rely : Store W → Store W → Prop)
    (ctx : Context (Store W)) (g : Nbt.Global A) (p : Nbt.Access (Val Int32) A String)
    {path : Selection} (known : selectedPath ctx p = some path) :
    denote (Store.model rely) ctx (Nbt.stringLength g p) = Store.readAction (.ofGlobal g) path false :=
  private_decl% (by
    change denote (Store.model rely) ctx (Nbt.inspect (.global g) p false) = _
    rw [inspect_global, selectedAction, known]
    rfl)

/-- A typed global snapshot reads one native location and returns its data at the
compile-time tag promised by the selected schema. -/
public theorem denote_snapshot {W A B : Type} [Nbt.Repr A] [rb : Nbt.Repr B] (rely : Store W → Store W → Prop)
    (ctx : Context (Store W)) (g : Nbt.Global A) (p : Nbt.Access (Val Int32) A B)
    {path : Selection} (known : selectedPath ctx p = some path) :
    denote (Store.model rely) ctx (Nbt.snapshot g p) = Store.snapshotAction rb.schema (.ofGlobal g) path :=
  private_decl% (by
    have step := selectedAction ctx g p (fun q => Store.snapshotAction rb.schema (.ofGlobal g) q)
    rw [known] at step
    unfold selectionAction at step
    unfold Nbt.snapshot
    unfold Nbt.selection Nbt.base at step ⊢
    dsimp only at step ⊢
    erw [denote_memory, memoryAction_nbt]
    exact step)

/-- Clearing a global list uses native replacement by an empty ListTag, including the
unchanged-target exit when the previous list was already empty. -/
public theorem denote_clear {W A B : Type} [Nbt.Repr A] [Nbt.Repr B] (rely : Store W → Store W → Prop)
    (ctx : Context (Store W)) (g : Nbt.Global A) (p : Nbt.Access (Val Int32) A (Array B))
    {path : Selection} (known : selectedPath ctx p = some path) :
    denote (Store.model rely) ctx (Nbt.clear g p) = Store.writeAction (.ofGlobal g) path ⟨.list, .list .nil⟩ :=
  private_decl% (by
    change denote (Store.model rely) ctx (Nbt.set g p (.literal (#[] : Array B))) = _
    exact denote_set rely ctx g p _ known (by simp [writeTag, Nbt.Repr.array_encode, Nbt.Values.ofValues]))

/-- An IntTag read produces its payload without modifying any location. -/
public theorem readI32_wp {W A : Type} [Nbt.Repr A] {rely : Store W → Store W → Prop}
    {ctx : Context (Store W)} {g : Nbt.Global A} {p : Nbt.Access (Val Int32) A Int32}
    {path : Selection} {s : Store W} {word : Int32} {Q : PostCond (Value .i32) (Shape (Store W))}
    (pathKnown : selectedPath ctx p = some path) (valueKnown : s.select (.ofGlobal g) path = some ⟨.int, .int word⟩)
    (h : (Q.1 (.i32 word) s).down) : Satisfies (denote (Store.model rely) ctx (Nbt.readI32 g p)) Q s :=
  private_decl% (by
    rw [denote_readI32 _ _ _ _ pathKnown]
    simp only [Satisfies, Store.readAction, PredTrans.apply, ofRelation, valueKnown]
    refine ⟨⟨.ok (.i32 word), s, rfl, rfl⟩, ?_⟩
    rintro r t ⟨eq, step⟩
    subst t; subst r; exact h)

/-- A resolved typed IntTag view agrees exactly with its native storage selection. -/
public theorem Store.viewAt_int_iff {W A : Type} [Nbt.Repr A]
    {ctx : Context (Store W)} {g : Nbt.Global A} {p : Nbt.Access (Val Int32) A Int32}
    {s : Store W} {word : Int32} {path : Selection} (whereAt : selectedPath ctx p = some path) :
    s.viewAt ctx g p = some word ↔ s.select (.ofGlobal g) path = some ⟨.int, .int word⟩ := by
  simp only [Store.viewAt, whereAt]
  change (s.select (.ofGlobal g) path >>= fun v => (Nbt.FromNbt.fromNbt v).toOption) = some word ↔ _
  rcases s.select (.ofGlobal g) path with _ | ⟨tag, tagValue⟩
  · simp
  cases tagValue <;> first
    | change (none : Option Int32) = some word ↔ _; simp
    | rename_i n
      change some n = some word ↔ _
      exact ⟨fun eq => by cases Option.some.inj eq; rfl, fun eq => by cases eq; rfl⟩

/-- Verify a typed integer read directly from its host view, without unpacking raw NBT. -/
public theorem readI32_view_wp {W A : Type} [Nbt.Repr A] {rely : Store W → Store W → Prop}
    {ctx : Context (Store W)} {g : Nbt.Global A} {p : Nbt.Access (Val Int32) A Int32}
    {s : Store W} {word : Int32} {Q : PostCond (Value .i32) (Shape (Store W))}
    (value : s.viewAt ctx g p = some word) (h : (Q.1 (.i32 word) s).down) :
    Satisfies (denote (Store.model rely) ctx (Nbt.readI32 g p)) Q s := by
  rcases whereAt : selectedPath ctx p with _ | path
  · simp [Store.viewAt, whereAt] at value
  · exact readI32_wp whereAt ((Store.viewAt_int_iff whereAt).mp value) h

/-- An ignored native set has the updated state on a change and the original state on
an unchanged write. Existence of a replacement excludes invalid paths. -/
public theorem set_ignore_wp {W A B : Type} [Nbt.Repr A] [Nbt.Repr B]
    {rely : Store W → Store W → Prop} {ctx : Context (Store W)} {g : Nbt.Global A}
    {p : Nbt.Access (Val Int32) A B} {value : Nbt.Source B} {s t : Store W} {path : Selection}
    {tag : Nbt.Any} {Q : PostCond (Value .unit) (Shape (Store W))}
    (whereAt : selectedPath ctx p = some path) (payload : writeTag ctx value = some tag)
    (replace : s.replace (.ofGlobal g) path (nativeTag tag) = some t) (changed : (Q.1 .unit t).down)
    (unchanged : ∀ old, s.select (.ofGlobal g) path = some old → SameTagValue old tag → (Q.1 .unit s).down) :
    Satisfies (denote (Store.model rely) ctx (Nbt.set g p value).ignore) Q s := by
  apply ignore_wp
  rw [denote_set _ _ _ _ _ whereAt payload, Store.satisfies_write, replace]
  exact ⟨fun ⟨old, present, equal⟩ => unchanged old present equal, fun _ => changed⟩

/-- Overwrite an existing typed integer while ignoring native unchanged-value Failure.
The destination holds the new word on either exit, and the frame remains unchanged.
The existing typed view is essential: ignoring an invalid index does not create it. -/
public theorem setI32_ignore_wp {W A : Type} [Nbt.Repr A] {rely : Store W → Store W → Prop}
    {ctx : Context (Store W)} {g : Nbt.Global A} {p : Nbt.Access (Val Int32) A Int32}
    {x : Val Int32} {s : Store W} {old word : Int32} {path : Selection} {Q : PostCond (Value .unit) (Shape (Store W))}
    (whereAt : selectedPath ctx p = some path) (before : s.viewAt ctx g p = some old)
    (value : observe ctx x = some (.i32 word))
    (next : ∀ t, t.viewAt ctx g p = some word → s.Frames t (.ofGlobal g) path → (Q.1 .unit t).down) :
    Satisfies (denote (Store.model rely) ctx (Nbt.set g p (.i32 x)).ignore) Q s := by
  have oldTag := (Store.viewAt_int_iff whereAt).mp before
  obtain ⟨t, updated⟩ := Store.replace_of_select oldTag (⟨.int, .int word⟩ : Nbt.Any)
  apply set_ignore_wp (tag := ⟨.int, .int word⟩) whereAt (by simp [writeTag, value, Value.word])
    (by simpa only [nativeTag_int] using updated)
  · exact next t ((Store.viewAt_int_iff whereAt).mpr (Store.select_replace_self updated)) (Store.frames_replace updated)
  · intro v previous eq
    rw [oldTag] at previous
    cases previous
    obtain rfl : old = word := sameTagValue_int _ _ |>.mp eq
    exact next s before (.refl _ _ _)

/-- Overwrite an existing integer field, retaining the exact decoded record on either
native exit. The access may contain composed prefixes used by source syntax. -/
public theorem setI32_field_ignore_wp {W A : Type} [Nbt.Repr A] {rely : Store W → Store W → Prop}
    {ctx : Context (Store W)} {g : Nbt.Global A} {p : Nbt.Access (Val Int32) A Int32}
    (f : Nbt.Field A Int32) {x : Val Int32} {s : Store W} {v : A} {word : Int32}
    {Q : PostCond (Value .unit) (Shape (Store W))}
    (whereAt : selectedPath ctx p = some [.key f.key]) (before : s.view g = some v)
    (value : observe ctx x = some (.i32 word))
    (next : ∀ t, t.view g = some (f.set v word) → s.Frames t (.ofGlobal g) [.key f.key] → (Q.1 .unit t).down) :
    Satisfies (denote (Store.model rely) ctx (Nbt.set g p (.i32 x)).ignore) Q s := private_decl% (by
  let tag : Nbt.Any := ⟨.int, .int word⟩
  obtain ⟨t, replaced, view⟩ := Store.replace_field_view f tag before (y := word) (by rfl)
  have same : s.viewAt ctx g p = some (f.get v) := by
    have old := Store.viewAt_field (ctx := ctx) f before
    rw [Store.viewAt, selectedPath_field] at old
    rw [Store.viewAt, whereAt]
    exact old
  have oldTag := (Store.viewAt_int_iff whereAt).mp same
  apply set_ignore_wp (tag := tag) whereAt (by simp [writeTag, value, Value.word, tag])
    (by simpa only [tag, nativeTag_int] using replaced)
  · exact next t view (Store.frames_replace replaced)
  · intro raw found eq
    rw [oldTag] at found
    cases found
    have h : f.get v = word := (sameTagValue_int _ _).mp eq
    subst word
    exact next s (by simpa only [f.set_get] using before) (.refl _ _ _))

/-- Overwrite one in-range integer array element, retaining a decoded view of the whole
record and the native frame outside the selected index. -/
public theorem setI32_index_ignore_wp {W A : Type} [Nbt.Repr A] {rely : Store W → Store W → Prop}
    {ctx : Context (Store W)} {g : Nbt.Global A} {p : Nbt.Access (Val Int32) A Int32}
    (f : Nbt.Field A (Array Int32)) {x : Val Int32} {s : Store W} {v : A} {word : Int32}
    {Q : PostCond (Value .unit) (Shape (Store W))} {i : Nat}
    (whereAt : selectedPath ctx p = some [.key f.key, .index (.ofNat i)]) (before : s.view g = some v)
    (bound : i < (f.get v).size) (value : observe ctx x = some (.i32 word))
    (next : ∀ t, t.view g = some (f.set v ((f.get v).setIfInBounds i word)) →
      s.Frames t (.ofGlobal g) [.key f.key, .index (.ofNat i)] → (Q.1 .unit t).down) :
    Satisfies (denote (Store.model rely) ctx (Nbt.set g p (.i32 x)).ignore) Q s := private_decl% (by
  let tag : Nbt.Any := ⟨.int, .int word⟩
  obtain ⟨t, replaced, view⟩ := Store.replace_field_index_view f tag before (y := word) (by rfl) i bound
  have arr : decodeView (s.select (.ofGlobal g) [.key f.key]) = some (f.get v) := by
    have read := Store.viewAt_field (ctx := ctx) f before
    rw [Store.viewAt, selectedPath_field] at read
    exact read
  have same : s.viewAt ctx g p = some (f.get v)[i] := by
    rw [Store.viewAt, whereAt]
    change decodeView (s.select (.ofGlobal g) ([.key f.key] ++ [.index (.ofNat i)])) = _
    rw [Store.select_index_view arr i, Array.getElem?_eq_getElem bound]
  have oldTag := (Store.viewAt_int_iff whereAt).mp same
  apply set_ignore_wp (tag := tag) whereAt (by simp [writeTag, value, Value.word, tag])
    (by simpa only [tag, nativeTag_int] using replaced)
  · exact next t view (Store.frames_replace replaced)
  · intro raw found eq
    rw [oldTag] at found
    cases found
    have h : (f.get v)[i] = word := (sameTagValue_int _ _).mp eq
    subst word
    exact next s (by simpa only [Array.setIfInBounds, dite_eq_left bound, Array.set_getElem_self, f.set_get] using before)
      (.refl _ _ _))

/-- Replace an integer array field with a host array. An identical native list keeps the
same typed value, so ignoring that exit establishes the same whole-record update. -/
public theorem setWords_field_ignore_wp {W A : Type} [Nbt.Repr A] {rely : Store W → Store W → Prop}
    {ctx : Context (Store W)} {g : Nbt.Global A} {p : Nbt.Access (Val Int32) A (Array Int32)}
    (f : Nbt.Field A (Array Int32)) {s : Store W} {v : A} (words : Array Int32)
    {Q : PostCond (Value .unit) (Shape (Store W))}
    (whereAt : selectedPath ctx p = some [.key f.key]) (before : s.view g = some v)
    (next : ∀ t, t.view g = some (f.set v words) → s.Frames t (.ofGlobal g) [.key f.key] → (Q.1 .unit t).down) :
    Satisfies (denote (Store.model rely) ctx (Nbt.set g p (.literal words)).ignore) Q s := by
  let tag := @Nbt.ToNbt.toNbt (Array Int32) Nbt.Repr.toToNbt words
  have word : @Nbt.FromNbt.fromNbt (Array Int32) Nbt.Repr.toFromNbt tag = .ok words := Nbt.Repr.roundTrip words
  obtain ⟨t, updated, decoded⟩ := Store.replace_field_view f tag before word
  have tagView : decodeView (some tag) = some words := by
    change (@Nbt.FromNbt.fromNbt (Array Int32) Nbt.Repr.toFromNbt tag).toOption = _
    rw [word]
    rfl
  apply set_ignore_wp whereAt (tag := tag) rfl (by simpa only [nativeTag_words tagView] using updated)
  · exact next t decoded (Store.frames_replace updated)
  · intro old present same
    have h := Store.viewAt_field (ctx := ctx) f before
    rw [Store.viewAt, selectedPath_field] at h
    change decodeView (s.select (.ofGlobal g) [.key f.key]) = some (f.get v) at h
    rw [present] at h
    have eq := sameTagValue_words h tagView same
    rw [← eq, f.set_get] at next
    exact next s before (.refl _ _ _)

/-- A rely relation that preserves a document's decoded value transports every invariant
of that view across a checkpoint, alongside any other facts from the same transition. -/
public theorem checkpoint_view_wp {W A : Type} [Nbt.Repr A] {rely : Store W → Store W → Prop}
    {ctx : Context (Store W)} {g : Nbt.Global A} {s : Store W}
    {Q : PostCond (Value .unit) (Shape (Store W))}
    (existsStep : ∃ t, rely s t) (protectedView : ∀ t, rely s t → t.view g = s.view g)
    (next : ∀ t, rely s t → t.view g = s.view g → (Q.1 .unit t).down) :
    Satisfies (denote (Store.model rely) ctx Task.checkpoint) Q s := by
  apply checkpoint_wp
  · rcases existsStep with ⟨t, step⟩
    exact ⟨t, (Store.model_resume rely _ s t).mpr step⟩
  · intro t step
    have h := (Store.model_resume rely _ s t).mp step
    exact next t h (protectedView t h)

end Oria.Verification
