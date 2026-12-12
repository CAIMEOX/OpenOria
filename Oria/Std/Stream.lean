module

public import Oria.Language.TypedNbt
public import Oria.Language.Object
public import Oria.IR.Common.Schema
public import Oria.Verification
meta import Oria.Meta

set_option doc.verso true
set_option doc.verso.module false
set_option linter.missingDocs true

/-!
# Fused runtime streams

Lean's `Std.IterM` chooses yield, skip, and done in the host monad. Here that choice
depends on Minecraft values, and each source probe may suspend. A stream stages those
three cases into one object loop. Its cursors and pending zip elements are inline words.
The element exposed to Lean callbacks may also be a tuple of expressions or a typed path.
-/

namespace Oria.Std

namespace Stream.Internal

/-- Source type and object representation of a stream's inline words. -/
public structure Carrier where
  ty : Type
  code : ObjTy
  [rep : Object ty code]

/-- Control returned by a single stream step. -/
public inductive StepKind where
  | done | skip | emit
  deriving Oria.Object

/-- One inline cursor transition and its element words. -/
@[value_type]
public structure Step (S X : Type) where
  kind : StepKind
  cursor : S
  item : X
  deriving Oria.Object

/-- Two inline cursor or element components. -/
@[value_type]
public structure Words (L R : Type) where
  left : L
  right : R
  deriving Oria.Object

/-- Input cursors and the left element retained while the right input skips. -/
@[value_type]
public structure ZipCursor (L R X : Type) where
  left : L
  right : R
  pending : X
  buffered : Bool
  deriving Oria.Object

end Stream.Internal

open Stream.Internal

attribute [local instance] Carrier.rep

private abbrev carrier (A : Type) {a : ObjTy} [inst : Object A a] : Carrier := @Carrier.mk A a inst

/-- A host description of a finite object sequence. The grade covers the source and
its filters. Elements are staged descriptions, consumed in source order by a fold. -/
public structure Stream (g : Grade) (α : Type) where
  private mk ::
  private state : Carrier
  private raw : Carrier
  private initial : Prog g state.ty
  private filler : Prog .pure raw.ty
  private project : Val raw.ty → α
  private step : ∀ {h : Grade}, g.Below h → Prog h Unit → Val state.ty →
    Prog h (Step state.ty raw.ty)

namespace Stream

private def transition {S X : Type} {s x : ObjTy} [Object S s] [Object X x]
    (kind : Prog .pure StepKind) (cursor : Val S) (item : Val X) : Prog .pure (Step S X) := do
  let k ← kind
  return {kind := k, cursor := cursor, item := item}

private theorem belowTrans {g h k : Grade} (ab : g.Below h) (bc : h.Below k) : g.Below k := by
  constructor
  · rw [← bc.1, ← BitVec.or_assoc, ab.1]
  · rw [← bc.2, ← BitVec.or_assoc, ab.2]

/-- Produce the signed half-open range in ascending order. Each visited index costs
one source probe. An empty or reversed range performs zero probes. -/
public def range (first stop : Val Int32) : Stream .pure (Val Int32) where
  state := carrier Int32
  raw := carrier Int32
  initial := Prog.pure first
  filler := Prog.pure (I32.lit 0)
  project := id
  step := fun bound before i => do
    if i < stop then
      before
      transition StepKind.Obj.Ctor.emit (i + 1) i
    else
      (transition StepKind.Obj.Ctor.done i i).weaken bound

/-- Compose a Lean mapping of staged elements. Its object expressions execute when
demanded by the consumer. A mapping can return a Lean tuple of staged values. -/
public def map (xs : Stream g α) (f : α → β) : Stream g β :=
  {xs with project := f ∘ xs.project}

/-- Keep elements satisfying an object predicate. Rejected elements still consume a
source probe. The predicate runs once per offered element and propagates Failure. -/
public def filter (xs : Stream g α) (test : α → Prog p Bool) : Stream (g.seq p) α :=
  {xs with
    initial := xs.initial.weaken (Grade.below_join_left g p)
    step := fun {h} bound before cursor => do
      let next ← xs.step (belowTrans (Grade.below_join_left g p) bound) before cursor
      match next.kind with
      | .emit =>
        let keep ← (test (xs.project next.item)).weaken (h := h)
          (belowTrans (Grade.below_join_right g p) bound)
        if keep then return next
        else transition StepKind.Obj.Ctor.skip next.cursor next.item
      | _ => return next}

private def arraySource {l a b : Type} [r : Nbt.Repr a] [Nbt.Repr b] [Nbt.ToLocation l a r]
    (root : l) (path : Nbt.Access (Val Int32) a (Array b))
    (read : Val Int32 → Prog IR.Nbt.readGrade Int32) : Stream IR.Nbt.readGrade (Val Int32) where
  state := carrier (Words Int32 Int32)
  raw := carrier Int32
  initial := do
    let n ← Nbt.length root path
    return {left := 0, right := n}
  filler := Prog.pure (I32.lit 0)
  project := id
  step := fun {h} bound before cursor => do
    let i := cursor.left
    if i < cursor.right then
      before
      let x ← (read i).weaken (h := h) bound
      let next : Val (Words Int32 Int32) ← {left := i + 1, right := cursor.right}
      transition StepKind.Obj.Ctor.emit next x
    else
      transition StepKind.Obj.Ctor.done cursor i

/-- Visit an owned NBT array as typed element paths. Its length is read once at fold
entry. Access through a path observes the document when the consumer executes it. -/
public def arrayPaths {l a b : Type} [r : Nbt.Repr a] [Nbt.Repr b] [Nbt.ToLocation l a r]
    (root : l) (path : Nbt.Access (Val Int32) a (Array b)) :
    Stream IR.Nbt.readGrade (Nbt.Access (Val Int32) a b) :=
  (arraySource root path fun i => (Prog.pure i).weaken).map path.at

/-- Read signed words from an owned NBT array. The initial length bounds the traversal.
Each visited word is read once, after its probe. A missing element propagates Failure. -/
public def i32Array {l a : Type} [r : Nbt.Repr a] [Nbt.ToLocation l a r]
    (root : l) (path : Nbt.Access (Val Int32) a (Array Int32)) : Stream IR.Nbt.readGrade (Val Int32) :=
  arraySource root path fun i => Nbt.readI32 root (path.at i)

/-- Initialize both sources from left to right and pair successive emitted elements.
Pull the left source first and buffer its element while the right filter skips. If
the right ends first, one unmatched left element has already been pulled. Failure
from either source, including an initial length read, propagates. -/
public def zip (xs : Stream g α) (ys : Stream p β) : Stream (g.seq p) (α × β) where
  state := carrier (ZipCursor xs.state.ty ys.state.ty xs.raw.ty)
  raw := carrier (Words xs.raw.ty ys.raw.ty)
  initial := do
    let l ← xs.initial
    let r ← ys.initial
    let empty ← xs.filler
    return {left := l, right := r, pending := empty, buffered := Oria.Bool.lit false}
  filler := do
    let l ← xs.filler
    let r ← ys.filler
    return {left := l, right := r}
  project := fun pair => (xs.project (Words.Obj.Field.left pair), ys.project (Words.Obj.Field.right pair))
  step := fun bound before cursor => do
    let left : Val (Step xs.state.ty xs.raw.ty) ←
      if cursor.buffered then
        transition StepKind.Obj.Ctor.emit cursor.left cursor.pending
      else xs.step (belowTrans (Grade.below_join_left g p) bound) before cursor.left
    match Step.Obj.Field.kind left with
    | .emit =>
      let right ← ys.step (belowTrans (Grade.below_join_right g p) bound) before cursor.right
      let item : Val (Words xs.raw.ty ys.raw.ty) ← {left := left.item, right := right.item}
      let buffered : Val Bool ← match right.kind with
        | .skip => Prog.pure (Oria.Bool.lit true)
        | _ => Prog.pure (Oria.Bool.lit false)
      let next : Val (ZipCursor xs.state.ty ys.state.ty xs.raw.ty) ←
        {left := left.cursor, right := right.cursor, pending := left.item, buffered := buffered}
      return {kind := right.kind, cursor := next, item := item}
    | _ =>
      let r ← ys.filler
      let item : Val (Words xs.raw.ty ys.raw.ty) ← {left := left.item, right := r}
      let next : Val (ZipCursor xs.state.ty ys.state.ty xs.raw.ty) ← {cursor with left := left.cursor}
      return {kind := left.kind, cursor := next, item := item}

private def drive {B : Type} {b : ObjTy} {r : Region} [Object B b] (xs : Stream g α)
    (bound : g.Below h) (before : Prog h Unit) (initial : Val B r)
    (consume : α → Val B r → Prog h B r) : Prog h B r := do
  let first ← xs.initial.weaken bound
  let loop : Val xs.state.ty → Val B r → Prog h B r := Prog.fix fun next cursor acc => do
    let step ← xs.step bound before cursor
    match step.kind with
    | .done => return acc
    | .skip => next step.cursor acc
    | .emit =>
      let result ← consume (xs.project step.item) acc
      next step.cursor result
  loop first initial

/-- Fold in emission order with one staged loop and the union of source and consumer
grades. Empty streams return the seed. A failing step exits before later probes.

```lean
open Oria Oria.Std
example (n : Val Int32) : Prog .pure Int32 :=
  let xs := (Stream.range 0 n).filter fun i => Prog.pure (i < 10)
  (xs.map (fun i => i + 1)).fold 0 fun x acc => Prog.pure (acc + x)
```
-/
public def fold {B : Type} {b : ObjTy} {r : Region} [Object B b] (xs : Stream g α)
    (initial : Val B r) (consume : α → Val B r → Prog p B r) : Prog (g.seq p) B r :=
  drive xs (Grade.below_join_left g p) ((Prog.pure Val.unit).weaken (Grade.pure_below _))
    initial fun x acc => (consume x acc).weaken (Grade.below_join_right g p)

/-- A mapped fold builds the same program as composing the map into its consumer. -/
public theorem fold_map {B : Type} {b : ObjTy} {r : Region} [Object B b]
    (xs : Stream g α) (f : α → β) (initial : Val B r) (consume : β → Val B r → Prog p B r) :
    (xs.map f).fold initial consume = xs.fold initial (fun x acc => consume (f x) acc) :=
  private_decl% rfl

/-- Fold with a checkpoint before every visited source element, including elements
rejected by a filter on either side of a zip. Buffered values survive a park. -/
public def foldTask {B : Type} {b : ObjTy} {r : Region} [Object B b] (xs : Stream g α)
    (initial : Val B r) (consume : α → Val B r → Prog p B r) : Prog (Grade.suspension.seq (g.seq p)) B r :=
  let rest := Grade.below_join_right .suspension (g.seq p)
  drive xs (belowTrans (Grade.below_join_left g p) rest)
    (Task.checkpoint.weaken (Grade.below_join_left ..)) initial fun x acc =>
      (consume x acc).weaken (belowTrans (Grade.below_join_right g p) rest)

end Stream
end Oria.Std
