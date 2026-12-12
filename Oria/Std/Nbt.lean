module

public import Oria.Std.Data
public import Oria.Std.Iteration
public import Oria.Language.TypedNbt
public import Oria.Language.Failure
import all Oria.Language.TypedNbt
meta import Oria.Meta.Elab.ProgDo

set_option doc.verso true
set_option doc.verso.module false
set_option linter.missingDocs true

/-!
# Typed native documents

Derive `Nbt.Repr` for a host record to obtain its native representation, codec round-trip
law, and typed field paths. `Nbt.Ref A` owns mutable native contents in the invocation
arena. Lists and scalar fields can be operated on without materializing each element.
Writes retain native data-modification failure: equal assignments and clearing an empty
list fail. Missing compound fields can be created; invalid array indices fail.
`ensure` accepts a successful set or verifies that the destination already has the
requested native value.
`store` publishes a copy to world data. `snapshot` copies a typed selection into an immutable
`Nbt.Snapshot A`. It can be written back at the same source type or persisted in a
typed root. `Nbt.asData` exposes the snapshot's exact native tag to command arguments;
both views share one pointer. Arena references remain invocation-local.

`Nbt.Global A` declares a pack-relative storage subtree with a host initial value. Register it
with `Datapack.global`; `Datapack.Spec.settings.ns` supplies its namespace.
The same read, set, length, clear, copy, and snapshot operations
accept arena references and globals through `ToLocation`; copies can cross those address
spaces. Global contents survive entry cleanup and matching-schema reloads. Their fields
also support `let n ← state.count` and `state.count := n + 1` in object do blocks.
These operations retain `memoryRead`/`memoryWrite` effects regardless of storage lifetime.
See `Oria.Examples.GlobalNbt` for a complete declaration and datapack.
-/

namespace Oria.Nbt

open Oria.Std.Command.Arg

/-- Measure one native query match beneath a typed document selection without allocating
a snapshot. A compound filter may use a runtime compound snapshot; zero or multiple
matches leave through Failure. As in native data get, a numeric tag is floored and a
collection or string supplies its size. -/
@[noinline] public def getAt {l a b : Type} [r : Repr a] [Repr b] [ToLocation l a r]
    (root : l) (p : Access (Val Int32) a b) (query : Query) : Prog IR.Nbt.readGrade Int32 :=
  inspectAt (ToLocation.toLocation root) p query.operands

/-- Copy an owned typed selection into external NBT. Equal contents use native Failure.
The destination retains native path semantics; this does not create an alias to the arena.

```lean
open Oria
example (xs : Val (Nbt.Ref (Array Int32))) :=
  Nbt.store xs Nbt.Access.root (.storage "demo:result") (.key "values")
```
-/
@[noinline] public def store {l a b : Type} [r : Repr a] [Repr b] [ToLocation l a r]
    (root : l) (p : Access (Val Int32) a b) (target : DataTarget)
    (destination : Query) :
    Prog ⟨target.requirements,
      Eff.memoryRead ||| Eff.world ||| Eff.scoreboardRead ||| Eff.random ||| Eff.failure⟩ Unit :=
  exportTo (ToLocation.toLocation root) p target.target destination.operands

/-- Append a runtime count of copies of a host value to a typed native list, retaining
its existing elements. A nonpositive count succeeds without accessing the list.
Each full batch appends 32 copies with one native command from an invocation-local
template. The remainder appends one value at a time. A task checkpoint precedes each
append. Native Failure propagates and leaves earlier appends in place.

```lean
open Oria
example (xs : Val (Nbt.Ref (Array Int32))) (count : Val Int32) :=
  Nbt.appendReplicate xs Nbt.Access.root count (0 : Int32)
```
-/
public def appendReplicate {l a b : Type} [r : Repr a] [Repr b] [ToLocation l a r]
    (root : l) (path : Access (Val Int32) a (Array b)) (count : Val Int32) (value : b) :
    Prog (Grade.suspension.seq IR.Nbt.copyGrade) Unit := do
  let batchSize : Nat := 32
  let width := I32.lit (Int32.ofNat batchSize)
  let tail ← (do
    if I32.lt count width then return count
    else
      let block ← alloc (Array.replicate batchSize value)
      let rec batches (remaining : Val Int32) : Prog (Grade.suspension.seq IR.Nbt.copyGrade) Int32 := do
        Task.checkpoint
        appendAll root path block .root
        -- Only full batches enter the loop, so the remaining count stays nonnegative.
        let rest := remaining - width
        if I32.lt rest width then return rest
        else batches rest
      batches count : Prog (Grade.suspension.seq IR.Nbt.copyGrade) Int32)
  Task.forRange 0 tail fun _ => append root path (.literal value)

-- Each singleton changes its initially empty root. Both sets therefore validate
-- the value at exactly the native path depth used by the final comparison.
private def sameSingletons (left right : Val (Data (some .list))) : Prog IR.Nbt.copyGrade Bool := do
  let leftRoot ← alloc (Value.list .nil)
  let rightRoot ← alloc (Value.list .nil)
  set leftRoot Access.root (.native left)
  set rightRoot Access.root (.native right)
  let changed ← (copy leftRoot Access.root rightRoot Access.root).isSuccess
  return Oria.Bool.not changed

/-- Compare snapshots by native NBT equality, including numeric tags and list order.
Each value is wrapped in a singleton list so unknown tags can be copied verbatim.
Failure to prepare either operand propagates. Scratch values live in the invocation arena. -/
public def sameValue {l r : Option Tag} {p q : Region} (left : Val (Data l) p)
    (right : Val (Data r) q) : Prog IR.Nbt.copyGrade Bool := do
  let xs ← readAll left
  let ys ← readAll right
  sameSingletons xs ys

/-- Set a typed field or index, accepting a successful native write or a subsequent
read of the same tag and value. A missing or different selection after a failed
write propagates Failure. Missing compound keys are created by the native write. -/
public def ensure {l a b : Type} [r : Repr a] [Repr b] [ToLocation l a r]
    (root : l) (path : Access (Val Int32) a b) (value : Source b) : Prog IR.Nbt.copyGrade Unit := do
  try
    set root path value
  catch _ =>
    let current ← snapshot root path
    let wanted ← alloc (#[] : Array b)
    append wanted Access.root value
    let expected ← snapshot wanted Access.root
    let actual ← readAll (asData current)
    let equal ← sameSingletons (asData expected) actual
    if Oria.Bool.not equal then Prog.fail

end Oria.Nbt

namespace Oria.Std.Data

open Oria.Std.Command.Arg

private def ensureAt {t : Option Nbt.Tag} {r : Region} (target : DataTarget)
    (path : Nbt.Query) (value : Val (Nbt.Data t) r) :
    Prog ((grade target).seq IR.Nbt.copyGrade) Unit := do
  try
    (write target path value).discard
  catch _ =>
    let current ← readOne target (some path)
    let equal ← Nbt.sameValue value current
    if Oria.Bool.not equal then Prog.fail

private def ensureEntity {t : Option Nbt.Tag} {r : Region} (selector : Oria.Command.Selector)
    (path : Nbt.Query) (value : Val (Nbt.Data t) r) :
    Prog ((grade (.entity (.selector selector))).seq IR.Nbt.copyGrade) Unit := by
  let run := (Nbt.alloc (0 : Int32)).bind fun done =>
    let deliver := (ensureAt (.entity .self) path value).bind fun _ => Nbt.set done .root (.i32 1)
    (Execute.asSingle selector deliver).bind fun _ =>
      (Nbt.readI32 done .root).bind fun ok =>
        Prog.branch (I32.eq ok (I32.lit 0)) Prog.fail (Prog.pure Val.unit)
  have req : (DataTarget.entity (.selector selector)).requirements = selector.requirements := rfl
  have selfReq : (DataTarget.entity .self).requirements = Req.executor := rfl
  simpa [grade, req, selfReq, Execute.Scope.grade_as, IR.Nbt.externalGrade, IR.Nbt.copyGrade,
    IR.Nbt.readGrade, IR.Nbt.writeGrade, Grade.seq, Grade.join, Grade.pure, Grade.handled, Grade.failure,
    Req.none, Req.executor, Eff.world, Eff.scoreboardRead, Eff.random, Eff.failure, Eff.memoryRead, Eff.memoryWrite]
    using run

/--
Write a native snapshot to a field or index path. Native write success completes
the operation. After native failure, require an accessible value with the same tag
and contents. Missing receivers, invalid indices, and unequal values use Failure.
An entity selector is resolved once and must match exactly one entity before writing.
Entity and block writes use the receiver's native serialization. The comparison
uses invocation-local storage and retains the target's context requirements.

```lean
open Oria Oria.Std
example (value : Val (Nbt.Data (some .string))) :=
  Data.ensure (.storage "demo:state") (.key "label") value
```
-/
public def ensure {t : Option Nbt.Tag} {r : Region} (target : DataTarget)
    (path : Nbt.Query) (value : Val (Nbt.Data t) r)
    (_single : path.Singular := by simp (config := { zetaDelta := true })) :
    Prog ((grade target).seq IR.Nbt.copyGrade) Unit :=
  match target with
  | .entity (.selector s) => ensureEntity s path value
  | .entity (.select raw) => by
    have req : (Target.selector (.query raw)).requirements = (Target.select raw).requirements := by
      change Req.all = Req.all ||| Req.none
      decide
    simpa only [grade, DataTarget.requirements, req] using ensureEntity (.query raw) path value
  | stable => ensureAt stable path value

end Oria.Std.Data
