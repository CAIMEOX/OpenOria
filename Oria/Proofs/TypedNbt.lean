module

public import Oria
public import Oria.Datapack
public import Oria.Proofs.Fixtures.Memory
import Oria.Nbt.Deriving
meta import Oria
meta import Oria.Datapack
meta import Oria.Proofs.Fixtures.Memory
meta import Oria.Nbt.Deriving

namespace Oria.Proofs.TypedNbt

open Oria

private def balance : Nbt.Global Int32 := Nbt.Global.init "state" (.key "balance") 0

@[mcfunction]
private def readBalance := (Nbt.readI32 balance .root).discard

/--
error: datapack `Oria.Proofs.TypedNbt.unregisteredBalance`: Unregistered NBT global in Oria.Proofs.TypedNbt.readBalance: state "balance"
  expected int; register this document with Datapack.global.
-/
#guard_msgs(error, substring := true) in
@[datapack]
public def unregisteredBalance : Datapack.Spec := Datapack.build {ns := "balance_test"} do
  Datapack.entry "balance" readBalance.ref

@[root]
private def saved : Persistent.Root (Option (Nbt.Snapshot (Array Int32))) := Persistent.Root.init do
  let empty ← Oria.Option.none (A := Nbt.Snapshot (Array Int32))
  Persistent.persist empty

structure Item where
  name : String
  score : Int32
  deriving Nbt.Repr

public structure State where
  input : Array Int32
  output : Array Int32
  deriving Nbt.Repr

inductive Color where
  | red | green | blue
  deriving Nbt.Repr

structure Box (a : Type) where
  value : a
  deriving Nbt.Repr

structure Nested where
  item : Item
  colors : List Color
  optional : Option Int32
  deriving Nbt.Repr

structure Extended extends Item where
  enabled : Bool
  deriving Nbt.Repr

public structure NativeFields where
  counter : Int64
  samples : Nbt.Value .intArray
  deriving Nbt.Repr

inductive Event where
  | idle
  | done (value : Int32)
  deriving Nbt.Repr

example (x : Item) : Nbt.FromNbt.fromNbt (Nbt.ToNbt.toNbt x) = Except.ok x :=
  Nbt.Repr.roundTrip x

/-!
Mutable native documents belong to the invocation even when nested in ordinary data.
-/
/-- error: Mutable NBT references are invocation-local; persist an immutable snapshot. -/
#guard_msgs in
@[mcfunction]
private def rejected (v : Val (Option (Nbt.Ref State))) :
    Prog Persistent.allocGrade (Option (Nbt.Ref State)) .persistent := Persistent.persist v

@[mcfunction]
private def increment (s : Val (Nbt.Ref State)) := show Prog _ Unit from do
  let x ← Nbt.readI32 s (State.Nbt.input.at (0 : Val Int32))
  Nbt.set s (State.Nbt.input.at (0 : Val Int32)) (.i32 (x + 1))

@[mcfunction]
private def tryWrite (s : Val (Nbt.Ref State)) (i n : Val Int32) := show Prog _ Bool from do
  (Nbt.set s (State.Nbt.input.at i) (.i32 n)).isSuccess

@[mcfunction]
private def run := show Prog _ Unit from do
  let s ← Nbt.alloc (State.mk #[] #[])
  Nbt.append s State.Nbt.input (.i32 7)
  let x ← Nbt.readI32 s (State.Nbt.input.at (0 : Val Int32))
  let unchanged ← tryWrite.call s 0 x
  if unchanged then Prog.fail
  increment.call s
  Nbt.copy s State.Nbt.output s State.Nbt.input
  let copied ← (Nbt.copy s State.Nbt.output s State.Nbt.input).isSuccess
  if copied then Prog.fail
  Nbt.clear s State.Nbt.input
  let cleared ← (Nbt.clear s State.Nbt.input).isSuccess
  if cleared then Prog.fail
  let n ← Nbt.length s State.Nbt.input
  if n != 0 then Prog.fail
  Nbt.store s State.Nbt.output (.storage "typed_nbt:result") (.key "values")
  let exported ← (Nbt.store s State.Nbt.output (.storage "typed_nbt:result") (.key "values")).isSuccess
  if exported then Prog.fail
  let snapshot ← Nbt.snapshot s State.Nbt.output
  let wrapped ← Oria.Option.some snapshot
  let frozen ← Persistent.persist wrapped
  saved := frozen
  Nbt.set s (State.Nbt.output.at (0 : Val Int32)) (.i32 99)
  let old ← Nbt.numberAt (Nbt.asData snapshot) ⟨.index (0 : Oria.Std.Command.Arg.Scalar), []⟩
  if old != 8 then Prog.fail
  let nested ← Nbt.alloc (Nested.mk (Item.mk "Ada" 5) [Color.red, Color.blue] (some 3))
  Nbt.set nested (Nested.Nbt.item.then Item.Nbt.score) (.i32 41)
  Nbt.store nested Nbt.Access.root (.storage "typed_nbt:result") (.key "nested")
  let native ← Nbt.literal (nbt% [17, 23])
  let saved ← Persistent.persist native
  let number ← Nbt.numberAt saved ⟨.index (1 : Oria.Std.Command.Arg.Scalar), []⟩
  Nbt.set s (State.Nbt.output.at (0 : Val Int32)) (.i32 number)
  Nbt.store s (State.Nbt.output.at (0 : Val Int32)) (.storage "typed_nbt:result") (.key "persistentRead")
  let written ← (Nbt.set s (State.Nbt.input.at (99 : Val Int32)) (.i32 42)).isSuccess
  if written then Prog.fail
  else Nbt.store s State.Nbt.input (.storage "typed_nbt:result") (.key "empty")

@[mcfunction]
private def restore := show Prog _ Unit from do
  let stored ← saved
  match stored with
  | .none => Prog.fail
  | .some snapshot =>
    let tmp ← Nbt.alloc (#[] : Array Int32)
    Nbt.set tmp .root (.snapshot snapshot)
    Nbt.store tmp .root (.storage "typed_nbt:result") (.key "snapshot")

private structure Edits where
  dst : Array Int32 := #[8, 9]
  src : Array Int32 := #[3, 4]
  text : String := "A🙂Z"
  part : String := ""
  deriving Nbt.Repr

private def edits : Nbt.Global Edits := Nbt.Global.init "documents" (.key "edits") {}

private def wide : Nbt.Global NativeFields := Nbt.Global.init "documents" (.key "wide")
  ⟨0, nbt% [I;]⟩

public inductive Delivery where
  | item (payload : Nbt.Snapshot NativeFields)
  | absent
  deriving Oria.Object

@[mcfunction]
private def unpack (v : Val Delivery) : Prog .failure (Nbt.Snapshot NativeFields) := do
  match v with
  | .item payload => return payload
  | .absent => Prog.fail

example {r : Region} (v : Val (Nbt.Snapshot NativeFields) r) : Val (Nbt.Data (some .compound)) r := Nbt.asData v
example (v : Val (Nbt.Snapshot NativeFields)) : Std.Command.Arg.Compound := .dynamic (Nbt.asData v)
example (v : Val (Nbt.Snapshot NativeFields) .persistent) : Nbt.Query :=
  let raw : Val (Nbt.Data (some .compound)) .persistent := Nbt.asData v
  ⟨.matching (.dynamic ↑raw), []⟩
example (v : Val (Nbt.Snapshot NativeFields)) : Prog IR.Nbt.writeGrade Unit := Nbt.set wide .root (.snapshot v)
example (_v : Val (Nbt.Snapshot Item)) : True := by
  fail_if_success have : Prog IR.Nbt.writeGrade Unit := Nbt.set wide .root (.snapshot _v)
  trivial
example (_v : Val (Nbt.Data (some .compound))) : True := by
  fail_if_success have : Prog IR.Nbt.writeGrade Unit := Nbt.set wide .root (.snapshot _v)
  fail_if_success have : Prog IR.Nbt.writeGrade Unit := Nbt.set wide .root (.native _v)
  trivial

example (_byte : Val (Nbt.Data (some .byte))) : True := by
  fail_if_success have : Nbt.Source Bool := .native _byte
  trivial

@[mcfunction]
private def roundTrip := show Prog _ Unit from do
  let src ← Nbt.alloc (NativeFields.mk 9007199254740993 (nbt% [I; -2, 7]))
  let copy ← Nbt.snapshot src .root
  let packet : Val Delivery ← .item copy
  let copy ← unpack.call packet
  let exact ← Nbt.snapshot src NativeFields.Nbt.counter
  Nbt.set src NativeFields.Nbt.counter (.literal (11 : Int64))
  Nbt.set wide .root (.snapshot copy)
  let changed ← (Nbt.set wide .root (.snapshot copy)).isSuccess
  if changed then Prog.fail
  Nbt.set wide NativeFields.Nbt.counter (.literal (0 : Int64))
  Nbt.set wide NativeFields.Nbt.counter (.snapshot exact)

private structure Needle where
  owner : String
  deriving Nbt.Repr

private structure Row where
  owner : String
  values : Array Int32
  deriving Nbt.Repr

private def patternText := "Ada\"\\$(owner)"
private def rows : Nbt.Global (Array Row) := Nbt.Global.init "documents" (.key "rows")
  #[⟨patternText, #[11, 13]⟩, ⟨"other", #[17]⟩, ⟨patternText, #[19]⟩]

private def valuesOf (v : Val (Nbt.Snapshot Needle)) : Nbt.Query :=
  ⟨.matching (.dynamic (Nbt.asData v)), [.key ⟨"values"⟩, .all]⟩

@[mcfunction]
private def filters := show Prog _ Unit from do
  let needle ← Nbt.alloc (Needle.mk patternText)
  let wanted ← Nbt.snapshot needle .root
  let src ← Nbt.snapshot rows .root
  let xs ← Nbt.readAll (Nbt.asData src) (some (valuesOf wanted))
  let len ← Nbt.measure xs
  if len != 3 then Prog.fail
  let first ← Nbt.numberAt xs ⟨.index 0, []⟩
  let middle ← Nbt.numberAt xs ⟨.index 1, []⟩
  let last ← Nbt.numberAt xs ⟨.index 2, []⟩
  if first != 11 || middle != 13 || last != 19 then Prog.fail
  let multiple ← (Nbt.getAt rows .root (valuesOf wanted)).isSuccess
  if multiple then Prog.fail
  let unique ← Nbt.getAt rows .root ⟨.matching (.static (nbt% {owner: "other"})), [.key ⟨"values"⟩, .all]⟩
  if unique != 17 then Prog.fail
  (Std.Data.write (.storage "typed_nbt:foreign") (.key "rows") (Nbt.asData src)).ignore
  let count ← Nbt.length rows .root
  let path : Nbt.Query := (((Nbt.Path.key "rows").matching (.dynamic (Nbt.asData wanted))).field "values").at (.dynamic (count - 3))
  let projected ← Std.Data.readAll (.storage "typed_nbt:foreign") (some path)
  let len ← Nbt.measure projected
  let last ← Nbt.numberAt projected ⟨.index 1, []⟩
  if len != 2 || last != 19 then Prog.fail
  needle.owner := "nobody"
  let absent ← Nbt.snapshot needle .root
  let xs ← Nbt.readAll (Nbt.asData src) (some (valuesOf absent))
  let len ← Nbt.measure xs
  if len != 0 then Prog.fail
  let found ← (Nbt.readOne (Nbt.asData src) (some (valuesOf absent))).isSuccess
  if found then Prog.fail

@[mcfunction]
private def listEdits := show Prog _ Unit from do
  Nbt.prepend edits Edits.Nbt.dst (.literal (1 : Int32))
  Nbt.prependFrom edits Edits.Nbt.dst edits (Edits.Nbt.dst.at (-1 : Val Int32))
  Nbt.appendAll edits Edits.Nbt.dst edits Edits.Nbt.src
  let before ← edits.dst[1]
  if before != 1 then Prog.fail
  Nbt.remove edits Edits.Nbt.dst (0 : Val Int32)
  let after ← edits.dst[1]
  if after != 8 then Prog.fail
  Nbt.appendAll edits Edits.Nbt.dst edits Edits.Nbt.dst
  Nbt.remove edits Edits.Nbt.dst (-1 : Val Int32)
  let removed ← (Nbt.remove edits Edits.Nbt.dst (99 : Val Int32)).isSuccess
  if removed then Prog.fail
  Nbt.clear edits Edits.Nbt.src
  let appended ← (Nbt.appendAll edits Edits.Nbt.dst edits Edits.Nbt.src).isSuccess
  if appended then Prog.fail

@[mcfunction]
private def stringEdits := show Prog _ Unit from do
  let raw ← Nbt.literal (nbt% "native string")
  Nbt.set edits Edits.Nbt.part (.native raw)
  let same ← (Nbt.set edits Edits.Nbt.part (.literal "native string")).isSuccess
  if same then Prog.fail
  let source ← Nbt.alloc patternText
  let text ← Nbt.snapshot source .root
  Nbt.set edits Edits.Nbt.part (.snapshot text)
  let changed ← (Nbt.set edits Edits.Nbt.part (.literal patternText)).isSuccess
  if changed then Prog.fail
  let n ← Nbt.stringLength edits Edits.Nbt.text
  if n != 4 then Prog.fail
  Nbt.sliceString edits Edits.Nbt.part edits Edits.Nbt.text (.between 1 3)
  let unchanged ← (Nbt.sliceString edits Edits.Nbt.part edits Edits.Nbt.text (.between (-3) (-1))).isSuccess
  if unchanged then Prog.fail
  let invalid ← (Nbt.sliceString edits Edits.Nbt.part edits Edits.Nbt.text (.between 0 5)).isSuccess
  if invalid then Prog.fail
  let reverse ← (Nbt.sliceString edits Edits.Nbt.part edits Edits.Nbt.text (.between 3 1)).isSuccess
  if reverse then Prog.fail
  let malformed ← Nbt.literal (nbt% "\"trailing")
  let accepted ← (Nbt.set edits Edits.Nbt.part (.quoted [malformed])).isSuccess
  if accepted then Prog.fail

@[mcfunction]
private def ensureEdits := show Prog _ Unit from do
  let values ← Nbt.alloc (#[1, 2] : Array Int32)
  let last : Nbt.Access (Val Int32) (Array Int32) Int32 := Nbt.Access.root.at (-1)
  Nbt.ensure values last (.i32 3)
  Nbt.ensure values last (.i32 3)
  let index ← Nbt.length values Nbt.Access.root
  let outside ← (Nbt.ensure values (Nbt.Access.root.at index) (.i32 3)).isSuccess
  let changed ← (Nbt.set values last (.i32 3)).isSuccess
  if outside || changed then Prog.fail
  let lastValue ← Nbt.readI32 values last
  if lastValue != 3 then Prog.fail
  let value ← Nbt.literal (nbt% {long: 9007199254740993L, order: [1b, 2]})
  let target : Std.Command.Arg.DataTarget := .storage "typed_nbt:foreign"
  let path : Nbt.Query := .key "ensured"
  Std.Data.ensure target path value
  Std.Data.ensure target path value
  let absent ← (Std.Data.ensure target ((path.field "order").at (.dynamic index)) value).isSuccess
  if absent then Prog.fail
  let actual ← Std.Data.readOne target (some path)
  let equal ← Nbt.sameValue actual value
  let reversed ← Nbt.literal (nbt% {long: 9007199254740993L, order: [2, 1b]})
  let retagged ← Nbt.literal (nbt% {long: 9007199254740993L, order: [1, 2]})
  let sameOrder ← Nbt.sameValue actual reversed
  let sameTags ← Nbt.sameValue actual retagged
  if !equal || sameOrder || sameTags then Prog.fail

@[mcfunction]
private def compareInputs := show Prog _ Unit from do
  let input : Std.Command.Arg.DataTarget := .storage "typed_nbt:comparison"
  let left ← Std.Data.readOne input (some (.key "left"))
  let right ← Std.Data.readOne input (some (.key "right"))
  let equal ← Nbt.sameValue left right
  let result : Val Int32 ← if equal then Prog.pure 1 else Prog.pure 0
  let value ← Nbt.ofI32 result
  (Std.Data.write input (.key "equal") value).discard

private def writeMarker (target : Std.Command.Arg.Target) := show Prog _ Unit from do
  let one ← Nbt.ofI32 1
  Std.Data.ensure (.entity target) ((Nbt.Path.key "data").field "value") one

@[mcfunction]
private def ensureMarker := writeMarker (.selector (.allEntities {
  tags := [.include "oria.ensure"], sort := some .random, limit := some 1 }))

@[mcfunction]
private def ensureMatchingMarker := writeMarker (.ofString "@e[tag=oria.ensure]")

@[mcfunction]
private def rangeEdits := show Prog _ Unit from do
  let visited ← Nbt.alloc (#[] : Array Int32)
  let .some hit ← Std.findRange (-2) 4 (fun i => do
    Nbt.append visited .root (.i32 i)
    return i == 0) | Prog.fail
  let n ← Nbt.length visited .root
  let sum ← Std.foldRange 0 n (I32.lit 0) fun i acc => do
    let value ← visited[i]
    return acc * 10 + value
  if hit != 0 || n != 3 || sum != -210 then Prog.fail
  Std.forRange 3 2 fun _ => Prog.fail
  let found ← Std.anyRange 2147483646 2147483647 fun i => do
    if i != 2147483646 then Prog.fail
    return Oria.Bool.lit true
  if !found then Prog.fail

private def documentEntries : Datapack.Builder Unit := do
  Datapack.global edits
  Datapack.global wide
  Datapack.global rows
  Datapack.entry "documents/snapshot" roundTrip.ref
  Datapack.entry "documents/filters" filters.ref
  Datapack.entry "documents/list" listEdits.ref
  Datapack.entry "documents/string" stringEdits.ref
  Datapack.entry "documents/ensure" ensureEdits.ref
  Datapack.entry "documents/compare" compareInputs.ref
  Datapack.entry "documents/marker" ensureMarker.ref
  Datapack.entry "documents/matching_marker" ensureMatchingMarker.ref
  Datapack.entry "documents/range" rangeEdits.ref

@[datapack]
public def specimen : Datapack.Spec := Datapack.build {ns := "typed_nbt"} do
  Datapack.root "typed_nbt:saved" saved
  Datapack.collector "gc"
  Datapack.entry "run" run.ref
  Datapack.entry "restore" restore.ref
  documentEntries
  Fixtures.Memory.entries

@[datapack]
public def allStack : Datapack.Spec := Datapack.build {ns := "typed_nbt_stack", registerBudget := 6} do
  documentEntries
  Fixtures.Memory.entries

end Oria.Proofs.TypedNbt
