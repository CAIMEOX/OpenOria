module

import Oria.NumberProvider
import Oria.Datapack.Version
meta import Lean.Elab.GuardMsgs
meta import Oria.NumberProvider

namespace Oria.Proofs.NumberProvider

open Oria
open Oria.NumberProvider

example : NumberProvider.version = Datapack.Version.dp121 := rfl

example : Datapack.Version.dataPackVersion NumberProvider.version = (121, 0) := rfl

section
open scoped Oria.NumberProvider.Calc

example (x y : F32) :
    (do
      let a := x + y
      let b : F32 ← a / x
      return b * b - a : Calc .float Empty String F32) =
    (Calc.Shareable.share ((x + y) / x) >>= fun b => pure (b * b - (x + y))) := rfl

example (x : Number .int Nat) (reference : Calc.Slot Bool → Ref .int) :
    let tmp : Number .int Nat := Number.reference (reference (.temp 0))
    let out : Number .int Nat := Number.reference (reference (.named true))
    Calc.run (do
      let i : Number .int Nat := Number.input 0
      let y : Number .int Nat ← x + i
      let z ← Calc.publish true (y * y)
      Calc.output false (z - y)
      return z) reference =
      (out, #[(.temp 0, x + Number.input 0), (.named true, tmp * tmp), (.named false, out - tmp)]) := by
  simp only [Calc.run_bind, Calc.run_share, Calc.run_publish, Calc.run_output, Calc.run_pure]
  rfl

end

private def score : Ref .int :=
  .named (.ofString "example:score")

private def multiplier : Ref .float :=
  .named (.ofString "example:multiplier")

private def rolls : Number .int :=
  16_777_217 + 3 * score - 1

private def speed : Number .float :=
  1.5 + multiplier / 2.0

private def scoreRange : NumberRange .int :=
  NumberRange.between score 20

#guard (ResourceId.parse "example:path/to_provider").isOk

#guard
  match ResourceId.parse "#example:not_a_holder" with
  | .error _ => true
  | .ok _ => false

#guard
  match ResourceId.parse "Example:uppercase" with
  | .error _ => true
  | .ok _ => false

example : Number .int := rolls
example : Number .float := speed

example : Number .int :=
  Number.binomial rolls 0.25

example : Number .float :=
  Number.fromInt rolls

example : Number .int :=
  Number.fromFloat speed

example : Number .int :=
  Number.abs (-rolls % 3) ^ 2

example : Number .int :=
  Number.floorDiv rolls 2 + Number.floorMod rolls 2

example : Number .int :=
  Number.average 1 [2, 3, 4]

example : Number .int :=
  min rolls 10

example : Number .float :=
  max speed 3.0

example : Number .int :=
  Number.uniform 1 6

example : Number .float :=
  Number.sqrt (Number.sin speed * Number.cos speed)

example : Number .float :=
  Number.ceil speed + Number.floor speed + Number.round speed + Number.truncate speed

example : Number .float :=
  Number.length 3 [4]

example : NumberRange .int := scoreRange

example : NumberRange .float :=
  NumberRange.exact speed

example : NumberRange .int :=
  NumberRange.atLeast score

example : NumberRange .float :=
  NumberRange.atMost speed

example : NumberRange .int :=
  NumberRange.any

#guard
  match NumberRange.toJson (NumberRange.exact (score : Number .int)) with
  | .ok encoded => encoded.compress == "\"example:score\""
  | .error _ => false

#guard
  match NumberRange.toJson scoreRange with
  | .ok encoded => encoded.compress == "{\"max\":20,\"min\":\"example:score\"}"
  | .error _ => false

#guard
  match NumberRange.toJson (NumberRange.atLeast (score : Number .int)) with
  | .ok encoded => encoded.compress == "{\"min\":\"example:score\"}"
  | .error _ => false

#guard NumberRange.references scoreRange == {
  ints := [score]
  floats := []
}

#guard
  match Number.toJson ((16_777_217 : Number .int) + 2) with
  | .ok encoded => encoded.compress ==
      "{\"inputs\":[16777217,2],\"type\":\"minecraft:add\"}"
  | .error _ => false

#guard
  match Number.toJson ((2 : Number .int) - 3) with
  | .ok encoded => encoded.compress ==
      "{\"left\":2,\"right\":3,\"type\":\"minecraft:sub\"}"
  | .error _ => false

#guard
  match Number.toJson ((2 : Number .int) ^ 3) with
  | .ok encoded => encoded.compress ==
      "{\"base\":2,\"exponent\":3,\"type\":\"minecraft:pow\"}"
  | .error _ => false

#guard
  match Number.toJson ((2.0 : Number .float) ^ (3.0 : Number .float)) with
  | .ok encoded => encoded.compress ==
      "{\"base\":2,\"exponent\":3,\"type\":\"minecraft:pow\"}"
  | .error _ => false

#guard
  match Number.toJson (-(2 : Number .int)) with
  | .ok encoded => encoded.compress ==
      "{\"input\":2,\"type\":\"minecraft:negate\"}"
  | .error _ => false

#guard
  match Number.toJson (Number.binomial 3 0.5) with
  | .ok encoded => encoded.compress ==
      "{\"n\":3,\"p\":0.5,\"type\":\"minecraft:binomial\"}"
  | .error _ => false

#guard
  match Number.toJson (Number.fromInt 3) with
  | .ok encoded => encoded.compress ==
      "{\"input\":3,\"type\":\"minecraft:from_int\"}"
  | .error _ => false

#guard
  match Number.toJson (Number.uniform (1 : Number .float) 6) with
  | .ok encoded => encoded.compress ==
      "{\"max\":6,\"min\":1,\"type\":\"minecraft:uniform\"}"
  | .error _ => false

#guard
  match Number.renderSnbt ((2 : Number .int) + 3) 120 with
  | .ok encoded => encoded == "{\"type\":\"minecraft:add\",\"inputs\":[2,3]}"
  | .error _ => false

#guard
  match Number.renderSnbt ((2 : Number .float) + 3) 120 with
  | .ok encoded => encoded == "{\"type\":\"minecraft:add\",\"inputs\":[2f,3f]}"
  | .error _ => false

#guard (Number.toNbt ((2 : Number .int) + 3)).toOption.any (fun value => value.1 == .compound)

#guard Number.references (Number.binomial score multiplier : Number .int) == {
  ints := [score]
  floats := [multiplier]
}

#guard
  match Number.toJson (Number.intConstant 2_147_483_648) with
  | .error (.intConstantOutOfRange 2_147_483_648) => true
  | _ => false

#guard
  match Number.toJson (-2_147_483_648 : Number .int) with
  | .ok encoded => encoded.compress == "-2147483648"
  | .error _ => false

#guard
  match Number.toJson <| Number.floatConstant ((1 : Float32) / 0) with
  | .error (.nonFiniteFloatConstant "Infinity") => true
  | _ => false

#guard
  match Number.toJson ((1 + 2 : Number .int) + 3),
      Number.toJson (Number.add (1 : Number .int) [2, 3]) with
  | .ok nested, .ok flat => nested.compress != flat.compress
  | _, _ => false

section ProviderCosts

private def coord (key : String) : F32 :=
  Number.storage "demo:state" ((Nbt.Path.key "points").at (-1) |>.field key)

private def axis : F32 := coord "x" + coord "y" + coord "z"

example : (axis * axis).cost.storageReads = 6 := by
  simp [axis, coord]

-- One aggregate node per operation. The shared host value expands at both sites.
#guard (axis * axis).cost == { storageReads := 6, operations := 5, depth := 4 }
#guard (axis * axis).references == {
  ints := []
  floats := ["x", "y", "z"].map fun k =>
    .storage "demo:state" ((Nbt.Path.key "points").at (-1) |>.field k) }
#guard
  let rs := (axis * axis).repetitions
  rs.size == 2 && rs[0]?.any (fun r =>
    r.operator == "add" && r.firstPath == [0] && r.occurrences == 2 && r.subtree.storageReads == 3 &&
    r.savedReads == 1 && r.savedOperations == 2)
#guard
  let tree := Number.add 0 [Number.sin (coord "x"), Number.abs axis, axis]
  tree.repetitions[0]?.any (fun r => r.firstPath == [2, 0] && r.occurrences == 2)
#guard (Number.length (3 : F32) [4]).cost.mathCalls == 1

-- Structural identity respects operand order, exact literal bits and path boundaries.
#guard ((coord "x" - coord "y") * (coord "y" - coord "x")).repetitions.isEmpty
#guard
  let x : F32 := Number.storage "demo:state" (.key "p.x")
  let y : F32 := Number.storage "demo:state" ((Nbt.Path.key "p").field "x")
  ((x + 1) * (y + 1)).repetitions.isEmpty
#guard
  let x := coord "x"
  ((x + Number.floatConstant 0) * (x + Number.floatConstant (-0.0))).repetitions.isEmpty

-- Conditional and dynamic expressions retain counts without sharing suggestions.
#guard
  let draw := Number.uniform axis 1
  let tree := draw + draw
  tree.cost.samples == 2 && tree.repetitions.isEmpty
#guard
  let read := Number.storageOr "demo:state" (.key "v") (axis * axis)
  read.cost.fallbacks == 1 && read.cost.storageReads == 7 && read.repetitions.isEmpty
#guard
  let tree := axis + axis * multiplier
  tree.cost.namedReads == 1 && tree.repetitions.isEmpty
#guard
  let expr := Number.sqrt (Number.fromInt (Number.input true)) + Number.sin (Number.floatConstant 1)
  expr.cost == {inputs := 1, constants := 1, operations := 4, mathCalls := 2, depth := 4}

open scoped Oria.NumberProvider.Calc in
#guard
  let work : Calc .float Empty String Unit := do
    let tmp : F32 ← axis
    let x ← Calc.publish "x" (tmp * tmp)
    Calc.output "x" (x + tmp)
  let (_, steps) := work.run fun
    | .temp _ => .storage "demo:state" (.key "temporary")
    | .named key => .storage "demo:state" (.key key)
  let summary := Calc.summarize steps
  summary.temporaries == 1 && summary.outputs == 2 &&
    summary.cost == { storageReads := 7, operations := 4, depth := 3 }

end ProviderCosts

section FloatPrecision

#guard
  match Number.toJson (Number.floatConstant (-0.0000001)) with
  | .ok encoded => encoded.compress == "-0.00000010000000116860974230803549289703369140625"
  | .error _ => false

#guard
  match Number.toJson (Number.floatConstant (Float32.ofBits 1)) with
  | .ok (.num number) => number == ⟨5 ^ 149, 149⟩
  | _ => false

#guard
  let zero := Number.floatConstant (-0.0)
  match zero.toJson, zero.renderSnbt 120 with
  | .ok encoded, .ok text => encoded.compress == "0" && text == "-0.0f"
  | _, _ => false

end FloatPrecision

end Oria.Proofs.NumberProvider
