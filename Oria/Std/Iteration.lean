module

public import Oria.Language.Builder

set_option doc.verso true
set_option doc.verso.module false
set_option linter.missingDocs true

/-!
# Runtime iteration

Lean supplies the callback when constructing the program. The generated recursive loop
uses signed I32 bounds and runs in Minecraft. The task variants place a checkpoint at
the start of each iteration.
-/

namespace Oria.Std

/--
Thread an object accumulator through the signed half-open range `[first, stop)` in
ascending order. An empty range returns the initial value. The callback runs once per
index, retaining its context requirements, failure exit, and result region.

```lean
open Oria
example (first stop : Val Int32) :=
  Oria.Std.foldRange first stop (I32.lit 0) fun i total => Prog.pure (total + i)
```
-/
public def foldRange {g : Grade} {A : Type} {a : ObjTy} {r : Region} [Object A a]
    (first stop : Val Int32) (initial : Val A r)
    (step : Val Int32 → Val A r → Prog g A r) : Prog g A r :=
  let loop : Val Int32 → Val A r → Prog g A r :=
    Prog.fix fun next i acc =>
      Prog.castGrade (Grade.seq_pure g) <|
        Prog.branch (I32.lt i stop)
          (Prog.castGrade (Grade.seq_idem g) ((step i acc).bind (next (i + 1))))
          (Prog.pure acc)
  loop first initial

/-- Run the body in ascending order over the signed half-open range `[first, stop)`.
An empty range performs no effects. Failure exits at the iteration that raised it. -/
public def forRange {g : Grade}
    (first stop : Val Int32) (body : Val Int32 → Prog g Unit) : Prog g Unit :=
  foldRange first stop Val.unit fun i _ => body i

private def searchRange {g : Grade} {A : Type} {a : ObjTy} [Object A a]
    (first stop : Val Int32) (test : Val Int32 → Prog g Bool)
    (miss : Prog .pure A) (hit : Val Int32 → Prog .pure A) : Prog g A :=
  let loop : Val Int32 → Prog g A :=
    Prog.fix fun next i =>
      let visit := Prog.castGrade (Grade.seq_idem g) ((test i).bind fun found =>
        Prog.castGrade (Grade.pure_join g) <| Prog.branch found (hit i) (next (i + 1)))
      Prog.castGrade (Grade.seq_pure g) <| Prog.branch (I32.lt i stop) visit miss
  loop first

/-- Search the signed half-open range `[first, stop)` in ascending order. Return the
first index whose predicate yields true, or none if none match. Failure propagates. -/
public def findRange {g : Grade}
    (first stop : Val Int32) (test : Val Int32 → Prog g Bool) : Prog g (Option Int32) :=
  searchRange first stop test Oria.Option.none Oria.Option.some

/-- Test a signed half-open range in ascending order and stop at the first true result.
An empty range returns false. Failure propagates. -/
public def anyRange {g : Grade}
    (first stop : Val Int32) (test : Val Int32 → Prog g Bool) : Prog g Bool :=
  searchRange first stop test (Prog.pure (Bool.lit false)) fun _ => Prog.pure (Bool.lit true)

end Oria.Std

namespace Oria.Task

/-- Fold a signed half-open range with a checkpoint before each callback.
The accumulator is retained across task slices. -/
public def foldRange {g : Grade} {A : Type} {a : ObjTy} {r : Region} [Object A a]
    (first stop : Val Int32) (initial : Val A r)
    (step : Val Int32 → Val A r → Prog g A r) : Prog (Grade.suspension.seq g) A r :=
  Oria.Std.foldRange first stop initial fun i acc => checkpoint.bind fun _ => step i acc

/-- Visit each index of a signed half-open range with a checkpoint before the body. -/
public def forRange {g : Grade} (first stop : Val Int32)
    (body : Val Int32 → Prog g Unit) : Prog (Grade.suspension.seq g) Unit :=
  foldRange first stop Val.unit fun i _ => body i

/-- Search a signed half-open range with a checkpoint before each predicate evaluation. -/
public def findRange {g : Grade} (first stop : Val Int32)
    (test : Val Int32 → Prog g Bool) : Prog (Grade.suspension.seq g) (Option Int32) :=
  Oria.Std.findRange first stop fun i => checkpoint.bind fun _ => test i

/-- Test a signed half-open range with a checkpoint before each predicate evaluation.
Stop when the predicate first yields true. -/
public def anyRange {g : Grade} (first stop : Val Int32)
    (test : Val Int32 → Prog g Bool) : Prog (Grade.suspension.seq g) Bool :=
  Oria.Std.anyRange first stop fun i => checkpoint.bind fun _ => test i

end Oria.Task
