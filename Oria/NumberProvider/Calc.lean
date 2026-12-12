module

public import Oria.NumberProvider.Core

set_option doc.verso true
set_option doc.verso.module false
set_option linter.missingDocs true

/-!
# Sharing number providers

A provider is an expression tree. Encoding a reused expression repeats its subtree,
which can also repeat random draws. `Number.encode` handles individual trees.
`Calc` records the ordered assignments needed to evaluate a subtree once and use its
reference in subsequent trees. The consumer supplies the reference mapping and
executes the assignments in order.

Use `open scoped Oria.NumberProvider.Calc` to enable `let x : F32 ← expression` for a shared
float. For polymorphic functions such as `max`, the annotation can go on the expression
itself, as in `let x ← (max a b : F32)`. Ordinary `let x := expression` builds an inline
expression. Subcalculations compose with Lean's monadic bind.
-/

namespace Oria.NumberProvider

/-- A destination in an ordered calculation. The consumer maps each slot to a distinct
location in the target's storage. -/
public inductive Calc.Slot (key : Type) where
  /-- A temporary identified by the zero-based position of its assignment. -/
  | temp (index : Nat)
  /-- A caller-selected output, which can be written more than once. -/
  | named (name : key)
  deriving DecidableEq, Repr

/-- Host construction of assignments in one numeric domain with input carrier {name}`v`
and output names of type {name}`key`. The result may contain references to assigned slots. -/
@[expose] public def Calc (d : Domain) (v key : Type) :=
  ReaderT (Calc.Slot key → Ref d) (StateM (Array (Calc.Slot key × Number d v)))
  deriving Monad

namespace Calc

variable {d : Domain} {v key α β : Type}

/-- Record a write to a named output. -/
public def output (name : key) (value : Number d v) : Calc d v key Unit :=
  fun _ => modify (·.push (.named name, value))

/-- Record a named output and return a reference for subsequent expressions.
Reading that reference observes the latest assignment to the name. -/
public def publish (name : key) (value : Number d v) : Calc d v key (Number d v) :=
  fun reference => do
    output name value reference
    return Number.reference (reference (.named name))

/-- Describe how to materialize a provider or a record of providers.
A composite instance shares the components in their evaluation order. -/
public class Shareable (d : Domain) (v key α : Type) where
  /-- Record assignments and return the corresponding references. -/
  share : α → Calc d v key α

public instance : Shareable d v key (Number d v) where
  share value := fun reference steps =>
    let slot := Slot.temp steps.size
    (Number.reference (reference slot), steps.push (slot, value))

/-- Enable typed binds of shareable values within the calculation scope. -/
public scoped instance [Shareable d v key α] : Coe α (Calc d v key α) :=
  ⟨Shareable.share⟩

/-- Build the result and assignments in execution order. The consumer uses {name}`reference`
for reads of each destination and must keep the corresponding values live while reading them.
The optional initial assignments establish the starting position for temporaries.

This calculation squares a single sample. The consumer must evaluate the assignment
before using its reference in the result.

```lean
open Oria.NumberProvider
open scoped Oria.NumberProvider.Calc

example (reference : Calc.Slot String → Ref .float) :=
  let square : Calc .float Empty String F32 := do
    let sample : F32 ← Number.uniform (0 : F32) 1
    return sample * sample
  square.run reference
```
-/
public def run (body : Calc d v key α) (reference : Slot key → Ref d)
    (steps : Array (Slot key × Number d v) := #[]) : α × Array (Slot key × Number d v) :=
  (body reference).run steps

/-- Static work recorded by a calculation. A temporary is an explicit materialization
and a named write updates a caller-selected output. -/
public structure Summary where
  /-- Assignments to automatically allocated temporary slots. -/
  temporaries : Nat := 0
  /-- Named writes, counting repeated updates individually. -/
  outputs : Nat := 0
  /-- Expanded work across the recorded right-hand sides. -/
  cost : Cost := {}
  deriving Repr

/-- Summarize the ordered assignments returned by {name}`run`. Only recorded assignments
contribute. The result of a calculation can be an arbitrary Lean value. The consumer
accounts for any additional uses of that value.

```lean
open Oria.NumberProvider
open scoped Oria.NumberProvider.Calc

example (x y : F32) (read : Calc.Slot String → Ref .float) :=
  let work : Calc .float Empty String Unit := do
    let product : F32 ← x * y
    Calc.output "total" (product + product)
  Calc.summarize (work.run read).2
```
-/
public def summarize (steps : Array (Slot key × Number d v)) : Summary :=
  steps.foldl (init := {}) fun summary (slot, value) =>
    let next := { summary with cost := summary.cost.merge value.cost }
    match slot with
    | .temp _ => { next with temporaries := next.temporaries + 1 }
    | .named _ => { next with outputs := next.outputs + 1 }

/-- Every assignment contributes exactly once to the two write counts. -/
public theorem summarize_writes (steps : Array (Slot key × Number d v)) :
    (summarize steps).temporaries + (summarize steps).outputs = steps.size := private_decl% (by
  unfold summarize
  refine Array.foldl_induction (fun n (s : Summary) => s.temporaries + s.outputs = n) rfl ?_
  intro i s h
  cases e : steps[i] with
  | mk slot value => cases slot <;> simp only <;> omega)

/-- A pure result preserves all preceding assignments. -/
public theorem run_pure (value : α) (reference : Slot key → Ref d)
    (steps : Array (Slot key × Number d v)) :
    run (pure value) reference steps = (value, steps) :=
  private_decl% (by rfl)

/-- A named write appends its expression to the current assignments. -/
public theorem run_output (name : key) (value : Number d v) (reference : Slot key → Ref d)
    (steps : Array (Slot key × Number d v)) :
    run (output name value) reference steps = ((), steps.push (.named name, value)) :=
  private_decl% (by rfl)

/-- Publishing a value makes a read of the named slot available immediately. -/
public theorem run_publish (name : key) (value : Number d v) (reference : Slot key → Ref d)
    (steps : Array (Slot key × Number d v)) :
    run (publish name value) reference steps =
      (Number.reference (reference (.named name)), steps.push (.named name, value)) :=
  private_decl% (by rfl)

/-- A scalar bind appends exactly one assignment and returns a read of that slot. -/
public theorem run_share (value : Number d v) (reference : Slot key → Ref d)
    (steps : Array (Slot key × Number d v)) :
    run (Shareable.share value) reference steps =
      (Number.reference (reference (.temp steps.size)), steps.push (.temp steps.size, value)) :=
  private_decl% (by rfl)

/-- A continuation appends its assignments after the first computation. -/
public theorem run_bind (body : Calc d v key α) (next : α → Calc d v key β)
    (reference : Slot key → Ref d) (steps : Array (Slot key × Number d v)) :
    run (body >>= next) reference steps =
      let (result, written) := run body reference steps
      run (next result) reference written :=
  private_decl% (by rfl)

end Calc

end Oria.NumberProvider
