# Source program verification

Import `Oria.Verification` to reason about the same `Val` and `Prog` values used by
compilation. `observe` gives the logical meaning of a value in an abstract lexical
`Context`. `denote model context program` gives a `Std.Do.PredTrans` for the program.
It interprets the sealed structured Tree before ANF, using the same quotation as the
compiler. Source propositions never need a Tree constructor, a local serial, a VM
register, or an NBT pointer.

```lean
import Oria

open Oria Oria.Verification Std.Do

example : Triple
    (denote (Model.pure Unit) (Context.empty Unit) (Prog.pure (I32.lit 42)))
    (assertion fun _ => True)
    (returning fun v _ => v = .i32 42) :=
  spec_pure _ _ _ _ (observe_i32 _ _)
```

`Triple`, `PredTrans`, and `WPMonad` are from [Lean's standard library](https://lean-lang.org/doc/reference/latest/The--mvcgen--tactic/Predicate-Transformers/).
The adapter installs the identity WP interpretation on `Action`, the semantic monad.
`Prog g A r` has graded sequencing and a continuation taking a *staged* `Val`, so
the ordinary monadic bind specification does not apply to the builder itself.
`bind_wp` gives its source-specific rule: for every normal result of the first
program, verify the continuation in an extended lexical scope where the bound value
observes to that result. `observe_extends` carries previous observations through
that scope. For host recursion, induct on the host argument and apply this rule
without reducing the final expanded Tree. Generated constructor and projection
equations are simp rules for the builders emitted by `deriving Oria.Object`.
Import `Oria.Verification.Tactics` to use `prog_bind` and `prog_intro`. The first
applies the same bind rule and simplifies grade transports; the second carries the
listed observations into the named lexical scope (`prog_intro ctx x seen carrying [oldSeen]`).
Use `bind_normal_wp` when an intermediate loop or call has its own normal-return contract.

The denotation quantifies over all supplies fresh for the current lexical context.
The compositional rules therefore establish one specification for every such supply.
The supply and its monotonicity certificate stay in the private construction code.
The interface does not claim that arbitrary, unverified Lean functions on staged values
are parametric under syntactic renaming.

## Exits and calls

`returning` allows normal completion only; `post` also supplies a predicate for
recoverable Failure. Both observe the final state. `block_wp` and `leave_wp` consume
precisely the lexical exit for the relevant block, while `catch_wp` consumes Failure.
`ignore_wp` uses the same Unit postcondition for both normal and Failure exits. It
preserves effects performed before the exit. `I32.divide` is shared with Cont; its
positive-divisor theorem connects the native result to Euclidean division of signed
representatives, including negative dividends.

An attributed function's `f.call.denote` equation uses its `DeclRef` and passes the
logical operands to the model's call contract. `f.recipe` is a sealed compiler recipe
created from the same reification term as the compiler registration. `Model.withDefinition`
interprets it under a link environment. Install dependencies before dependent bodies.
`Model.withDefinition_closed_wp` unfolds an installed zero-argument call using the
normal source-body WP and the same compiler recipe.
Local recursive groups use the explicit recursive-call bound of `Context.empty`.
`Oria.Verification.Recursion` supplies `fix1_wp` for unary groups, including a callable
induction hypothesis preserved by lexical extension. Use an invariant indexed by
remaining entries; its zero-entry case must be impossible. This is the same finite
unfolding taken by the source interpreter, rather than an assumption of termination.
Unsupported operations and an exhausted recursion bound do not satisfy even a postcondition
that permits recoverable Failure.

## Registered storage and suspension

Import `Oria.Verification.Nbt` for the registered-global model. `Store.view` decodes a
document through its `Nbt.Repr` instance, and `Store.initialize` uses the global's actual
initializer. `selectedPath` resolves the typed operation's captured dynamic indices.
`selectedPath_then` and `selectedPath_at` reduce composite paths. `deriving Nbt.Repr`
also yields field foci with laws for the actual record decoder; `Store.viewAt_field`
and `Store.viewAt_at` obtain field and element views from a decoded owner. The write
rules establish an updated decoded record, while keeping native frames explicit.
`Store.model` uses the storage name and root path for aliasing, not the Lean schema.
It assumes a valid `Datapack.Spec`, whose registered roots are disjoint.

The model covers singular IntTag reads, list length, and set, append, clear and copy
of registered globals. A write to the same native tag value takes the Failure exit
with the original state. An invalid index also fails without committing a write.
The native model's changed-target relation is separate from `Store.replace`, which
calculates the replacement before deciding which exit applies. Frame theorems preserve
selections at distinct physical keys, different fields, or different nonnegative
indices. A negative index may alias a nonnegative one and requires normalization.
Use `denote_set`, `denote_append`, and `denote_copy` to relate source writes to those
typed addresses. `Store.satisfies_write` exposes the exact native exits; for an existing
IntTag, `setI32_ignore_wp` combines both exits into a single read-back result and a
`Store.Frames` guarantee. The existing typed view rules out a silently ignored invalid index.
The model is for typed, finite native documents rather than arbitrary entity paths,
fan-out queries, foreign tag conversions, or raw malformed game state.

At `checkpoint` or `yield`, `Store.model rely` admits precisely the state pairs in
`rely`. Build a relation from `Store.Preserves` and any invariants on shared fields;
for example, an IntTag can change value while retaining its tag. `checkpoint_view_wp`
transports all predicates on a view that the relation preserves. Treat this relation
as a rely condition: the compiler's task slot and `#phase` protocol
exclude competing verified users of task-owned scratch by convention. Raw Minecraft
commands can still edit storage between slices. An external input or key must be
snapshotted to protected scratch before relying on its contents after a checkpoint.

## Proof boundary

Theorems characterize the source Tree under the stated model, with a finite local
recursion bound. Native command, world, and call contracts supplied by users are
assumptions about that environment. The interface does not yet prove whole-program
semantic preservation from Tree to Cont, from Cont to DP121, or of the coroutine
scheduler. Cont independently uses the same signed-word division, object-type
telescope, normal/Failure distinction, and state-effect interface.
