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
positive-divisor theorems connect the native quotient and remainder to Euclidean division of signed
representatives. `I32.mod` and the object `%` take Failure on a zero divisor. The remainder has
the divisor's sign when nonzero. `I32.min` and `I32.max` are total signed-word expressions.

An attributed function exports `f.recipe`, `f.defined`, and `f.call.denote`.
The first two associate its typed reference with the same source body used by the
compiler; the last equation transports the caller's observed operands.
`Model.withDefinition_wp` unfolds a call on any `Args Value` telescope. Each
`bodyWP_param` introduces a staged argument and its observation in the callee's
scope; `bodyWP_result` returns to the ordinary source WP. Records and variants use
their logical `Value` just as scalar words do. A nullary call can also use
`Model.withDefinition_closed_wp`.

A named cycle can introduce a later callee with `mcfunction_signature decideFlag : Val Bool → Prog .pure Int32`.
Earlier functions may use `decideFlag.call`. A public declaration is the default;
`private mcfunction_signature` reserves module-local helpers and can mention private
types. Complete the name with matching visibility in the same module. Fulfillment
checks the full Lean type, including region guarantees, and supplies the recipe for
linking. For a region-polymorphic definition, apply `bodyWP_region` to specialize its
implicit region telescope at `.any`, then use the ordinary parameter and result rules.

Use `Model.withDefinitions recipes depth localDepth` when several bodies call each
other. Every call to a group member spends one level of `depth`; calls outside the
group use the base model. `Defines.head` and `MemberOf.skip` establish exact
membership under first-name lookup. `withDefinitions_succ_wp` opens one body;
`withDefinitions_induction` proves contracts indexed by member and remaining depth.

The bound in `Context.empty` is the number of entries available to each local recursive
group along a call path. `fix_wp` covers a full argument telescope; `fix1_wp`,
`fix2_wp` and `fix3_wp` expose arguments and their observations individually.
A comma-separated `let rec` quotes mutually visible functions and lexical captures.
Use `letRec_wp` with one `RecContract` per member. Its step gets the contracts of
*all* siblings at the preceding depth, usable after lexical extension; its entry gets
the entire family at the original depth. A successful total-correctness proof
excludes all zero-depth entries. The [checked examples](../Oria/Proofs/Verification.lean)
exercise argument rotation, calls with records and variants, and siblings of different arities.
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
transports all predicates on a view that the relation preserves. `#phase` excludes
reentrant Oria entry during a slice. Across a checkpoint the rely condition has to
account for other live tasks, ordinary entries, and raw Minecraft commands that
can write shared storage. Snapshot an external input into the task's local values
or protect it with an ownership condition before relying on it across suspension.

## Registered entry invariants

`Oria.Verification.EntryPoints` generates source proof obligations from a closed
`Datapack.Spec`. The following pack has one public entry.

```lean
import Oria
import Oria.Datapack
import Oria.Verification.EntryPoints
meta import Oria
meta import Oria.Datapack

open Oria Oria.Verification Oria.Verification.Datapack

@[mcfunction] private def keep : Prog .pure Unit := Prog.pure Val.unit
private def game := Oria.Datapack.build {ns := "example"} do
  Oria.Datapack.entry "keep" keep.ref
private def plan := entry_plan% game

example (I : Nat → Prop) : plan.Preserves (Model.pure Nat) I := by
  entry_cases
  case entry_keep_0 => intros; simpa [keep, boundary, post]
```

`entry_plan%` reads the same spec as the exporter. It checks the ordered public role,
path, declaration identity and grade against `Spec.registrations`. Two aliases of
one function get two positions. Load hooks, tick hooks and task bodies each get a
goal. A closed plan checks the inventory equality with `rfl` or Lean's finite
`native_decide` reflection. Supply `entry_plan% game covering (by ...)` to use a
separate equality proof. A verification module using native reflection imports
the pack for meta evaluation as well. To open a private application hook from
another module, use `import all` for the application module defining that hook.

Each obligation uses the definition witness emitted by `@[mcfunction]` and the
source predicate transformer. Its postcondition requires the same Lean predicate
on both normal and recoverable Failure states. Named callees use the chosen model.
Install their recipes or supply contracts for their calls. Unavailable operations
in the default model have a false precondition. The initial state has a separate
establishment obligation. A reload hook runs against retained data.
`Plan.PreservesWhere` selects a group by role or public path, and `Plan.combine`
requires its exact complement. `Plan.sequence_preserves` covers any finite sequence
of registered logical invocations, including calls following a failed entry.

For tasks, use `Store.model (atSuspension invariant rely)` before linking callees.
`suspension_conditions` requires the invariant at the park, an available resumption,
and the continuation's postcondition for **every** state allowed by the original
rely. `Stable.interleaving` lifts a one-step peer preservation proof to zero or
more steps. Source WPs cover explicit checkpoint/yield operations and the contracts
of resumable callees. Compiler-inserted parking at call boundaries, launch and
cancellation, GC, reload housekeeping and external commands require separate
runtime or environment contracts.

The [checked pack](../Oria/Proofs/DatapackVerification.lean) exercises aliases,
both hook kinds, a write followed by Failure, a task, and empty registration tables.
The [verification API](../Oria/Verification/Datapack.lean) gives the composition
and suspension theorems.

## Managed score tables

Import `Oria.Verification.Score`. A successful pack load establishes a total
mutable word at each registered score address. In this initialized-state model
`s.score table i` denotes the signed value at the table name and bounded index;
`s.words table` is its host array view. The name and index determine aliasing.
For a host natural `j`, pass `⟨j, hj⟩ : Fin n` when the proof must refer to that
exact position. Lean's numeric literals at type `Fin n` are interpreted modulo `n`.
`Store.initializeTable` describes first-load seeding of a mutable table. A reload
with the same schema retains the existing words. Constant reads always denote
the word selected from the current declaration's initializer, even in a custom
world model. These source rules assume the pack retains ownership of its internal
objective: an administrator or raw command that resets managed cells can invalidate
the initialized-state assumption. Give external commands their own objectives.

`readScore_wp` preserves the state. `writeScore_wp` puts the observed source word
in exactly one cell and returns Unit, including when that word was already present.
`words_setScore_self` expresses the result as a host array update. Different
indices and differently named tables keep their words. The NBT documents and the
client world are separate store components: a score write preserves every NBT view,
and a native NBT write's `Store.Frames.scores` equality preserves every score.

Use `Store.PreservesScores owned` as a conjunct of a checkpoint rely relation.
The predicate selects physical cells, so a task can own a single index or an entire
table. `checkpoint_score_wp` transports a protected word; `PreservesScores.words_eq`
transports an owned array. The rely must allow at least one resume and the surrounding
world must respect the ownership policy. The [checked examples](../Oria/Proofs/ScoreVerification.lean)
combine same-value assignment, NBT framing and a write/checkpoint/read sequence.

## Proof boundary

Theorems characterize the source Tree under the stated model, with a finite local
recursion bound. Native command, world, and call contracts supplied by users are
assumptions about that environment. The interface does not yet prove whole-program
semantic preservation from Tree to Cont, from Cont to DP121, or of the coroutine
scheduler. Cont independently uses the same signed-word division, object-type
telescope, normal/Failure distinction, and state-effect interface.
