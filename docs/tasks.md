# Cooperative tasks

Tasks execute one logical computation across game ticks. `Task.checkpoint` permits parking
when the current slice lacks fuel. `Task.yield` always continues on the next game tick.
Both operations contribute `Eff.suspend`; Failure recovery preserves that effect.

```lean
module

import Oria
import Oria.Datapack
meta import Oria
meta import Oria.Datapack

open Oria Oria.Datapack

@[mcfunction]
def work : Prog Grade.suspension Unit := do
  Task.yield
  return Val.unit

@[datapack]
def game : Spec := build { ns := "demo", sliceBudget := 20000 } do
  task "work" work.ref
```

`function demo:work` submits the task and returns submission success. A busy task slot causes
native failure without replacing the current job. `function demo:work/cancel` cancels that
entry's active job and releases its workspace. Each datapack has one task slot. Its logical
result is Unit; the computation can publish results to scores or named persistent roots.
Several public paths can name the same task definition and share its launcher and cancellation ownership.

## Execution and context

A task starts on the next game tick under the server's command context. Its requirement row
must be supplied by `Req.server`. `Execute.forEach` requires a synchronous body; it cannot
contain suspension. The current cost model diagnoses Execute traversal as an unknown bound.

Resumable function entries, explicit checkpoints, and continuations after resumable calls
are safe boundaries. Ordinary operations complete before crossing a boundary. Calls without
actual suspension retain the synchronous calling convention. For a resumable callee,
the compiler collects its surviving call sites and, if it is also a task entry, its
top-level completion. A single destination is a direct return. With multiple
destinations, the call site appends a frame containing its return label; submission
uses label zero for completion. The callee reads this label before popping its frame.
Small sets use direct comparisons and larger sets use a balanced tree for that callee.
The landing imports demanded results, including the failure bit, and restores its
caller's saved words. A non-tail recursive call has a distinct frame; an optimized
self-tail backedge retains the current activation and its return destination.

The task workspace uses `<namespace>.task:runtime`. It contains an invocation arena and an
explicit stack. That arena belongs to the entire logical task and stays resident while parked.
The compiler owns this generated namespace and its private function identities.
Ordinary entries use `<namespace>:runtime`. Register words live across parking and the arena
allocation cursor are saved before scheduling and restored before continuation. Existing spill
words and caller frames remain in place. A suspended computation never repeats earlier effects.

Ordinary entries, task slices, collectors, and initialization share the `#phase` execution
protocol. A running slice excludes reentrant public calls. A parked task releases that
execution phase, allowing ordinary entries to run with their separate arena. Its task slot
remains live, so collection still waits for completion or cancellation. Cancellation checks
the shared phase before releasing the retained task workspace.

Persistent objects retain the datapack's ordinary persistent storage identity. Collection
entries fail while a task is active, preserving objects referenced only by the suspended task.
Completion, unhandled Failure, and cancellation release the task workspace. Pack initialization
resets the slot and workspace. This protocol covers continuation within the running server.

Other game logic can change shared state between slices. A local snapshot read before a
checkpoint remains that snapshot after resuming; it is not a new read. Keep a read/modify/write
operation in a synchronous helper when it must finish within one tick.

## Fuel and cost bounds

The compiler retains the entry and parking function of each yield-free region as typed
references. Sharing, tail-path layout and macro argument reuse optimize their bodies before
[metering](../Oria/Compiler/Lower/DP121/Metering.lean) inserts the admission checks. A jump
back to the same entry starts another region. A cycle without a checkpoint or an unknown
native operation reachable within a region produces `unboundedTaskRegion`.

The DP121 bound counts function entries, conditions, stores and the executed native commands,
including those in macro bodies. A plain return changes the Minecraft frame; `return run`
charges its continuation. Sequential costs add and a returning conditional takes the more
expensive path. This is a worst-case quota for a region; a particular input can exit early.

A native declaration costs one unit by default. This counts the command executor on
Minecraft Java 26.3; selector cardinality, packets and CPU time are separate measures.
A library author sets `cost := none` for an executor that can call open-world functions
or whose maximum same-callback quota is unknown. An explicit larger numeric bound is a
library contract. Captures, macro entry, argument preparation and generated helpers
are priced separately from the executor.

The [native cost inventory](task-command-costs.md) lists the complete standard catalog.
For example, tellraw, bossbar queries and random draws can be used in tasks. An
advancement reward can run a function supplied by another datapack. Storage-only
`Data.modify` selects a bounded declaration; arbitrary block and entity writes have an
open target. A cost diagnostic traces source dependencies from a registered public task
to the priced region, then shows the exact target functions traversed within that region.
A budget diagnostic prints the exact bootstrap, largest work, and largest parking
charges together with their target functions. Their sum is the minimum admissible budget.

Let Q be the smaller of `sliceBudget` and the server's
`minecraft:max_command_sequence_length`, B the bootstrap bound, and R the maximum parking bound.
The callback begins with `fuel = Q - B - R`. A region of bound U runs only when `fuel >= U` and
precharges U. Otherwise the runtime saves state, schedules its single private callback with
`1t replace`, and returns. The compiler and callback check that `Q >= B + R + max U`; insufficient
quota completes with the budget-error status instead of repeatedly parking the same region.
Submission and error cleanup have small startup costs that the server quota must also admit.
The task fuel covers its scheduled callback; it does not reserve commands in an external caller.

The invariant is `actualRemaining >= fuel + R`. [TaskBudget](../Oria/Proofs/TaskBudget.lean)
proves the reservation steps and composes the bounds for an entire callback.
The physical cost model is checked against Minecraft 26.3 by native acceptance tests;
semantic preservation of the complete coroutine lowering is not yet proved.

## Generated runtime and verification

An ordinary entry whose closed call graph has no suspension generates the synchronous program.
It adds no task state, wakeup, budget gates, or task workspace. Explicit background registration
retains asynchronous submission even for a body that fits in one region.

The VM objective exposes diagnostic scores `#task.phase` (0 idle, 1 queued, 2 running),
`#task.status` (0 reset, 1 active, 2 completed, 3 failed, 4 insufficient budget, 5 cancelled),
`#task.slices`, and `#task.parks`. After a callback, `#task.credit - #task.fuel` is the
sum of its admitted region charges, excluding bootstrap and parking reserves. These scores
belong to the compiler's reserved runtime.
`#phase` records exclusive execution: 0 idle, 1 ordinary entry, 2 task slice, 3 collection,
and 4 initialization.

`scripts/rps-test --tasks` runs the register and all-spill variants with server limits of
200 and 240 respectively. It checks non-tail recursion, tail backedges, multiword returns,
saved caller values, arena references,
ordinary-entry interference, exact effect counts, Failure recovery, busy submission, collection
exclusion, atomic background entries, and a server quota that cannot admit a region.
It also checks completion and failure for a function used both as a task root and
at two distinct call sites, cancellation ownership, and submission after cancellation.

[NBT merge sort](merge-sort.md) exercises typed native operations over two arena lists;
`scripts/rps-test --merge-sort` verifies full sorted outputs and task lifecycle.

References: [Rust's coroutine transformation](https://doc.rust-lang.org/nightly/nightly-rustc/rustc_mir_transform/coroutine/index.html)
and [Cooperative Task Management Without Manual Stack Management](https://www.usenix.org/conference/2002-usenix-annual-technical-conference/cooperative-task-management-without-manual-stack).
