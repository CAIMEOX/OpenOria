# Cooperative multitasking

**Implementation complete.** A datapack can run several distinct task definitions
across the same game ticks. The default is one slot. With `taskSlots := 2` in
`Datapack.build`, a player can start B several ticks after A, see B finish first,
and let A continue from its saved state. [Cooperative task API](tasks.md)

## Submission and wakeup

`/function demo:a` reports whether the runtime accepted the submission. The task
body starts on the next game tick in the server command context and returns Unit.
Each registered **definition** can own one live instance. Two public paths for the
same definition share its launcher and cancellation rights. A duplicate submission
or a full pool returns native failure before changing any slot. In this example
the server quota admits both tasks.

| Game tick | Event | Live instances after the event |
| --- | --- | --- |
| 10 | A player runs `/function demo:a`. The launcher reserves a slot and schedules the driver for tick 11. | 1 · A |
| 11–13 | The driver resumes A on each tick. A parks with more work to do. | 1 · A |
| 14 | The player runs `/function demo:b`. B gets a free slot. A keeps its scheduled turn. | 2 · A, B |
| 15–17 | Each due instance gets one slice per tick. | 2 · A, B |
| 18 | B completes and releases its slot. The driver schedules the next tick for A. | 1 · A |
| 22 | A completes. The driver returns idle. | 0 |

The first submission to an empty pool issues `schedule function … 1t replace`.
Later submissions leave the pending wake in place. At wakeup the driver takes the
pack's `#phase`, visits the due slots once in ascending slot order, then schedules
one more wake if any slot is occupied. It releases `#phase` before returning.
Ordinary entries and public launches can run between callbacks. The live count
includes queued, running and parked instances. [DP121 schedule instruction](../Oria/IR/DP121/Pretty.lean)

A launch during tick 14 behaves the same whether it arrives before or after
that tick's callback. The launcher stamps its slot with the current game tick. The driver counts and
visits only occupied slots whose stamps differ from that tick. Before running a
slice it updates the stamp. Both paths query `gametime` in the overworld.
The native result wraps modulo 2,147,483,647. Testing equality across adjacent
ticks also works at wraparound. [Time operations](../Oria/Std/Time.lean) · [Pinned server](../minecraft-26.3.lock.json)

## Asymmetric coroutine control

The driver resumes a particular instance. That instance yields back to the driver,
which chooses the next instance. This is **asymmetric coroutine** control with the
scheduler as the resumer. If A calls a helper that yields, A's whole logical call
stack parks. Resuming A continues inside the helper. Returning from the helper
then continues its caller. Oria represents these suspended calls with explicit
frames and return labels. [Resumable calls](tasks.md#execution-and-context) · [Revisiting Coroutines, §3.1](https://www.inf.puc-rio.br/~roberto/docs/MCC15-04.pdf#page=8)

Here A and B both intend to increment the same persistent `Ref Int32`. Both are
due at tick `t`, and the callback has enough command quota for both slices.

```mermaid
sequenceDiagram
    participant S as Scheduler
    participant A as Task A
    participant B as Task B
    participant H as Shared Ref r

    Note over S,H: Tick t. The cell contains 0.
    S->>+A: Resume A
    A->>H: Read r
    H-->>A: a = 0
    A-->>-S: Yield with a and the continuation saved
    S->>+B: Resume B
    B->>H: Read r
    H-->>B: b = 0
    B-->>-S: Yield with b and the continuation saved
    S->>S: Schedule one wake for the next tick

    Note over S,H: Tick t+1. Both tasks are due.
    S->>+A: Resume at A's continuation
    A->>H: Write a + 1, giving 1
    A-->>-S: Complete
    S->>+B: Resume at B's continuation
    B->>H: Write b + 1, giving 1
    B-->>-S: Complete
```

B resumes with its saved local `b = 0` even though A has written 1. Both tasks
therefore store **1**. Put the read,
increment and write in one bounded synchronous helper, with the yield outside
the call, and the same two completed increments produce **2**.

## The shared heap

| Owner | State and lifetime |
| --- | --- |
| Task instance | Temporary arena, allocation cursor, stack and spills, saved live registers, continuation PC and return words. They belong to this invocation until it completes, fails or is cancelled. |
| Running slice | The physical register bank, scratch scores and current fuel. The driver restores the selected instance before entering its continuation. |
| Datapack and world | The persistent heap, its named roots and mutable `Ref` cells. Global native NBT and scoreboard cells are also shared and have their own storage identities. |

An arena pointer such as `-1` is relative to its instance. A persistent pointer
identifies the same heap cell from either task. Two different roots can reach one
mutable `Ref`, and `persist` preserves that cell's identity. To analyze a conflict,
identify the cell, NBT path or scoreboard address that each task reads or writes.
The grade records which kinds of effects a computation may perform. Field and
address identities establish which updates can interfere. [Regions and Ref identity](persistent-memory.md#roots-and-regions)

Reason sequentially about a slice with respect to other Oria tasks. At each
possible park, allow the shared state to change. `Task.yield` always parks.
At `Task.checkpoint`, a resumable function entry or a resumable call's return
continuation, the task can park if its fuel falls short of the next region's cost.
For B to carry a fact `P(b, H)` across that boundary,
prove `P(b, H) ∧ relyB(H, H′) → P(b, H′)`. The relation must cover zero or more
allowed steps by peers, ordinary entries and external game logic. If their writes
leave B's data alone, its fact carries over directly. Shared writers must each
preserve the invariant B relies on. For long updates, compute in the private
arena, then recheck the shared inputs and publish within one synchronous helper.
[Checkpoint reasoning](verification.md#registered-storage-and-suspension)

Oria already supplies `Model.resume`, `checkpoint_wp` and `yield_wp`. The concrete
`Store.model` interprets managed scores and supported native NBT operations. A
source proof of the `Ref` example needs heap semantics for `Ref.get` and `Ref.set`.
Connecting such a proof to the emitted scheduler also requires accounting for the
implicit call-entry and return boundaries. [Source rules](../Oria/Verification.lean) · [Store interpreter](../Oria/Verification/Storage.lean)

## Implementation

- The pool capacity is the smaller of the configured `taskSlots` and the number
  of distinct registered Machine members. Submission selects the first free slot.
  The Lean slot model uses a `Vector` of optional jobs and an optional running
  index. It proves owner uniqueness, preservation of peer slots, and the occupancy
  changes used by the live-count score. [Settings](../Oria/Datapack/Spec.lean) · [Slot model](../Oria/Runtime/Tasks.lean)
- Each slot owns a statically addressed NBT subtree such as
  `demo:runtime tasks.slots.s0`. Stack, arena, macro arguments and promotion scratch
  resolve through that base. Slot 0's specialized functions, including its allocator
  and macros, live under `demo:zz_oria/task/slot/0/` with the default private directory.
  The compiler computes suspension,
  allocation, continuation labels and return destinations once. Target sharing
  interns identical helpers. [Calling context](../Oria/Compiler/Lower/DP121/Calling.lean) · [Target assembly](../Oria/Compiler/Lower/DP121/Program.lean)
- The coroutine emitter saves live registers, the PC and the heap cursor on park.
  A terminal exit reports completion or Failure to the driver. The driver keeps
  the phase through the round, records the outcome and releases the selected
  workspace. Cancellation uses the same owner check and slot release. Effects
  already published to shared state remain visible. [Coroutine emitter](../Oria/Compiler/Lower/DP121/Task.lean) · [Scheduler](../Oria/Compiler/Lower/DP121/Scheduler.lean)
- GC requires `phase = idle ∧ liveCount = 0`. A parked task can retain the only
  reference to an object after another task replaces a root. Before user load hooks
  run, the new pack releases the previous workspaces and clears the pool's live
  count, including when the new layout has one slot or the last task registration
  was removed. Persistent roots follow their existing initialization rules. A wake
  that finds an empty pool returns immediately. [Collector guard](../Oria/Compiler/Lower/DP121/Phase.lean)
- A pool exposes `#task.live` and per-owner `#task.status.N`, `#task.slices.N` and
  `#task.parks.N` in the VM objective. The owner number follows the first
  registration of each distinct definition. Find the numbers, minimum quota and
  limiting regions in the datapack report. An effective capacity of one uses
  the direct callback and its original diagnostic scores. [Datapack report](../Oria/Datapack/Report.lean) · [Single-slot diagnostics](tasks.md#generated-runtime-and-verification)

### Command quota for a round

Let `Q = min(sliceBudget, minecraft:max_command_sequence_length)`. Reserve a
driver bound `D(K)` for entry, scanning, quota checks, the next wake and exit.
Include the bounded cost of retiring slots that fail the quota check. When
`Q ≥ D(K)` and `n > 0` slots are due at round entry, give each the same share
`q = ⌊(Q − D(K)) / n⌋`. Fix those shares for the round. With zero due slots,
schedule the next tick only if a slot is still occupied.

For each owner `i`, its minimum share is `Mᵢ = B + Uᵢ + Rᵢ`. The common
bootstrap bound `B` covers restoration and dispatch in every slot. The bounds
`Uᵢ` and `Rᵢ` cover the owner's reachable work regions and parking routines across
the slot variants. Terminal paths are included in the region and driver costs.
A slice starts with `fuel = q − B − Rᵢ` and precharges each admitted region.
A conservative compile-time minimum for a full round is `D(K) + K × maxᵢ Mᵢ`.
If the server lowers its limit and a due task's share falls below its minimum,
the driver records budget-error status and releases that slot. Other due tasks
whose shares suffice can still run. For `Q < D(K)`, the driver uses an error-only
path that retires the due slots and schedules any younger ones. The report
includes a quota sufficient to run that path.
As in the single-slot ABI, Minecraft must admit the error path for cleanup to finish.

The [quota proofs](../Oria/Proofs/TaskBudget.lean) compose the slice bound with
`D(K) + n × q ≤ Q` for the whole scheduled callback. When each due task has
`q ≥ Mᵢ`, every one gets a slice and a forced yield resumes on the next game tick.
Native command quota and wall time are separate measurements.
[Existing cost model](tasks.md#fuel-and-cost-bounds)

## Acceptance

The public DSL fixtures passed the artifact checks and the Minecraft Java 26.3
GameTests (datapack format 121) with the default register budget and with all
ordinary words spilled to the stack (`registerBudget := 6`).

| Case | Observable result |
| --- | --- |
| Staggered submission | The observed live counts are `0 → 1 → 2 → 1 → 0`. Submitting B before or after A's already-due wake gives B its first slice on the following tick. A runs on schedule. |
| Admission and ownership | A duplicate alias, a third distinct owner in a full pool, and cancellation by an inactive owner return native failure with both original jobs intact. Cancelling A through its alias permits a replacement while B keeps progressing. |
| Private storage | A and B retain their first arena objects across a yield and an ordinary `clobber` call. Each task reads back its own payload (11 or 29) and allocates a second object at the next address. |
| Calls and failure | Running `start` with input 3 alongside `signal` produces `#answer = 873`, `#effects = 40`, `#pair = 21` and `#signals = 1`. A caught Failure resumes its handler. An unhandled Failure retires that definition and its peer reaches completion. |
| Shared writes and GC | The split increments in the diagram produce 1. The synchronous increments produce 2. After A exits, GC still fails while B retains a persistent reference. After B exits, GC succeeds and both private workspaces have been released. |
| Cancellation and reload | A cancelled slot can be reused immediately. Reloading with two parked tasks releases both stacks and arenas and resets the live count. Replacing the pool with one task or zero tasks, and removing a parked direct task, preserves the shared Ref. |
| Quota | Both tasks progress at the reported full-round minimum. A configured budget one below it produces a diagnostic naming the limiting region. Lowering the server limit below a task's minimum share, with enough quota for cleanup, produces one budget error and releases its slot. The server log stays free of command-chain truncation. |
| Generated artifacts | The pool has one wake target and distinct slot addresses. Packs named `task_pool`, `task_pool.task` and `task_pool.task.s0` own separate functions and workspaces. The fixtures also check the direct callback, synchronous entries and the size of both layouts. |

Run `lake exe task-artifact-test` for generated output,
`scripts/rps-test --tasks` for the tick trace and outcomes, and
`scripts/rps-test --merge-sort` for the resident NBT arena regression.
[DSL fixtures](../Oria/Proofs/Fixtures/Tasks.lean) · [Artifact checks](../tests/TaskArtifact.lean) · [Pool GameTests](../integration/rps/TaskPoolAcceptance.java)
