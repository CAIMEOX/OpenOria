# Register allocation and the call stack

Location allocation runs on Machine's word-level CFG. Demand, liveness, and allocation
results are analysis metadata consumed by DP121 lowering.

## Budget

```lean
Datapack.build { ns := "demo", registerBudget := 128 } do
  entry "run" run.ref
```

A budget \(B\ge6\) reserves four scratch registers and two result registers, leaving
\(B-6\) ordinary value registers. Budget 6 uses stack locations for all ordinary values.
The default is 128; larger budgets are allowed. Minecraft imposes no hardware limit at 128.

Ordinary registers use `#rN`, scratch registers `#s0` through `#s3`, and results
`#ret0` and `#ret1`. Dedicated heap/runtime state is outside this pool. [Literal operands and package-owned
words](score-storage.md) also have disjoint names and consume no allocation slots.

## Demand and liveness

[Demand](../Oria/Compiler/Analysis/Demand.lean) propagates component demand across blocks
and calls using the shared operand rules in
[Analysis.Machine](../Oria/Compiler/Analysis/Machine.lean).
For target-parameter demand \(D\) and edge arguments \(\bar a\):

\[
\mathsf{EdgeUse}(D,\bar a)=\bigcup_{j\in D}\mathsf{FV}(a_j).
\]

This substitution maps target positions to the source scope.
For an instruction producing \(m\) fresh words:

\[
\begin{aligned}
D_i&=\mathsf{take}_m(L_{\mathrm{after}}),\\
C_i&=\mathsf{drop}_m(L_{\mathrm{after}}),\\
L_{\mathrm{before}}&=C_i\cup\mathsf{Uses}(op_i,D_i).
\end{aligned}
\]

\(C_i\) records the old values live across the instruction.
After demand reaches its fixed point,
[Liveness](../Oria/Compiler/Analysis/Liveness.lean) freezes inputs, outputs, across masks,
and the callee at each position.

The stable block-local number is \(n-1-i\) for scoped variable \(i\).
Input reads and result definitions occur at events \(2i+1\) and \(2i+2\).
Half-open intervals end after the final read, allowing an output to reuse an input's
location when that input dies.

## Allocation

Machine blocks access their own parameters and earlier results; edges transport cross-block
values. [LinearScan](../Oria/Compiler/RegAlloc/LinearScan.lean) allocates each block separately,
reuses expired registers, and spills the interval ending farthest away when necessary.
Spilled intervals receive reusable stack slots. Function-local space is the maximum
needed by any block. The algorithm follows
[Poletto and Sarkar](https://web.cs.ucla.edu/~palsberg/course/cs132/linearscan.pdf).

Immediate literals retain their direct form. Dead components have no location.
Call-graph SCCs determine callee-first preferences. Recursive components use a frozen
summary while final clobbers are recomputed from completed placements.
See [interprocedural allocation](interprocedural-allocation.md).

The allocator records word transports while block operands and callee parameter
telescopes are available. Linear scan uses these facts and call-clobber masks to seed
a feasible coloring. A [function-wide coalescer](../Oria/Compiler/RegAlloc/Coalesce.lean)
then processes weighted preferences against the *current* coloring:

| Move | Weight |
|---|---:|
| Edge back to the function entry or to the same block | 24 |
| Self-call argument to its entry parameter | 16 |
| Other edge within a cyclic CFG component | 12 |
| Ordinary CFG edge or handoff to a callee's entry register | 4 |
| Two-address operation | 2 |

For addition, multiplication, minimum and maximum, either source earns the single
two-address saving. Subtraction and quotient/remainder favor their left operand.
Each accepted change strictly decreases (static saves, weighted remaining moves)
in lexicographic order. A free color can be assigned directly; when overlapping
intervals use that color, the allocator can exchange the two colors throughout
the block. A sweep sees all earlier accepted changes, including changes on a backedge.
Three sweeps bound compile time. Spilled words and the number of local slots stay
fixed during coalescing; the all-stack configuration skips coloring. Each changed
block must independently pass the same interval certificate as linear scan.
Final call saves and transitive clobbers are then recomputed from the completed plan.

[Check](../Oria/Compiler/RegAlloc/Check.lean) verifies that every live interval has a home
and overlapping intervals do not share one. Its soundness theorem produces the placement
proposition. Fin indices bound registers and slots.
This certificate assumes the supplied intervals are sound.

## Reading a profile against a server measurement

With Minecraft Java 26.3/DP121, the following measurements compare the same source
programs before and after global coloring and return forwarding. Static counts are
for the playable pack. The RSA workload uses the 256-bit teaching implementation,
seed 1, and a 48,000-command slice cap. LinkTiles replays the same 10×10 board;
its foreground tick loop is not a cooperative task.

| Pack / registers | Static commands | Measured native quota | Slices or game ticks |
|---|---:|---:|---:|
| RSA / 128 | 24,822 → 24,681 | keygen 22,621,890 → 22,405,282 | 546 → 542 slices |
| RSA / 6 | 40,459 → 40,459 | keygen 62,646,849 → 62,646,849 | 1,458 → 1,458 slices |
| LinkTiles / 128 | 4,654 → 4,483 | replay 88,102 → 87,153 | 75 → 75 ticks |
| LinkTiles / 6 | 6,888 → 6,881 | replay 187,028 → 187,028 | 75 → 75 ticks |

The RSA register pack's command count and content bytes decreased (2,039,555 →
2,030,409) while its function count rose from 1,551 to 1,555. Its largest source
by emitted lines was `Prime.probable` (7,147 → 7,140), whereas its largest task
region belonged to `Keygen.generate` (1,154 → 1,121). With the 55-unit wake cost
and 21-unit parking reserve, the minimum budget fell from 1,230 to 1,197.
LinkTiles' largest source was `Index.erase` (486 → 480 lines with registers);
measured pair deletion fell from 2,211 to 2,172 units or from 3,531 to 3,527
with spilling. These are workload measurements; the interval certificate concerns
correctness for every accepted assignment. See [generating profiles](lake-datapacks.md#compile-time-profiles).

## Calls and frames

A callee's demanded entry-parameter homes determine its internal parameter ABI.
Overflow arguments use its local stack slots.
The first two demanded return components use result registers; wider Machine results use
frame result slots. Callers import only the components they need.

For call \(c\) to \(g\), with transitive ordinary-register use \(W_g\):

\[
\mathsf{Saved}(c)=
\mathsf{RegLoc}(C_c)\cap
\bigl(\mathsf{ArgRegs}(g)\cup W_g\bigr).
\]

Parameter preparation is included because it can overwrite caller values.
Caller values already on the stack need no additional register save.

A data frame has the shape:

```text
{locals: [...], saved: [...], result: [...]}
```

The call sequence is:

1. Append the callee's complete frame literal with one native `data modify … append value`
   when a frame is needed, and save caller registers.
2. Write stack parameters, then schedule parallel register-parameter moves.
3. Invoke the callee.
4. Restore caller registers, import results, and pop the frame.

A running callee uses `stack[-1].locals[i]`. During framed handoff, caller locals use
`stack[-2].locals[i]`; a frameless call keeps the current frame.
These offsets are static and require no addressing macro.
Blocks and macro helpers within one activation do not create separate language frames.

Minecraft function/return supplies control return. The NBT stack stores data.
Entries, callbacks, and root initializers use the same data-call convention.

Resumable task calls save live caller words in the caller frame and publish demanded
results in the task workspace. A callee with multiple return destinations also receives
a `return` field in its own frame literal. A unique destination is compiled directly.
Parking copies only live register homes; existing spills
remain in their frame. Resume restores those words before entering the continuation.
Register placement and liveness use the same Machine analyses as synchronous calls.
See [cooperative tasks](tasks.md) for the tick-to-tick protocol.

## Parallel transfers and location reuse

[Transfer](../Oria/Compiler/Lower/DP121/Transfer.lean) schedules a cycle of *k* score
locations as *k − 1* native `><` operations. A two-score cycle is a single exchange.
A cycle containing a storage location uses one temporary. The symbolic certificate
checks the final value at every location other than the temporary for arbitrary input
stores. The general parallel-move construction follows
[Rideau, Serpette, and Leroy](https://xavierleroy.org/publi/parallel-move.pdf).

Register moves use scoreboard operations; register/stack moves use store/get; stack copies
use NBT set-from. Arithmetic reads any operand that an output will overwrite before publishing
the result. Division uses the allocated quotient register directly when available and retains
a register divisor in place. If initializing the quotient would overwrite its divisor, the
divisor is copied first. Success is published after the native division reads its operands;
stack results use scratch registers. Signed floor rounding and zero failure are native.

Commands freeze dynamic inputs in the macro compound before result publication.
Native selection helpers share these prepared fields across their internal commands.
Helpers that read ordinary input homes until return capture into reserved scratch
registers, then move the demanded channels to their allocated result locations.
Heap construction writes an isolated draft; projection freezes the source address before
writing reused result locations.

## Arena lifetime and acceptance

Internal calls share an invocation arena. An outer normal return releases the arena and
stack; object returns remain valid within the invocation. Persistent GC runs through a
separate maintenance entry after that return and scans named roots.
See [persistent memory](persistent-memory.md).

A task's arena and data stack belong to its entire logical invocation, including parked
intervals. Ordinary entries use a separate arena and stack. The collector rejects calls
while the task slot is active, preserving persistent objects held only by task locals.

Each entry's allocation and scratch requirements include its transitive callees and Execute
bodies. An entry initializes an arena or stack only when this summary requires it. Execute's
capture frame and an ordinary callee's spill frame are selected independently; dynamic
Execute arguments address the current frame when there is no capture frame.

Calling a public wrapper from an active invocation can reset that invocation's storage.
Command libraries must respect the compiler's reserved objective, storage, and function
identities.

Interface proofs cover numbering, placement validation, register-role separation, and
parallel moves. The validation strategy is related to
[translation validation for register allocation](https://xavierleroy.org/publi/validation-regalloc.pdf).
Full liveness soundness and Machine-to-DP121 frame simulation have not been proved.

`scripts/quality` checks the contracts and final emitted files.
`scripts/gametest` exercises overflow arguments, caller saves, long/shared-callee chains,
24-argument calls, retained locals, recursion, failure behavior, persistent memory, and
invocation cleanup. Budgets 128, 8, and 6 provide ordinary, two-register, and all-stack
acceptance configurations. These are behavior tests, not performance measurements.
