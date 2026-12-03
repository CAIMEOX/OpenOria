# Package-owned scoreboard words

Use a score table for signed 32-bit state that is read or written at a host-known
index. The table belongs to the pack, so every invocation and task in that pack
sees the same words. For a runtime index, a variable-length buffer, or an external
NBT protocol, use a [native document](nbt.md#global-native-documents).

```lean
module

public import Oria
import Oria.Datapack
meta import Oria
meta import Oria.Datapack

open Oria

private def totals := Score.table "match/totals" #v[0, 0]
private def bonus := Score.constant "bonus" 7

@[mcfunction]
private def win := show Prog _ Unit from do
  let n ← totals.read 1
  let k ← bonus.read 0
  totals.write 1 (n + k)

@[datapack]
def game : Datapack.Spec := Datapack.build {ns := "arena"} do
  Datapack.score totals
  Datapack.score bonus
  Datapack.entry "win" win.ref
```

`Score.scalar` and `Score.constant` declare one word at index zero;
`Score.table` and `Score.constants` take a Lean `Vector Int32 n`. Indices are
host `Fin n` values. For a computed host index `i`, use `⟨i, h⟩` with
`h : i < n` to select precisely that index. Lean's numeral instance for `Fin`
interprets numeric literals modulo the width. A runtime `Val Int32` belongs in
a dynamically indexed buffer. A fixed multiword scalar can assign one word per
component in a table. The managed storage API addresses individual `Int32` words;
automatic layout derivation for arbitrary Lean records is outside this interface.
For example, the two words of `totals` can also be read as an inline object:

```lean
@[value_type]
public structure Tally where
  red : Int32
  blue : Int32
  deriving Oria.Object

@[mcfunction]
private def snapshot := show Prog _ Tally from do
  let red ← totals.read 0
  let blue ← totals.read 1
  return {red := red, blue := blue}
```

| Operation | Source grade | Native behavior |
| --- | --- | --- |
| Read a constant | Pure | The initializer is available for constant folding. |
| Read a mutable word | `Eff.scoreboardRead` | One score-to-score move when a register needs the value. |
| Write a mutable word | `Eff.scoreboardWrite` | A literal set or a register-to-score move; writing the current value succeeds. |

All three operations require no execution context and may be used in a task. There is no
failure exit on an initialized table. A score operation costs one command; the
target charges a transfer to or from a spilled NBT stack word at its actual native
cost. The optimizer may forward a preceding write or drop an unused read. A
checkpoint invalidates unproven facts: an ordinary entry can modify a table
between two slices. Use [verification frames and task relies](verification.md)
to express which table another entry may change.

## Initialization and ownership

Register each reachable declaration with `Datapack.score`, including constants
that fold away. The reference and registration must agree on name, access mode
and initial vector. Duplicate logical names and compiler-reserved names are
diagnosed at build time. The physical key is (pack namespace, table name, index)
in the configured objective. The same source declaration can be registered by two
packs under different namespaces. For example, the second word above is
`#g.arena:match/totals:1` in `arena.oria`. Give each installed pack its own
compiler objective; VM registers and runtime flags also live there.

On first installation Oria seeds all words before calling user load callbacks.
A saved score manifest records the objective and the set of (name, mode, width)
triples. A matching reload retains each mutable word and restores each constant
from its current initializer. Registration order and initializer values are not
part of the saved schema. A mismatch or a missing initialized mutable word
blocks the pack's public execution until the state is repaired. The score
manifest is separate from the NBT-global manifest, so a first set of score
tables can be added alongside an existing native data protocol.

## Literal operands

A native score multiply, quotient, remainder, min or max needs a score as its
right operand. The compiler collects the signed words used in that position from
the final function bodies (including task code and macros) and seeds each
distinct word once per load. For example, `#c.-7` holds `-7`; an addition
that fits native `players add` or `remove` keeps its immediate. These operands
are independent of register budget, task workspace and named table slots.
External commands must respect compiler ownership of the objective.

The [score table fixture](../Oria/Proofs/Fixtures/ScoreTables.lean) exercises
the public declarations, a suspended task and package registration. The server
suite runs it at register budgets 128, 8 and 6 and checks an actual resource reload.
