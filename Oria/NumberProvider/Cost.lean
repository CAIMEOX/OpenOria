module

set_option doc.verso true
set_option doc.verso.module false
set_option linter.missingDocs true

/-!
# Number provider costs

Each occurrence in the expanded expression contributes once. A reference to a
registry entry is a leaf because the loaded definition can vary between packs.
An explicit storage fallback contributes its full subtree, even though evaluating
that subtree is conditional. These counts describe structure. The command quota,
number of random draws and elapsed time depend on the caller and the runtime.
-/

namespace Oria.NumberProvider

/-- Structural work in an expanded numeric expression or collection of expressions.
Depth starts at one for a leaf. Adding independent costs takes the maximum depth. -/
public structure Cost where
  /-- Numeric literal occurrences. -/
  constants : Nat := 0
  /-- Explicit integer input occurrences. -/
  inputs : Nat := 0
  /-- Reads of command storage, including reads with a fallback. -/
  storageReads : Nat := 0
  /-- References to other registered providers. -/
  namedReads : Nat := 0
  /-- Unary, binary and aggregate operations. A variadic aggregate counts once. -/
  operations : Nat := 0
  /-- Operations among the above that are sine, cosine, square root, length or power. -/
  mathCalls : Nat := 0
  /-- Uniform and binomial sampling sites. -/
  samples : Nat := 0
  /-- Storage reads among the above with an explicit conditional expression. -/
  fallbacks : Nat := 0
  /-- Maximum number of nodes on a root-to-leaf path. -/
  depth : Nat := 0
  deriving BEq, DecidableEq, Repr, Inhabited

namespace Cost

/-- Expanded provider nodes including literal and input leaves. -/
@[expose] public def nodes (c : Cost) : Nat :=
  c.constants + c.inputs + c.storageReads + c.namedReads + c.operations + c.samples

/-- Combine the costs of two independently evaluated trees. -/
@[expose] public def merge (a b : Cost) : Cost := {
  constants := a.constants + b.constants
  inputs := a.inputs + b.inputs
  storageReads := a.storageReads + b.storageReads
  namedReads := a.namedReads + b.namedReads
  operations := a.operations + b.operations
  mathCalls := a.mathCalls + b.mathCalls
  samples := a.samples + b.samples
  fallbacks := a.fallbacks + b.fallbacks
  depth := max a.depth b.depth }

/-- Combining independent expressions preserves the total number of occurrences. -/
@[simp] public theorem nodes_merge (a b : Cost) : (a.merge b).nodes = a.nodes + b.nodes := by
  simp only [nodes, merge]
  omega

end Cost

/-- A structurally repeated subtree within one closed provider. The estimate models
one extra temporary write and one read at each use. Sharing still requires stable
reads and equivalent numeric behavior at the materialization boundary. -/
public structure Repetition where
  /-- Native operation at the root of the repeated expression. -/
  operator : String
  /-- Zero-based child positions from the root to the first occurrence, in evaluation order. -/
  firstPath : List Nat
  /-- Number of structurally equal occurrences. -/
  occurrences : Nat
  /-- Each candidate is used at least twice. -/
  repeated : 1 < occurrences
  /-- Cost of evaluating one occurrence in isolation. -/
  subtree : Cost
  deriving BEq, Repr

namespace Repetition

/-- Operation sites removed by evaluating one copy. -/
public def savedOperations (r : Repetition) : Nat :=
  (r.occurrences - 1) * r.subtree.operations

/-- Net reduction in storage reads, accounting for the replacement reads. -/
public def savedReads (r : Repetition) : Int :=
  Int.ofNat ((r.occurrences - 1) * r.subtree.storageReads) - r.occurrences

end Repetition

end Oria.NumberProvider
