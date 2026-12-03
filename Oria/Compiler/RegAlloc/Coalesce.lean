module

public import Oria.Compiler.RegAlloc.Location
import Std.Data.HashMap.Basic

set_option doc.verso true
set_option linter.missingDocs true

namespace Oria.RegAlloc.Coalesce

/-- A word is stable within its Machine block across extension of the instruction prefix. -/
public abbrev Word := Nat × Nat

/-- A transport preference refers to a local word or a callee's committed ordinary register. -/
public inductive Peer where
  | word (v : Word)
  | abi (reg : Nat)
  deriving BEq, DecidableEq, Repr

/-- One move is eliminated when the destination matches any source. Two-address
commutative operations therefore earn one saving, whichever operand they reuse. -/
public structure Edge where
  dst : Word
  src : List Peer
  weight : Nat
  deriving Repr

/-- Frozen interference and call-clobber information for one block. Each word's masks
describe the calls over which it is live, in the ordinary register namespace. -/
public structure Block where
  ranges : Array (Option Range)
  across : Array (List Nat)

/-- Current ordinary register of every block-local word; stack and dead words have no color. -/
public abbrev Colors := Array (Array (Option Nat))

private def color (cs : Colors) : Peer → Option Nat
  | .abi r => some r
  | .word (b, v) => cs[b]?.bind (fun row => row[v]?.join)

private def nodes (e : Edge) : List Word :=
  (e.dst :: e.src.filterMap (fun | .word v => some v | .abi _ => none)).eraseDups

private def moves (cs : Colors) (edges : List Edge) : Nat :=
  edges.foldl (init := 0) fun n e => match color cs (.word e.dst) with
    | none => n
    | some r => if e.src.any (fun p => color cs p == some r) then n else n + e.weight

private def saves (b : Block) (v r : Nat) : Nat :=
  (b.across[v]?.getD []).countP (fun mask => mask.testBit r)

private structure Graph where
  blocks : Array Block
  byWord : Std.HashMap Word (List Edge) := {}
  byBlock : Array (List Edge)

private def graph (bs : Array Block) (es : List Edge) : Graph := Id.run do
  let mut g : Graph := ⟨bs, {}, Array.replicate bs.size []⟩
  for e in es do
    let vs := nodes e
    for v in vs do g := {g with byWord := g.byWord.insert v (e :: g.byWord.getD v [])}
    for b in (vs.map Prod.fst).eraseDups do g := {g with byBlock := g.byBlock.modify b (e :: ·)}
  return g

private instance (a b : Range) : Decidable (a.overlaps b) := inferInstanceAs (Decidable (a.start < b.stop ∧ b.start < a.stop))

-- A conflicting preference exchanges the two colors throughout the block. The
-- exchange is a bijection; a single recoloring is allowed only past disjoint lifetimes.
private def tryColor (g : Graph) (cs : Colors) (v : Word) (r : Nat) : Colors := Id.run do
  let (b,i) := v
  let some block := g.blocks[b]? | return cs
  let some row := cs[b]? | return cs
  let some old := row[i]?.join | return cs
  if old == r then return cs
  let some live := block.ranges[i]?.join | return cs
  let mut blocked := false
  for j in [:row.size] do
    if row[j]?.join == some r && (block.ranges[j]?.join).any (fun other => decide (live.overlaps other)) then
      blocked := true
      break
  let (next, before, after, edges) := if blocked then Id.run do
      let mut next := row
      let mut before := 0
      let mut after := 0
      for j in [:row.size] do
        if let some c := row[j]?.join then
          if c == r || c == old then
            let dest := if c == r then old else r
            next := next.set! j (some dest)
            before := before + saves block j c
            after := after + saves block j dest
      return (next, before, after, g.byBlock[b]?.getD [])
    else (row.set! i (some r), saves block i old, saves block i r, g.byWord.getD v [])
  if after > before then return cs
  let proposed := cs.set! b next
  return if after < before || moves proposed edges < moves cs edges then proposed else cs

/-- Improve a feasible coloring in weight order. Each accepted change strictly
decreases the lexicographic pair of static caller saves and weighted moves.
Spilled words stay in their original slots. A fixed pass bound caps compile time. -/
public def refine (bs : Array Block) (edges : List Edge) (seed : Colors) : Colors := Id.run do
  let es := edges.mergeSort (fun a b => a.weight ≥ b.weight)
  let g := graph bs es
  let mut current := seed
  for _ in [:3] do
    let previous := current
    for e in es do
      if let some dst := color current (.word e.dst) then
        unless e.src.any (fun s => color current s == some dst) do
          for s in e.src do
            if let some src := color current s then
              current := tryColor g current e.dst src
              if color current (.word e.dst) == some src then break
              if let .word w := s then
                if let some now := color current (.word e.dst) then current := tryColor g current w now
              if color current (.word e.dst) == color current s then break
    if current == previous then break
  return current

end Oria.RegAlloc.Coalesce
