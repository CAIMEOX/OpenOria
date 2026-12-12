module

public import Oria.Compiler.Analysis.Liveness
public import Oria.Compiler.RegAlloc.LinearScan
public import Oria.Diagnostic
import Oria.IR.Machine.Transform
import Oria.Compiler.RegAlloc.Coalesce
import Lean.Util.SCC

namespace Oria.RegAlloc

open Oria.IR Oria.IR.Machine

public structure BlockPlan (registers : Nat) (scope : Nat) where
  info : Analysis.Liveness.Block scope
  assignment : Assignment registers info.ranges
  saved : Array (Array (Fin registers))

public structure FunctionPlan {source : Oria.Program.ClosedProgram}
    (program : Machine.Program source)
    (demand : Analysis.Demand.Info program)
    (registers : Nat)
    (i : Fin (Machine.signatures program.table source).length) where
  blocks : Data.IndexedVector (fun b =>
    BlockPlan registers ((program.definitionAt i).layout.get b))
  slots : Nat
  resultOverflow : Nat
  returns : Vector (Option (Loc 2 resultOverflow))
    ((Machine.signatures program.table source).get i).result
  clobbers : BitVec registers

public structure Plan {source : Oria.Program.ClosedProgram}
    (program : Machine.Program source) (registers : Nat) where
  demand : Analysis.Demand.Info program
  functions : Data.IndexedVector (fun i => FunctionPlan program demand registers i)

private def resultDemanded {result : Nat} (demand : BitVec result) : List (Fin result) :=
  (List.finRange result).filter (fun i => demand.getLsb i)

private def rankBefore {result : Nat} (demand : BitVec result) (i : Fin result) : Nat :=
  (List.finRange result).filter (fun j =>
    j.val < i.val && demand.getLsb j) |>.length

private def returnHome (overflow rank : Nat) : Option (Loc 2 overflow) :=
  if h : rank < 2 then
    some (.reg ⟨rank, h⟩)
  else
    let slot := rank - 2
    if h : slot < overflow then some (.stack ⟨slot, h⟩) else none

private def returnVector {result : Nat} (demand : BitVec result) :
    Sigma (fun overflow => Vector (Option (Loc 2 overflow)) result) :=
  let demanded := resultDemanded demand
  let overflow := demanded.length - 2
  ⟨overflow, Vector.ofFn fun i =>
    if demand.getLsb i then returnHome overflow (rankBefore demand i) else none⟩

private def blockSlots
    {registers : Nat} {layout : List Nat}
    (blocks : Data.IndexedVector (fun b => BlockPlan registers (layout.get b))) : Nat :=
  (List.finRange layout.length).foldl
    (fun slots b => max slots (blocks.get b).assignment.slots) 0

private def blockPlanWith {source : Oria.Program.ClosedProgram}
    (program : Machine.Program source)
    (demand : Analysis.Demand.Info program)
    (registers : Nat)
    (i : Fin (Machine.signatures program.table source).length)
    (cost : Nat → Fin registers → Nat)
    (b : Fin (program.definitionAt i).layout.length) :
    Except Diagnostic (BlockPlan registers ((program.definitionAt i).layout.get b)) := do
  let info := Analysis.Liveness.analyzeBlock program demand i b
  let some assignment := RegAlloc.allocate registers info.ranges cost
    | let position : Fin source.members.size :=
        ⟨i.val, by simpa [Machine.signatures] using i.isLt⟩
      throw (.invalidRegisterAllocation source.members[position].source)
  pure { info, assignment, saved := #[] }

private def baseFunctionWith {source : Oria.Program.ClosedProgram}
    (program : Machine.Program source)
    (demand : Analysis.Demand.Info program)
    (registers : Nat)
    (i : Fin (Machine.signatures program.table source).length)
    (cost : (b : Fin (program.definitionAt i).layout.length) →
      Nat → Fin registers → Nat) :
    Except Diagnostic (FunctionPlan program demand registers i) := do
  let blocks ← Data.IndexedVector.ofFnM
    (fun b => blockPlanWith program demand registers i (cost b) b)
  let result := Analysis.Demand.functionInfo program demand i |>.result
  let ⟨overflow, returns⟩ := returnVector result
  pure {
    blocks := blocks
    slots := blockSlots blocks
    resultOverflow := overflow
    returns := returns
    clobbers := 0
  }

private def baseFunction {source : Oria.Program.ClosedProgram}
    (program : Machine.Program source)
    (demand : Analysis.Demand.Info program)
    (registers : Nat)
    (i : Fin (Machine.signatures program.table source).length) :
    Except Diagnostic (FunctionPlan program demand registers i) := do
  baseFunctionWith program demand registers i (fun _ _ _ => 0)

private def baseFunctions {source : Oria.Program.ClosedProgram}
    (program : Machine.Program source)
    (demand : Analysis.Demand.Info program)
    (registers : Nat) :
    Except Diagnostic (Data.IndexedVector (fun i =>
      FunctionPlan program demand registers i)) :=
  Data.IndexedVector.ofFnM (fun i => baseFunction program demand registers i)

private def registerBit (registers : Nat) (register : Fin registers) : BitVec registers :=
  BitVec.ofNat registers (1 <<< register.val)

private def homeMask
    {size registers slots : Nat}
    (homes : Vector (Option (Loc registers slots)) size) : BitVec registers :=
  (List.finRange size).foldl (fun mask i =>
    match homes.get i with
    | some (.reg register) => mask ||| registerBit registers register
    | _ => mask) 0

private def blockMask {registers scope : Nat}
    (block : BlockPlan registers scope) : BitVec registers :=
  homeMask block.assignment.homes

private def parametersMask
    {registers scope : Nat} (block : BlockPlan registers scope) : BitVec registers :=
  (List.finRange scope).foldl (fun mask i =>
    if block.info.parameters.getLsb i then
      let stable := scope - 1 - i.val
      match block.assignment.homes.toArray[stable]? with
      | some (some (.reg register)) => mask ||| registerBit registers register
      | _ => mask
    else mask) 0

private def allBlockMask {source : Oria.Program.ClosedProgram} {program : Machine.Program source}
    {registers : Nat} {i : Fin (Machine.signatures program.table source).length}
    (demand : Analysis.Demand.Info program)
    (base : FunctionPlan program demand registers i) : BitVec registers :=
  (List.finRange (program.definitionAt i).layout.length).foldl
    (fun mask b => mask ||| blockMask (base.blocks.get b)) 0

private def entryMask {source : Oria.Program.ClosedProgram} {registers : Nat}
    (program : Machine.Program source)
    (demand : Analysis.Demand.Info program)
    (baseFunctions : Data.IndexedVector (fun i => FunctionPlan program demand registers i))
    (callee : Nat) : BitVec registers :=
  if h : callee < (Machine.signatures program.table source).length then
    let target : Fin (Machine.signatures program.table source).length := ⟨callee, h⟩
    let defn := program.definitionAt target
    parametersMask (baseFunctions.get target |>.blocks.get defn.entry.index)
  else
    0

private def callMask {source : Oria.Program.ClosedProgram} {registers : Nat}
    (program : Machine.Program source)
    (demand : Analysis.Demand.Info program)
    (baseFunctions : Data.IndexedVector (fun i => FunctionPlan program demand registers i))
    (known : Array (BitVec registers))
    (point : Analysis.Liveness.Point) : BitVec registers :=
  match point.callee with
  | none => 0
  | some callee => (known[callee]?).getD 0 ||| entryMask program demand baseFunctions callee

private def functionClobber {source : Oria.Program.ClosedProgram} {registers : Nat}
    (program : Machine.Program source)
    (demand : Analysis.Demand.Info program)
    (baseFunctions : Data.IndexedVector (fun i => FunctionPlan program demand registers i))
    (known : Array (BitVec registers))
    (i : Fin (Machine.signatures program.table source).length) : BitVec registers :=
  let base := baseFunctions.get i
  let bodyMask := (List.finRange (program.definitionAt i).layout.length).foldl
    (fun mask b =>
      (base.blocks.get b).info.points.foldl
        (fun mask point => mask ||| callMask program demand baseFunctions known point) mask) 0
  allBlockMask demand base ||| bodyMask

private def clobbers {source : Oria.Program.ClosedProgram} {registers : Nat}
    (program : Machine.Program source)
    (demand : Analysis.Demand.Info program)
    (baseFunctions : Data.IndexedVector (fun i => FunctionPlan program demand registers i)) :
    Array (BitVec registers) := Id.run do
  let count := (Machine.signatures program.table source).length
  let mut values : Array (BitVec registers) := Array.replicate count 0
  let mut changed := true
  while changed do
    changed := false
    for i in List.finRange count do
      let next := functionClobber program demand baseFunctions values i
      if next != (values[i.val]?).getD 0 then
        values := values.set! i.val next
        changed := true
  return values

-- Materialize edge operands once while their typed Machine telescopes are available.
-- Initial interval coloring and refinement share this single set of transport facts.
private def copyGraph {source : Oria.Program.ClosedProgram} {k : Nat}
    (p : Machine.Program source) (demand : Analysis.Demand.Info p)
    (bases : Data.IndexedVector (fun i => FunctionPlan p demand k i))
    (i : Fin (signatures p.table source).length) : List Coalesce.Edge × Array (List (Nat × Fin k)) := Id.run do
  let d := p.definitionAt i
  let blocks := List.finRange d.layout.length
  let seed := bases.get i
  let home (b : Fin d.layout.length) (id : Nat) : Option (Fin k) := do
    let some (.reg r) ← (seed.blocks.get b).assignment.homes.toArray[id]? | none
    return r
  let outgoing := Array.ofFn fun b : Fin d.layout.length =>
    let ⟨_, exit⟩ := (d.blocks.get b).exit
    let (_, es) := (exit.traverse Atom.var (fun edge => do modify (edge :: ·); pure edge) : StateM _ _).run []
    es.map fun e => (e.target.index, (List.finRange e.arity).filterMap fun j =>
      match e.values[j] with
      | .var v => some (Analysis.Machine.number v, e.arity-1-j.val)
      | .lit _ => none)
  let mut component := Array.replicate d.layout.length 0
  for (group, id) in (Lean.SCC.scc blocks (fun b => (outgoing[b.val]?.getD []).map Prod.fst)).zipIdx do
    for b in group do component := component.set! b.val id
  let mut edges : List Coalesce.Edge := []
  let mut hints : Array (List (Nat × Fin k)) := Array.replicate d.layout.length []
  for b in blocks do
    for (dst, words) in outgoing[b.val]?.getD [] do
      let weight := if dst == d.entry.index || dst == b then 24
        else if component[b.val]? == component[dst.val]? then 12 else 4
      for (fromId, toId) in words do
        edges := ⟨(dst.val,toId), [.word (b.val,fromId)], weight⟩ :: edges
        if let some r := home dst toId then hints := hints.modify b.val ((fromId,r) :: ·)
        if let some r := home b fromId then hints := hints.modify dst.val ((toId,r) :: ·)
    let (es, hs) := (d.blocks.get b).foldOps (fun {n m} (es, hs) op => Id.run do
      let peer (arg : Machine.Atom n) := match arg with
        | .var v => some (Coalesce.Peer.word (b.val, Analysis.Machine.number v))
        | .lit _ => none
      let arithmetic (pos : Nat) (left : Machine.Atom n) (other : List (Machine.Atom n)) :=
        let id := n+m-1-pos
        let hs := match left with
          | .var v => (home b (Analysis.Machine.number v)).elim hs (fun r => (id,r) :: hs)
          | .lit _ => hs
        let inputs := (left :: other).filterMap peer
        (if inputs.isEmpty then es else (⟨(b.val,id), inputs, 2⟩ : Coalesce.Edge) :: es, hs)
      let call {sig : Machine.Signature} (f : Scope.Var Unit (signatures p.table source) sig)
          (args : Vector (Machine.Atom n) sig.args) := Id.run do
        let mut result := es
        let entry := (p.definitionAt f.index).entry.index
        for j in List.finRange sig.args do
          if let .var v := args[j] then
            let dst := sig.args-1-j.val
            let word := (b.val, Analysis.Machine.number v)
            if f.index == i then result := ⟨word, [.word (d.entry.index.val,dst)], 16⟩ :: result
            else if let some (some (.reg r)) := (bases.get f.index |>.blocks.get entry).assignment.homes.toArray[dst]? then
              result := ⟨word, [.abi r.val], 4⟩ :: result
        return (result, hs)
      match (dependent := true) op with
      | .binary .add l r | .binary .mul l r | .binary .min l r | .binary .max l r => return arithmetic 0 l [r]
      | .binary .sub l _ => return arithmetic 0 l []
      | .divRem _ l _ => return arithmetic 1 l []
      | .call f args => return call f args
      | .execute _ _ f args => return call f args
      | _ => return (es,hs)) (edges, hints[b.val]?.getD [])
    edges := es
    hints := hints.set! b.val hs
  return (edges.reverse,hints)

private def checkedColors {k : Nat} {ranges : Array (Option Range)} (base : Assignment k ranges)
    (row : Array (Option Nat)) : Option (Assignment k ranges) := do
  let homes ← Vector.ofFnM fun i => do
    match base.homes.get i with
    | some (.reg _) =>
      let color ← row[i.val]?.join
      if h : color < k then pure (some (.reg ⟨color, h⟩)) else none
    | other => pure other
  if h : validate ranges base.slots homes = true then
    some ⟨base.slots, homes, valid_of_validate ranges base.slots homes h⟩
  else none

private def globalFunction {source : Oria.Program.ClosedProgram} {k : Nat}
    (p : Machine.Program source) (demand : Analysis.Demand.Info p)
    (bases : Data.IndexedVector (fun i => FunctionPlan p demand k i)) (known : Array (BitVec k))
    (i : Fin (signatures p.table source).length) : Except Diagnostic (FunctionPlan p demand k i) := do
  let initial := bases.get i
  if k == 0 then return initial
  let d := p.definitionAt i
  let (edges, affinities) := copyGraph p demand bases i
  let inputs := Array.ofFn fun b : Fin d.layout.length =>
    let block := initial.blocks.get b
    let calls := block.info.points.toList.filterMap fun point =>
      if point.callee.isSome then some (point, (callMask p demand bases known point).toNat) else none
    let across := block.info.ranges.mapIdx fun id _ =>
      calls.filterMap fun (point, mask) => if point.acrossValue id then some mask else none
    (⟨block.info.ranges, across⟩ : Coalesce.Block)
  let blocks : Data.IndexedVector (fun b : Fin d.layout.length => BlockPlan k (d.layout.get b)) ← Data.IndexedVector.ofFnM fun b => do
    let block := initial.blocks.get b
    let hints := affinities[b.val]?.getD []
    let preferred := hints.foldl (fun (hs : Array (List (Fin k))) (v,r) => hs.modify v (r :: ·))
      (Array.replicate block.info.ranges.size [])
    let masks := (inputs[b.val]?.map Coalesce.Block.across).getD #[]
    let scale := hints.length + 1
    let cost (id : Nat) (r : Fin k) :=
      let saves := (masks[id]?.getD []).countP (fun m => m.testBit r.val)
      saves * scale + (preferred[id]?.getD []).countP (· != r)
    let some assignment := allocate k block.info.ranges cost
      | throw (.invalidRegisterAllocation source.members[memberPosition p.table source i].source)
    return {block with assignment}
  let seed := Array.ofFn fun b : Fin d.layout.length =>
    (blocks.get b).assignment.homes.toArray.map fun
      | some (.reg r) => some r.val
      | _ => none
  let colors := Coalesce.refine inputs edges seed
  let blocks ← Data.IndexedVector.ofFnM fun b => do
    let block := blocks.get b
    if colors[b.val]? == seed[b.val]? then return block
    let some assignment := checkedColors block.assignment (colors[b.val]?.getD #[])
      | throw (.invalidRegisterAllocation source.members[memberPosition p.table source i].source)
    return {block with assignment}
  return {initial with blocks, slots := blockSlots blocks}

private def preferredBaseFunctions {source : Oria.Program.ClosedProgram}
    (program : Machine.Program source)
    (demand : Analysis.Demand.Info program)
    (registers : Nat)
    (seedBases : Data.IndexedVector (fun i => FunctionPlan program demand registers i)) :
    Except Diagnostic (Data.IndexedVector (fun i => FunctionPlan program demand registers i)) := do
  let count := (Machine.signatures program.table source).length
  let successors i := (List.finRange (program.definitionAt i).layout.length).flatMap fun b =>
    (seedBases.get i |>.blocks.get b).info.points.toList.filterMap fun point => do
      let callee ← point.callee
      if h : callee < count then some (⟨callee, h⟩ : Fin count) else none
  let mut bases := seedBases
  let mut known : Array (BitVec registers) := Array.replicate count 0
  -- Lean.SCC emits callees before callers. A recursive component uses one frozen
  -- preference layout; the final save analysis independently consumes the completed plans.
  for members in Lean.SCC.scc (List.finRange count) successors do
    let summarize bases := members.foldl (fun mask i =>
      mask ||| functionClobber program demand bases known i) 0
    let frozen := bases
    let hint := summarize frozen
    let masks := members.foldl (fun masks i => masks.set! i.val hint) known
    for i in members do
      bases := bases.set i (← globalFunction program demand frozen masks i)
    let writes := summarize bases
    for i in members do known := known.set! i.val writes
  return bases

private def acrossRegisters
    {ranges : Array (Option Range)} {registers : Nat}
    (assignment : Assignment registers ranges)
    (point : Analysis.Liveness.Point)
    (guarded : BitVec registers) : List (Fin registers) :=
  (List.finRange point.scope).filterMap fun i =>
    if point.across.getLsb i then
      let stable := point.scope - 1 - i.val
      match assignment.homes.toArray[stable]? with
      | some (some (.reg register)) =>
          if guarded.getLsb register then some register else none
      | _ => none
    else
      none

private def savedForBlock {source : Oria.Program.ClosedProgram} {registers : Nat}
    (program : Machine.Program source)
    (demand : Analysis.Demand.Info program)
    (baseFunctions : Data.IndexedVector (fun i => FunctionPlan program demand registers i))
    (known : Array (BitVec registers))
    (i : Fin (Machine.signatures program.table source).length)
    (b : Fin (program.definitionAt i).layout.length)
    (block : BlockPlan registers ((program.definitionAt i).layout.get b)) :
    Array (Array (Fin registers)) :=
  let points := block.info.points.toList
  (points.map (fun point =>
    match point.callee with
    | none => #[]
    | some _ =>
        let guarded := callMask program demand baseFunctions known point
        (acrossRegisters block.assignment point guarded).toArray)).toArray

private def finalBlock {source : Oria.Program.ClosedProgram} {registers : Nat}
    (program : Machine.Program source)
    (demand : Analysis.Demand.Info program)
    (baseFunctions : Data.IndexedVector (fun i => FunctionPlan program demand registers i))
    (known : Array (BitVec registers))
    (i : Fin (Machine.signatures program.table source).length)
    (b : Fin (program.definitionAt i).layout.length)
    (block : BlockPlan registers ((program.definitionAt i).layout.get b)) :
    BlockPlan registers ((program.definitionAt i).layout.get b) :=
  { info := block.info,
    assignment := block.assignment,
    saved := savedForBlock program demand baseFunctions known i b block }

private def finalFunction {source : Oria.Program.ClosedProgram}
    (program : Machine.Program source)
    (demand : Analysis.Demand.Info program)
    (registers : Nat)
    (baseFunctions : Data.IndexedVector (fun i => FunctionPlan program demand registers i))
    (known : Array (BitVec registers))
    (i : Fin (Machine.signatures program.table source).length) :
    FunctionPlan program demand registers i :=
  let base := baseFunctions.get i
  let blocks := Data.IndexedVector.ofFn fun b =>
    finalBlock program demand baseFunctions known i b (base.blocks.get b)
  { blocks := blocks,
    slots := base.slots,
    resultOverflow := base.resultOverflow,
    returns := base.returns,
    clobbers := (known[i.val]?).getD 0 }

public def build {source : Oria.Program.ClosedProgram}
    (registers : Nat) (program : Machine.Program source) :
    Except Diagnostic (Plan program registers) := do
  let demand := Analysis.Demand.analyze program
  let seedBases ← baseFunctions program demand registers
  let bases ← preferredBaseFunctions program demand registers seedBases
  let known := clobbers program demand bases
  let functions := Data.IndexedVector.ofFn fun i =>
    finalFunction program demand registers bases known i
  pure { demand, functions }

end Oria.RegAlloc
