module

public import Oria.Compiler.Analysis.Machine
public import Std.Data.DHashMap.Basic
import Std.Data.DHashMap.Lemmas
import Std.Data.TreeSet.Lemmas
import Init.Data.Queue
import Std.Data.HashSet.Basic

namespace Oria.Analysis.Demand

open Oria.IR Oria.IR.Machine

/-- One mask for block parameters and one flat mask per instruction result tuple. -/
public structure BlockInfo (n : Nat) where
  parameters : BitVec n := BitVec.zero _
  outputs : Array Nat := #[]
  deriving BEq, Inhabited

public structure FunctionInfo (layout : List Nat) (result : Nat) where
  result : BitVec result := BitVec.zero _
  blocks : Std.DHashMap (Fin layout.length) (fun i => BlockInfo (layout.get i)) := {}

public instance {layout : List Nat} {result : Nat} : Inhabited (FunctionInfo layout result) :=
  ⟨{}⟩
public instance {layout : List Nat} {result : Nat} : BEq (FunctionInfo layout result) where
  beq a b := a.result == b.result && a.blocks.beq b.blocks

/-- The index bound of the physical function table. -/
public abbrev memberCount {source : Oria.Program.ClosedProgram} (p : IR.Machine.Program source) :=
  (signatures p.table source).length

private def sourceSize {source : Oria.Program.ClosedProgram} (_ : IR.Machine.Program source) :=
  source.members.size

-- Specializing map operations at Fin can retain their bound. Use the member
-- array's constant-time size when a runtime dictionary requests that bound.
@[local csimp] private theorem memberCount_eq : @memberCount = @sourceSize := by
  funext source p
  simp [memberCount, sourceSize, signatures]

private abbrev resultWidth {s : Oria.Program.ClosedProgram} (p : IR.Machine.Program s)
    (i : Fin (memberCount p)) := ((signatures p.table s).get i).result

private def sourceWidth {s : Oria.Program.ClosedProgram} (p : IR.Machine.Program s)
    (i : Fin (memberCount p)) :=
  (signature p.table s.members[memberPosition p.table s i].signature).result

@[local csimp] private theorem resultWidth_eq : @resultWidth = @sourceWidth := by
  funext s p i
  unfold resultWidth
  rw [List.get_eq_getElem]
  simp [sourceWidth, signatures, memberPosition]

/-- Sparse tables use the zero demand as their missing-entry interpretation. -/
public abbrev Info {source : Oria.Program.ClosedProgram} (program : IR.Machine.Program source) :=
  Std.DHashMap (Fin (memberCount program)) fun i =>
    FunctionInfo (program.definitionAt i).layout ((signatures program.table source).get i).result

public def functionInfo {source : Oria.Program.ClosedProgram}
    (program : IR.Machine.Program source) (info : Info program)
    (i : Fin (memberCount program)) :=
  info.getD i {}

public def blockInfo {source : Oria.Program.ClosedProgram}
    (program : IR.Machine.Program source) (info : Info program)
    (i : Fin (memberCount program)) (b : Fin (program.definitionAt i).layout.length) :=
  (functionInfo program info i).blocks.getD b {}

public def parameters {source : Oria.Program.ClosedProgram} {sig : IR.Machine.Signature}
    (program : IR.Machine.Program source) (info : Info program)
    (callee : Scope.Var Unit (signatures program.table source) sig) : BitVec sig.args :=
  let demand := functionInfo program info callee.index
  let defn := program.definitionAt callee.index
  let mask := (demand.blocks.getD defn.entry.index {}).parameters
  callee.typeCorrect ▸ (defn.entry.typeCorrect ▸ mask)

public def terminatorUses {layout : List Nat} {result n : Nat}
    (info : FunctionInfo layout result) :
    Terminator layout result n → BitVec n :=
  Analysis.Machine.exit (fun target => target.typeCorrect ▸
    (info.blocks.getD target.index {}).parameters) info.result

private abbrev Member {source : Oria.Program.ClosedProgram} (p : IR.Machine.Program source) :=
  Fin (memberCount p)

/-- During a backwards block scan, collect precisely the functions whose result
masks grow. The index keeps the initial table in proofs only. The ordered set
preserves function order and merges repeated calls to the same function. -/
private structure Scan {source : Oria.Program.ClosedProgram} (p : IR.Machine.Program source)
    (initial : Info p) where
  info : Info p
  changed : Std.TreeSet (Member p)
  valid : ∀ i,
    (functionInfo p initial i).result ||| (functionInfo p info i).result = (functionInfo p info i).result ∧
    (i ∈ changed ↔ (functionInfo p initial i).result ≠ (functionInfo p info i).result)

namespace Scan

variable {source : Oria.Program.ClosedProgram} {p : IR.Machine.Program source} {initial : Info p}

private def start (p : IR.Machine.Program source) (initial : Info p) : Scan p initial :=
  ⟨initial, ∅, by simp⟩

private theorem growth {n : Nat} {a b c : BitVec n} (ab : a ||| b = b) (bc : b ||| c = c) :
    a ||| c = c ∧ (b ≠ c → a ≠ c) := by
  constructor
  · calc
      _ = a ||| (b ||| c) := by rw [bc]
      _ = c := by rw [← BitVec.or_assoc, ab, bc]
  · intro diff h
    subst c
    exact diff (ab.symm.trans ((BitVec.or_comm _ _).trans bc))

private def request (s : Scan p initial) {sig : IR.Machine.Signature}
    (callee : Scope.Var Unit (signatures p.table source) sig) (mask : BitVec sig.result) :
    Scan p initial :=
  let i := callee.index
  let bits : BitVec ((signatures p.table source).get i).result := callee.typeCorrect.symm ▸ mask
  let old := functionInfo p s.info i
  let new := { old with result := old.result ||| bits }
  ⟨s.info.insert i new, if old.result == new.result then s.changed else s.changed.insert i, by
    intro j
    obtain ⟨mono, mem⟩ := s.valid j
    by_cases h : i = j
    · subst j
      rw [show functionInfo p (s.info.insert i new) i = new by simp [functionInfo]]
      have grows : old.result ||| new.result = new.result := by simp [new, ← BitVec.or_assoc]
      obtain ⟨next, diff⟩ := growth mono grows
      refine ⟨next, ?_⟩
      split
      next same =>
        rw [← eq_of_beq same]
        exact mem
      next different =>
        exact iff_of_true Std.TreeSet.mem_insert_self (diff (mt beq_iff_eq.mpr different))
    · split <;> simpa [functionInfo, Std.DHashMap.getD_insert, h, Std.compare_eq_iff_eq] using
        And.intro mono mem⟩

-- Alter the entry so its block table can have a single owner during insertion.
-- Recording a block preserves every result mask, even on a self-call.
private def recordBlock (s : Scan p initial) (i : Member p) (b : Fin (p.definitionAt i).layout.length)
    (block : BlockInfo ((p.definitionAt i).layout.get b)) : Scan p initial :=
  ⟨s.info.alter i (fun entry =>
      let d := entry.getD {}
      some { d with blocks := d.blocks.insert b block }), s.changed, by
    intro j
    by_cases h : i = j
    · subst j
      simpa only [functionInfo, Std.DHashMap.get?_alter_self, Option.getD_some,
        Std.DHashMap.getD_eq_getD_get?] using s.valid i
    · simpa [functionInfo, Std.DHashMap.getD_alter, h] using s.valid j⟩

private theorem changed_eq (s : Scan p initial) :
    s.changed.toList = (List.finRange (memberCount p)).filter fun i =>
      (functionInfo p initial i).result != (functionInfo p s.info i).result := by
  have sparse : s.changed.toList.Pairwise (· < ·) :=
    s.changed.ordered_toList.imp fun h => Std.compare_eq_lt.mp h
  have dense := (List.pairwise_lt_finRange (memberCount p)).filter fun i =>
    (functionInfo p initial i).result != (functionInfo p s.info i).result
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ lt gt => (Fin.lt_asymm lt gt).elim) sparse dense ?_
  rw [List.perm_ext_iff_of_nodup (sparse.imp Fin.ne_of_lt) (dense.imp Fin.ne_of_lt)]
  intro i
  simp [Std.TreeSet.mem_toList, List.mem_finRange, (s.valid i).2]

end Scan

private def operationUses {source : Oria.Program.ClosedProgram} {n m : Nat}
    (program : IR.Machine.Program source) {initial : Info program}
    (operation : Op (signatures program.table source) n m) (out : BitVec m) :
    StateM (Scan program initial) (BitVec n) := do
  let step : StateM (Scan program initial) Unit :=
    match operation with
    | .execute scope canFail callee _ =>
        let mask : BitVec (canFail.toNat + 1) := BitVec.ofNat _
          ((if canFail && scope.captureSuccess then 1 else 0) +
            (if scope.captureResult then 2 ^ canFail.toNat else 0))
        modify (·.request callee mask)
    | .call callee _ => modify (·.request callee out)
    | _ => pure ()
  step
  pure (Analysis.Machine.inputs (parameters program (← get).info) operation out)

private def walk {source : Oria.Program.ClosedProgram} {n : Nat}
    (program : IR.Machine.Program source) {initial : Info program}
    (i : Fin (memberCount program))
    (comp : Body (signatures program.table source) (program.definitionAt i).layout
      ((signatures program.table source).get i).result n) :
    StateM (Scan program initial) (BitVec n × List Nat) := do
  match comp with
  | .done exit =>
      pure (terminatorUses (result := resultWidth program i) (functionInfo program (← get).info i) exit, [])
  | .step (m := m) op next =>
      let (after, outputs) ← walk program i next
      let demanded := after.extractLsb' 0 m
      let inputs ← operationUses program op demanded
      let before := after.extractLsb' m n ||| inputs
      pure (before, demanded.toNat :: outputs)

private abbrev Work {source : Oria.Program.ClosedProgram} (program : IR.Machine.Program source) :=
  (i : Fin (memberCount program)) × Fin (program.definitionAt i).layout.length

private def key {source : Oria.Program.ClosedProgram} {program : IR.Machine.Program source}
    (work : Work program) : Nat × Nat := (work.1.val, work.2.val)

private structure Dependencies {source : Oria.Program.ClosedProgram}
    (program : IR.Machine.Program source) where
  predecessors : Std.HashMap (Nat × Nat) (List (Work program)) := {}
  callers : Std.HashMap Nat (List (Work program)) := {}
  returns : Std.HashMap Nat (List (Work program)) := {}

private def dependencies {source : Oria.Program.ClosedProgram} {n : Nat}
    (program : IR.Machine.Program source) (work : Work program) :
    Body (signatures program.table source) (program.definitionAt work.1).layout
      ((signatures program.table source).get work.1).result n → StateM (Dependencies program) Unit
  | .step op next => do
      let update : StateM (Dependencies program) Unit :=
        match op with
        | .call callee _ | .execute _ _ callee _ => modify fun d => { d with
            callers := d.callers.insert callee.index.val (work :: d.callers.getD callee.index.val []) }
        | _ => pure ()
      update
      dependencies program work next
  | .done exit => do
      match exit with
      | .ret _ => modify fun d => { d with
          returns := d.returns.insert work.1.val (work :: d.returns.getD work.1.val []) }
      | .jump edge => addEdge edge
      | .branch _ yes no => addEdge yes *> addEdge no
      | .switch _ cases fallback =>
          cases.forM (addEdge ·.2) *> fallback.forM addEdge
where
  addEdge {n : Nat} (edge : Edge (program.definitionAt work.1).layout n) :
      StateM (Dependencies program) Unit :=
    modify fun d =>
      let target := (work.1.val, edge.target.index.val)
      { d with predecessors := d.predecessors.insert target (work :: d.predecessors.getD target []) }

private structure Pending {source : Oria.Program.ClosedProgram}
    (program : IR.Machine.Program source) where
  queue : Std.Queue (Work program) := .empty
  queued : Std.HashSet (Nat × Nat) := {}

private def enqueue {source : Oria.Program.ClosedProgram} {program : IR.Machine.Program source}
    (pending : Pending program) (work : Work program) : Pending program :=
  if pending.queued.contains (key work) then pending
  else ⟨pending.queue.enqueue work, pending.queued.insert (key work)⟩

/-- Monotone worklist propagation, revisiting only consumers of changed demands. -/
@[inline] private def solveWith {source : Oria.Program.ClosedProgram}
    (program : IR.Machine.Program source)
    (wake : ∀ {before : Info program}, Scan program before → Dependencies program →
      Pending program → Pending program)
    (initial : Info program) : Info program := Id.run do
  let mut pending : Pending program := {}
  let mut deps : Dependencies program := {}
  for i in List.finRange (memberCount program) do
    for b in List.finRange (program.definitionAt i).layout.length do
      let work : Work program := ⟨i, b⟩
      pending := enqueue pending work
      deps := (dependencies program work ((program.definitionAt i).blocks.get b)).run deps |>.2
  let mut info := initial
  while let some (work, rest) := pending.queue.dequeue? do
    pending := ⟨rest, pending.queued.erase (key work)⟩
    let previous := (blockInfo program info work.1 work.2).parameters
    let ((parameters, outputs), scan) :=
      (walk program work.1 ((program.definitionAt work.1).blocks.get work.2)).run (.start program info)
    let scan := scan.recordBlock work.1 work.2 ⟨parameters, outputs.toArray⟩
    info := scan.info
    if parameters != previous then
      pending := (deps.predecessors.getD (key work) []).foldl enqueue pending
      if work.2 == (program.definitionAt work.1).entry.index then
        pending := (deps.callers.getD work.1.val []).foldl enqueue pending
    pending := wake scan deps pending
  return info

private def solve {source : Oria.Program.ClosedProgram}
    (program : IR.Machine.Program source) : Info program → Info program :=
  solveWith program fun scan deps pending =>
    scan.changed.foldl (fun q i => (deps.returns.getD i.val []).foldl enqueue q) pending

/-- For every initial demand the same return blocks are enqueued in the same
order as a full scan of the functions, including recursive calls. -/
private theorem solve_eq_full_scan {source : Oria.Program.ClosedProgram}
    (program : IR.Machine.Program source) :
    solve program = solveWith program fun {before} scan deps pending =>
      (List.finRange (memberCount program)).foldl (fun q i =>
        if (functionInfo program before i).result != (functionInfo program scan.info i).result then
          (deps.returns.getD i.val []).foldl enqueue q
        else q) pending := by
  unfold solve
  apply congrArg (solveWith program)
  funext before scan deps pending
  rw [Std.TreeSet.foldl_eq_foldl_toList, scan.changed_eq, List.foldl_filter]

public def analyze {source : Oria.Program.ClosedProgram}
    (program : IR.Machine.Program source) : Info program :=
  let roots := source.roots.foldl (init := ({} : Info program)) fun info entry =>
    let index := (referenceAt program.table source entry.position).index
    let demand := functionInfo program info index
    info.insert index { demand with result := BitVec.allOnes (resultWidth program index) }
  solve program roots

end Oria.Analysis.Demand
