module

public import Oria.Compiler.RegAlloc
public import Oria.Compiler.Lower.DP121.Heap
public import Oria.Compiler.Lower.DP121.Snapshots
import Oria.IR.Machine.Transform
import Lean.Util.SCC

namespace Oria.Lower.DP121.Resources

open Oria.IR Oria.IR.Machine

/-- Invocation-owned storage required by an entry's transitive callees. -/
public structure Usage where
  arena : Bool := false
  draft : Bool := false
  projection : Bool := false
  nbt : Bool := false
  macros : Bool := false
  memory : Bool := false
  stack : Bool := false

private def Usage.union (a b : Usage) : Usage :=
  ⟨a.arena || b.arena, a.draft || b.draft, a.projection || b.projection, a.nbt || b.nbt,
    a.macros || b.macros, a.memory || b.memory, a.stack || b.stack⟩

/-- Initialize and release the invocation's own storage around a call, before its
caller branches on the result. Root initializers and public entries share the
same transitive resource summary. -/
public def Usage.withWorkspace (u : Usage) (heap : Heap.Config)
    (call : List (Target.DP121.Command .plain)) : List (Target.DP121.Command .plain) :=
  let keys := (if u.arena then ["arena"] else []) ++
    (if u.arena || u.draft then ["draft"] else []) ++
    (if u.projection then ["heap_arg", "memory_arg"] else []) ++
    (if u.nbt then ["nbt_input"] else []) ++
    (if u.memory then ["memory_draft", "memory_object", "memory_arg", "memory_value",
      "memo", "promotion", "promote_frame", "memo_entry"] else [])
  let path := heap.workspace.field
  (if u.arena then Heap.begin heap else []) ++ call ++
    keys.eraseDups.map (fun k => .data (.remove (path k))) ++
    (if u.macros then [.data (.setValue (path "macro") (.compound .nil))] else [])

private def hole {n : Nat} {a : ObjTy} (value : Atom n) : Usage :=
  { macros := match a, value with | .i32, .lit _ => false | _, _ => true,
    projection := match a with | .nbt _ => true | _ => false }

private def holes {n as} (args : Args (fun _ : ObjTy => Atom n) as) : Usage :=
  args.foldl (fun {a} u x => u.union (hole (a := a) x)) {}

/-- Only the destination path of a scalar write can need macro arguments. An I32
RHS is already an immediate, stack word or directly readable scoreboard provider. -/
private def address {n as} (xs : Args (fun _ : ObjTy => Atom n) as) (root : IR.Nbt.Base as)
    (p : IR.Nbt.Path (IR.Nbt.V as .i32)) : Usage :=
  match root with
  | .arena _ => {macros := true}
  | .global _ => {macros := p.segments.any fun
      | .index i => (hole (a := .i32) (i.lookup xs)).macros
      | _ => false}

private def nbt {as a n} (op : IR.Nbt.Op as a) (xs : Args (fun _ : ObjTy => Atom n) as)
    (publishRead : Bool) : Usage :=
  match op with
  | .literal _ | .integer | .newRef .. => {arena := true}
  | .forget => {}
  | .inspectRef .. | .queryRef .. | .copyRef .. | .removeRef .. | .sliceRef .. | .exportRef .. => holes xs
  | .putRef dst p value _ =>
    let lhs := address xs dst p
    match value with
    | .literal _ | .i32 _ => lhs
    | .snapshot _ | .tagged _ => lhs.union {projection := true, nbt := true}
    | .quoted vs => if vs.isEmpty then lhs else lhs.union {projection := true, macros := true}
  | .inspectValue _ suffix _ =>
    let projected := suffix.any fun q => (q.head :: q.tail).any fun
      | .matching (.dynamic _) => true
      | _ => false
    {macros := true, projection := projected}
  | .read _ input =>
    let source := match input with
      | .value .. => {projection := true, nbt := true}
      | .reference (.arena _) _ => {macros := true}
      | _ => {}
    (holes xs).union {arena := publishRead, draft := true} |>.union source
  | .write .. => (holes xs).union {projection := true, nbt := true}

private def operation {f : List IR.Machine.Signature} {n m : Nat}
    (publishRead : Bool) : Op f n m → Usage
  | .allocate .. => { arena := true }
  | .checkpoint _ | .scoreGet _ | .scoreSet .. => {}
  | .tag _ | .project .. => { projection := true }
  | .promote .. => { memory := true }
  | .rootGet _ | .rootSet .. | .refNew .. | .refGet .. | .refSet .. => { memory := true }
  | .nbt op args => nbt op args publishRead
  | .command request => request.traverseK
      (fun {a} value next => (hole (a := a) value).union (next value)) (fun _ => {})
  | .execute scope _ _ _ => scope.traverseK
      (fun {a} value next => (hole (a := a) value).union (next value)) (fun _ => {})
  | .unary .. | .binary .. | .divRem .. | .call .. => {}

/-- The callees of one surviving Machine definition, from its allocated instruction points. -/
public def callees {s : Oria.Program.ClosedProgram} {p : IR.Machine.Program s} {k : Nat}
    (plan : RegAlloc.Plan p k) (i : Fin (signatures p.table s).length) :
    List (Fin (signatures p.table s).length) :=
  (List.finRange (p.definitionAt i).layout.length).flatMap fun b =>
    (plan.functions.get i |>.blocks.get b).info.points.toList.filterMap fun point => do
      let j ← point.callee
      if h : j < (signatures p.table s).length then some ⟨j, h⟩ else none

/-- Lean's dependency-first SCC order computes the same storage union for every recursive member.
The scan consumes Machine operations and allocation results, before entry wrappers are emitted. -/
public def analyze {s : Oria.Program.ClosedProgram} {k : Nat} (p : IR.Machine.Program s)
    (plan : RegAlloc.Plan p k) (snapshots : Snapshots.Plan p := Vector.replicate _ #[]) :
    Vector Usage (signatures p.table s).length := Id.run do
  let count := (signatures p.table s).length
  let direct := Vector.ofFn fun i : Fin count =>
    let fn := plan.functions.get i
    (List.finRange (p.definitionAt i).layout.length).foldl (init :=
      ({ stack := fn.slots != 0 || fn.resultOverflow != 0 } : Usage)) fun usage b =>
      let block := fn.blocks.get b
      let stack := block.saved.any (! ·.isEmpty) || block.info.points.any fun point =>
        point.forks && point.callee.any fun j =>
          if h : j < count then
            (Analysis.Demand.blockInfo p plan.demand ⟨j, h⟩ (p.definitionAt ⟨j, h⟩).entry.index).parameters != 0
          else false
      let usage := { usage with stack := usage.stack || stack }
      let staged := snapshots[i][b.val]?.bind (·.producer)
      (((p.definitionAt i).blocks.get b).foldOps (fun (usage, index) op =>
        let publish := staged != some index && (block.info.points[index]?.any fun point =>
          point.outputs.getLsbD 1)
        (usage.union (operation publish op), index + 1)) (usage, 0)).1
  let mut summaries := Vector.replicate count ({} : Usage)
  for group in Lean.SCC.scc (List.finRange count) (callees plan) do
    let usage := group.foldl (init := ({} : Usage)) fun usage i =>
      (callees plan i).foldl (fun usage j => usage.union summaries[j]) (usage.union direct[i])
    for i in group do summaries := summaries.set i usage
  return summaries

end Oria.Lower.DP121.Resources
