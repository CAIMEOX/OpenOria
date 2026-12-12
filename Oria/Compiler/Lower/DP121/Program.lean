module

public import Oria.Compiler.Lower.DP121.Calling
import Oria.Compiler.Lower.DP121.Values
public import Oria.Compiler.Lower.DP121.Command
public import Oria.Compiler.Lower.DP121.Execute
import Oria.Compiler.Lower.DP121.Transfers
public import Oria.Compiler.Lower.DP121.Memory
public import Oria.Compiler.Lower.DP121.Nbt
public import Oria.Compiler.Lower.DP121.Persistent.Promote
public import Oria.Compiler.Lower.DP121.Persistent.Initialize
public import Oria.IR.Common.Json
import Oria.Compiler.Optimize.Sharing
import Oria.Compiler.Optimize.Reachability
import Oria.Compiler.Optimize.Linearize
import Oria.Compiler.Optimize.MacroArguments
import Oria.Compiler.Lower.DP121.Scheduler
public import Oria.Compiler.Lower.DP121.Profile
import Oria.Compiler.Lower.DP121.Phase
import Oria.Compiler.Lower.DP121.Globals
import Oria.Compiler.Lower.DP121.ConstantPool
import Lean.Util.SCC

namespace Oria.Lower.DP121

open Oria.Datapack Oria.IR Oria.Target.DP121
open Values

variable {source : Oria.Program.ClosedProgram} {program : Machine.Program source} {k : Nat}

private def failureAt (_ctx : Calling.Context program k)
    (i : Fin (Machine.signatures program.table source).length) : Diagnostic :=
  .invalidRegisterAllocation source.members[Machine.memberPosition program.table source i].source

private def rootPath (config : Config) (name : Lean.Name) : Except Diagnostic StoragePath := do
  let some id := config.rootNames.get? name | throw (.unknownRoot name)
  pure ⟨(← config.memory).storage, ⟨.key ⟨"roots"⟩, [.key ⟨id.text⟩]⟩⟩

private def emitEdge {n : Nat} (ctx : Calling.Context program k)
    (i : Fin (Machine.signatures program.table source).length) (b : Fin (program.definitionAt i).layout.length)
    (edge : Machine.Edge (program.definitionAt i).layout n) : Except Diagnostic Emitted := do
  let destinations ← parameters ctx i edge.target.index
  let moves ← copies ctx i b .current (edge.target.typeCorrect ▸ destinations) edge.values
  let commands ← Stack.parallel ctx.bank moves
  let target ← ctx.config.function s!"m{i.val}/b{edge.target.index.val}"
  pure ⟨commands ++ [.returnRun (.function target)], []⟩

private def emitExit {n : Nat} (ctx : Calling.Context program k)
    (i : Fin (Machine.signatures program.table source).length) (b : Fin (program.definitionAt i).layout.length) :
    Machine.Terminator (program.definitionAt i).layout
      ((Machine.signatures program.table source).get i).result n → Except Diagnostic Emitted
  | .ret values => do
      let destinations := (ctx.plan.functions.get i).returns.map (Option.map (Calling.resultPlace ctx .current))
      let moves ← copies ctx i b .current destinations values
      pure ⟨(← Stack.parallel ctx.bank moves) ++ [.returnValue 0], []⟩
  | .jump edge => emitEdge ctx i b edge
  | .branch condition yes no => do
      let condition ← condition.traverse (operand ctx i b .current)
      let yes ← helper 0 yes
      let no ← helper 1 no
      let (before, test) := Arithmetic.condition ctx.bank condition
      pure ⟨before ++ [
        .when .positive test (.returnRun (.function yes.1)),
        .returnRun (.function no.1)], yes.2 ++ no.2⟩
  | .switch value cases fallback => do
      let value ← operand ctx i b .current value
      let (before, score) := Arithmetic.operand ctx.bank.scratch[0] value
      let cases : List (Command .plain × List PackedFunction) ← cases.zipIdx.mapM fun ((tag, edge), index) => do
        let (ref, functions) ← helper index edge
        pure (Command.when .positive (.matches score (.exact tag)) (.returnRun (.function ref)), functions)
      let (last, functions) : Command .plain × List PackedFunction ← match fallback with
        | none => pure (Command.returnFail, [])
        | some edge => do
            let (ref, functions) ← helper cases.length edge
            pure (.returnRun (.function ref), functions)
      pure ⟨before ++ cases.map (·.1) ++ [last], cases.flatMap (·.2) ++ functions⟩
where
  helper {n : Nat} (index : Nat) (edge : Machine.Edge (program.definitionAt i).layout n) :
      Except Diagnostic (FunctionRef .plain × List PackedFunction) := do
    let emitted ← emitEdge ctx i b edge
    match emitted.commands with
    | [.returnRun (.function target)] => pure (target, [])
    | _ => do
        let ref ← ctx.config.function s!"m{i.val}/b{b.val}/e{index}"
        pure (ref, [⟨.plain, ⟨ref, .plain emitted.commands.toArray⟩⟩])

private def emitCall {n : Nat} {sig : Machine.Signature} (ctx : Calling.Context program k)
    (i : Fin (Machine.signatures program.table source).length) (b : Fin (program.definitionAt i).layout.length)
    (index : Nat) (callee : Scope.Var Unit (Machine.signatures program.table source) sig)
    (args : Vector (Machine.Atom n) sig.args)
    (results : Stack.Frame → Vector (Option Place) sig.result → Except Diagnostic (List (Transfer.Move Place))) :
    Except Diagnostic Emitted := do
  let defn := program.definitionAt callee.index
  let destinations ← parameters ctx callee.index defn.entry.index
  let destinations := callee.typeCorrect ▸ (defn.entry.typeCorrect ▸ destinations)
  let result := (ctx.plan.functions.get callee.index).returns.map (Option.map (Calling.resultPlace ctx .current))
  let block := (ctx.plan.functions.get i).blocks.get b
  let some saved := block.saved[index]? | throw (failureAt ctx i)
  let commands ← Calling.invoke ctx callee.index saved
    (fun frame => copies ctx i b frame destinations args) (fun frame => results frame (callee.typeCorrect ▸ result))
  return ⟨commands, []⟩

private def emitOp {n m : Nat} (ctx : Calling.Context program k) (catalog : Oria.Command.Catalog)
    (i : Fin (Machine.signatures program.table source).length) (b : Fin (program.definitionAt i).layout.length)
    (index : Nat) (op : Machine.Op (Machine.signatures program.table source) n m) :
    Except Diagnostic Emitted := do
      let out ← targets ctx i b n m .current
      let read := operand ctx i b .current
      let path := s!"m{i.val}/b{b.val}/i{index}"
      let placement := ctx.snapshots[i][b.val]?.getD {}
      let staged ← if index == 0 then placement.input.mapM fun j => do
          if h : j < n then
            let source ← read (.var ⟨j, h⟩)
            pure (⟨source, Heap.draftValue ctx.workspace⟩ : Command.StagedValue)
          else throw (failureAt ctx i)
        else pure none
      match (dependent := true) op with
        | .divRem op l r =>
            pure ⟨Arithmetic.divRem op ctx.bank out (← read l) (← read r), []⟩
        | .checkpoint _ => throw (.invalidTask "suspension requires a Datapack.task entry")
        | .nbt operation args =>
            let out := if placement.producer == some index then
              Vector.ofFn fun j => if j.val == 1 then none else out[j]
              else out
            args.traverseK (fun value k => read value >>= k) fun values =>
              Nbt.emit ctx.config ctx.bank (path ++ "/nbt") operation values out staged
        | .unary op value => match out[0] with
            | none => pure ⟨[], []⟩
            | some target => pure ⟨Arithmetic.unary ctx.bank op target (← read value), []⟩
        | .binary op l r => match out[0] with
            | none => pure ⟨[], []⟩
            | some target => pure ⟨Arithmetic.binary ctx.bank op target (← read l) (← read r), []⟩
        | .call (sig := sig) callee args =>
            emitCall ctx i b index callee args fun frame result => do
              let destinations ← targets ctx i b n sig.result frame
              (destinations.zip result).toList.filterMapM fun (target, source) => do
                match target with
                | none => pure none
                | some target =>
                    let some source := source | throw (failureAt ctx i)
                    pure (some ⟨target, .loc source⟩)
        | .command request => do
            let request ← request.traverseK (fun value next => read value >>= next) pure
            let emitted ← Command.emit ctx.config ctx.bank catalog (path ++ "/macro") request staged
            Command.capture ctx.bank out emitted
        | .execute scope canFail callee args => do
            let defn := program.definitionAt callee.index
            let destinations ← parameters ctx callee.index defn.entry.index
            let destinations := cast
              (congrArg (fun sig : Machine.Signature => Vector (Option Place) sig.args) callee.typeCorrect)
              (defn.entry.typeCorrect ▸ destinations)
            let captures ← copies ctx i b .caller destinations args
            let block := (ctx.plan.functions.get i).blocks.get b
            let some saved := block.saved[index]? | throw (failureAt ctx i)
            let frame := if captures.isEmpty && saved.isEmpty then Stack.Frame.current else .caller
            let scope ← scope.traverseK
              (fun value next => operand ctx i b frame value >>= next) pure
            Execute.emit ctx path scope canFail callee saved captures
        | .allocate shape values => match out[0] with
            | none => pure ⟨[], []⟩
            | some target =>
                pure ⟨Heap.allocate ⟨ctx.workspace, ctx.config.objective⟩ shape (← values.mapM read) target, []⟩
        | .tag value =>
            match out[0] with
            | none => pure ⟨[], []⟩
            | some target => do
                let value ← read value
                Memory.project ctx.config ctx.bank (path ++ "/read") value
                  [([.key ⟨"tag"⟩], target)]
                  (if program.persistent.nodeCount == 0 then .ephemeral else .either)
        | .project _ value => do
            let fields : List (List Nbt.PathSegment × Place) := out.toList.zipIdx.filterMap fun (target, offset) =>
              target.map fun target => ([Nbt.PathSegment.key ⟨"payload"⟩, .index offset], target)
            if fields.isEmpty then pure ⟨[], []⟩
            else
              let value ← read value
              Memory.project ctx.config ctx.bank (path ++ "/read") value fields
                (if program.persistent.nodeCount == 0 then .ephemeral else .either)
        | .promote type value => do
            let memory ← ctx.config.memory
            let some plan := program.persistent.lookup? type
              | throw (.unsupportedRepresentation .anonymous type .body)
            let target ← Persistent.Runtime.ref memory s!"copy/{plan.val}"
            let input := Persistent.Runtime.score memory "#p_source"
            let result := Persistent.Runtime.score memory "#p_result"
            let temporary := memory.workspace.field
            pure ⟨[
              .data (.setValue (temporary "memo") (.compound .nil)),
              .data (.setValue (temporary "promotion") (.list (.nil : Nbt.Values))),
              Stack.move ⟨.score input, ← read value⟩, .function target] ++
              (out[0].toList.map fun target => Stack.move ⟨target, .loc (.score result)⟩) ++
              (["memo", "promotion", "promote_frame", "memo_entry"].map fun key =>
                Command.data (.remove (temporary key))), []⟩
        | .scoreGet key =>
            pure ⟨out[0].toList.map (fun dst => Stack.move ⟨dst, .loc (.score (ctx.config.cell key))⟩), []⟩
        | .scoreSet key v => do
            pure ⟨[Stack.move ⟨.score (ctx.config.cell key), ← read v⟩], []⟩
        | .rootGet root => do
            let location ← rootPath ctx.config root.name
            pure ⟨out.toList.zipIdx.filterMap (fun (target, offset) => target.map fun target =>
              Stack.move ⟨target, .loc (.storage { location with path := location.path.at offset })⟩), []⟩
        | .rootSet root values => do
            let location ← rootPath ctx.config root.name
            let values ← values.mapM read
            pure ⟨[.data (.setValue location (.list (.ofArray
              (Array.replicate values.size (.int 0)))))] ++
              values.toList.zipIdx.map (fun (value, offset) =>
                Stack.move ⟨.storage { location with path := location.path.at offset }, value⟩), []⟩
        | .refNew shape values => do
            let memory ← ctx.config.memory
            let draft := memory.workspace.field "memory_draft"
            let seed : Nbt.Value .compound := .compound
              (.cons ⟨"d"⟩ (.int (Int32.ofNat shape.scanCode))
                (.cons ⟨"tag"⟩ (.int shape.tag)
                  (.cons ⟨"payload"⟩ (.list (.ofArray (Array.replicate values.size (.int 0)))) .nil)))
            let fields ← (List.finRange values.size).mapM fun field => do
              pure (Stack.move ⟨.storage { draft with path := (draft.path.field "payload").at field.val },
                ← read values[field]⟩)
            let allocate ← Persistent.Runtime.ref memory "allocate"
            pure ⟨[.data (.setValue draft seed)] ++ fields ++ [.function allocate] ++
              (out[0].toList.map fun target => Stack.move
                ⟨target, .loc (.score (Persistent.Runtime.score memory "#p_result"))⟩), []⟩
        | .refGet _ value => do
            let fields : List (List Nbt.PathSegment × Place) := out.toList.zipIdx.filterMap fun (target, offset) =>
              target.map fun target => ([Nbt.PathSegment.key ⟨"payload"⟩, .index offset], target)
            if fields.isEmpty then
              let memory ← ctx.config.memory
              let (loaded, pointer) := Memory.operand ctx.bank (← read value)
              let ref : FunctionRef (.macro Heap.addressSchema) :=
                .ofId (← Persistent.Runtime.ref memory "read").id
              pure ⟨loaded ++ Persistent.Runtime.address memory pointer ++
                [.functionWithStorage ref (Persistent.Runtime.source memory)], []⟩
            else Memory.project ctx.config ctx.bank (path ++ "/read") (← read value) fields .persistent
        | .refSet _ cell values => do
            let memory ← ctx.config.memory
            let (loaded, pointer) := Memory.operand ctx.bank (← read cell)
            let valuePath := memory.workspace.field "memory_value"
            let fields ← (List.finRange values.size).mapM fun field => do
              pure (Stack.move ⟨.storage { valuePath with path := valuePath.path.at field.val },
                ← read values[field]⟩)
            let ref : FunctionRef (.macro Heap.addressSchema) := .ofId (← ctx.config.function (path ++ "/write")).id
            let command : Command (.macro Heap.addressSchema) :=
              .data (.setFrom (.index ⟨memory.storage, .key "slots"⟩
                Heap.addressPosition [.key ⟨"payload"⟩] (numeric := Heap.addressFieldType _)) valuePath)
            let helper : FunctionDef (.macro Heap.addressSchema) :=
              ⟨ref, .macro #[.macro (.ofCommand command (by
                simp [command, Command.parameterCount, DataCommand.parameterCount, DataPath.parameterCount]))]⟩
            pure ⟨[.data (.setValue valuePath
                (.list (.ofArray (Array.replicate values.size (.int 0)))))] ++ fields ++ loaded ++
              Persistent.Runtime.address memory pointer ++
              [.functionWithStorage ref (Persistent.Runtime.source memory), .data (.remove valuePath)],
              [⟨.macro Heap.addressSchema, helper⟩]⟩

private def emitBody {n : Nat} (ctx : Calling.Context program k) (catalog : Oria.Command.Catalog)
    (i : Fin (Machine.signatures program.table source).length) (b : Fin (program.definitionAt i).layout.length)
    (index : Nat) :
    Machine.Body (Machine.signatures program.table source) (program.definitionAt i).layout
      ((Machine.signatures program.table source).get i).result n → Except Diagnostic Emitted
  | .done exit => emitExit ctx i b exit
  | .step (.call (sig := sig) callee args) (.done (.ret values)) => do
      let call ← emitCall ctx i b index callee args fun frame result => do
        let dest := (ctx.plan.functions.get i).returns
        (List.finRange ((Machine.signatures program.table source).get i).result).filterMapM fun j => do
          let some home := dest.get j | return none
          let src : Transfer.Source Place ← match values.get j with
            | .lit x => pure (.imm x)
            | .var v =>
              if h : v.val < sig.result then do
                let some place := result.get ⟨v.val, h⟩ | throw (failureAt ctx i)
                pure (.loc place)
              else
                operand ctx i b frame (.var (⟨v.val - sig.result, by have := v.isLt; omega⟩ : Fin n))
          return some ⟨Calling.resultPlace ctx frame home, src⟩
      return {call with commands := call.commands ++ [.returnValue 0]}
  | .step op next => do
      let emitted ← emitOp ctx catalog i b index op
      let rest ← emitBody ctx catalog i b (index + 1) next
      pure ⟨emitted.commands ++ rest.commands, emitted.helpers ++ rest.helpers⟩

private def invoke (ctx : Calling.Context program k)
    (target : Fin (Machine.signatures program.table source).length)
    (results : Stack.Frame → Except Diagnostic (List (Transfer.Move Place)) := fun _ => pure []) :
    Except Diagnostic (List (Command .plain)) := do
  let commands ← Calling.invoke ctx target #[] (fun _ => pure []) results
  let stack := ctx.resources[target].stack
  pure ((if stack then Stack.begin ctx.workspace else []) ++ commands ++
    (if stack then Stack.finish ctx.workspace else []))

private def invokeEntry (ctx : Calling.Context program k) (memory : Bool)
    (target : Fin (Machine.signatures program.table source).length) (propagate : Bool := true) :
    Except Diagnostic (List (Command .plain)) := do
  let heap : Heap.Config := ⟨ctx.workspace, ctx.config.objective⟩
  let usage := ctx.resources[target]
  let canFail := source.members[Machine.memberPosition program.table source target].signature.grade.canFail
  let status : Score := ⟨.ofToken "#entry_success", ctx.config.objective⟩
  let commands ← invoke ctx target fun _ => do
    if !canFail || !propagate then return []
    let some (some result) := (ctx.plan.functions.get target).returns.toArray[0]?
      | throw (.unsupportedMachineLowering .anonymous)
    pure [⟨.score status, .loc (Calling.resultPlace ctx .current result)⟩]
  let failed := if canFail && propagate then
      [Command.when .negative (.matches status (.exact 1)) .returnFail] else []
  let run := [Phase.set ctx.config.objective .entry] ++ usage.withWorkspace heap commands ++
    [Phase.leave ctx.config.objective]
  if !memory then return Phase.guard ctx.config.objective :: (run ++ failed)
  let persistent ← ctx.config.memory
  let ready := Persistent.Runtime.score persistent "#ready"
  let panic := Persistent.Runtime.score persistent "#panic"
  pure ([Phase.guard ctx.config.objective,
    .when .negative (.matches ready (.exact 1)) .returnFail,
    .scoreboard (.set panic 0)] ++ run ++
    [.when .positive (.matches panic (.exact 1)) .returnFail] ++ failed)

private def rootTarget (_ctx : Calling.Context program k) (requested : DeclRef.Some) :
    Except Diagnostic (Fin (Machine.signatures program.table source).length) := do
  let .named name := requested.ref.key
  let some position := source.position? name | throw (.unknownFunction name)
  let sig := source.members[position].signature
  unless sig == requested.sig do throw (.functionSignatureMismatch name requested.sig sig)
  pure (Machine.referenceAt program.table source position).index

private def entryFunctions (ctx : Calling.Context program k)
    (registrations : Array Registration)
    (tasks : Std.HashMap Nat Task.Entry := {})
    (occupied : Option Score := none)
    (taskLoad : List (Command .plain) := [])
    (globalLoad : List (Command .plain) := []) : Except Diagnostic (List PackedFunction × Std.HashMap String Lean.Name) := do
  let config := ctx.config
  let mut exports : Array PackedFunction := #[]
  let mut labels : Std.HashMap String Lean.Name := {}
  let mut loads := []
  let mut ticks := []
  let managed := program.persistent.nodeCount != 0 || !config.collectors.isEmpty ||
    !source.collected.candidate.persistentRoots.isEmpty
  let memory := managed || !config.globals.isEmpty || !config.scores.isEmpty
  for r in registrations do
    let target ← rootTarget ctx r.reference
    let .named name := r.reference.ref.key
    if let .task path _ _ := r then
      let some task := tasks.get? target.val | throw (.invalidTask "missing task launcher")
      let ref : FunctionRef .plain := .ofId (.ofParts config.resourceNamespace path.val)
      let ready : List (Command .plain) := if memory then [Command.when .negative
        (.matches (⟨.ofToken "#ready", config.objective⟩ : Score) (.exact 1)) .returnFail] else []
      labels := labels.insert ref.id.render name
      exports := exports.push ⟨.plain, ⟨ref, .plain (ready ++ [Command.returnRun (.function task.start)]).toArray⟩⟩
      let cancelPath ← (PublicFunctionPath.parse (path.render ++ "/cancel")).mapError
        (fun | .invalidResourceId text => .invalidResourceId text)
      let cancel : FunctionRef .plain := .ofId (.ofParts config.resourceNamespace cancelPath.val)
      labels := labels.insert cancel.id.render name
      exports := exports.push ⟨.plain, ⟨cancel, .plain #[.returnRun (.function task.cancel)]⟩⟩
      continue
    let commands ← invokeEntry ctx memory target (match r with | .entry .. => true | .hook .. | .task .. => false)
    match r with
    | .entry path _ =>
        let ref : FunctionRef .plain := .ofId (.ofParts config.resourceNamespace path.val)
        labels := labels.insert ref.id.render name
        exports := exports.push ⟨.plain, ⟨ref, .plain (commands ++ [Command.returnValue 0]).toArray⟩⟩
    | .hook kind _ _ =>
        let ref ← config.function s!"hook/{exports.size}"
        labels := labels.insert ref.id.render name
        exports := exports.push ⟨.plain, ⟨ref, .plain commands.toArray⟩⟩
        match kind with
        | .load => loads := loads ++ [Command.function ref]
        | .tick => ticks := ticks ++ [Command.function ref]
    | .task .. => pure ()
  for ⟨_, path, reference⟩ in config.collectors do
    let cfg ← config.memory
    let target ← rootTarget ctx ⟨_, reference⟩
    let ref : FunctionRef .plain := .ofId (.ofParts config.resourceNamespace path.val)
    let commands : List (Command .plain) := Phase.quiescent config.objective occupied ++ [
      Command.when .negative (.matches (Persistent.Runtime.score cfg "#ready") (.exact 1)) .returnFail,
      Phase.set config.objective .collect,
      .scoreboard (.set (Persistent.Runtime.score cfg "#panic") 0)] ++ (← invoke ctx target) ++ [
      Phase.leave config.objective,
      .when .positive (.matches (Persistent.Runtime.score cfg "#panic") (.exact 1)) .returnFail,
      .returnValue 0]
    let .named name := reference.key
    labels := labels.insert ref.id.render name
    exports := exports.push ⟨.plain, ⟨ref, .plain commands.toArray⟩⟩
  let setup ← if managed then do
    let cfg ← config.memory
    pure [Command.function (← Persistent.Runtime.ref cfg "load")]
    else if memory then pure [Command.scoreboard (.set ⟨.ofToken "#ready", config.objective⟩ 1)]
    else pure []
  let ref ← config.function "load"
  let macroPath := ctx.workspace.field "macro"
  let load : PackedFunction := ⟨.plain, ⟨ref, .plain (([
    Phase.guard config.objective,
    Command.scoreboard (.objectiveAdd config.objective),
    Phase.set config.objective .initialize,
    .data (.setValue macroPath (.compound .nil))] ++ setup ++ globalLoad ++ taskLoad ++
      [Phase.leave config.objective] ++ loads).toArray)⟩⟩
  if ticks.isEmpty then pure (load :: exports.toList, labels)
  else
    let ref ← config.function "tick"
    pure (load :: ⟨.plain, ⟨ref, .plain ticks.toArray⟩⟩ :: exports.toList, labels)

private def persistentFunctions (ctx : Calling.Context program k) :
    Except Diagnostic (List PackedFunction) := do
  if program.persistent.nodeCount == 0 && ctx.config.collectors.isEmpty &&
      source.collected.candidate.persistentRoots.isEmpty then return []
  let cfg ← ctx.config.memory
  let table := program.table
  let mut initializers : Array Persistent.Initialize.Root := #[]
  let mut wrappers : List PackedFunction := []
  let mut rootTypes : Array (ResourceId × ObjTy) := #[]
  for root in source.collected.candidate.persistentRoots do
    let some position := source.position? root.initial.source | throw (.unknownFunction root.initial.source)
    let i := (Machine.referenceAt program.table source position).index
    let path ← rootPath ctx.config root.ref.name
    let entry ← ctx.config.function s!"initializer/{i.val}"
    let results := (ctx.plan.functions.get i).returns
    let canFail := root.initial.signature.grade.canFail
    let status := Persistent.Runtime.score cfg "#initializer_success"
    let target := if canFail then cfg.workspace.field "initial_result" else path
    let commands ← invoke ctx i fun _ => results.toList.zipIdx.mapM fun (result, offset) => do
      let some result := result | throw (.unsupportedMachineLowering root.initial.source)
      let destination := if canFail && offset == 0 then Place.score status else
        .storage { target with path := target.path.at (offset - canFail.toNat) }
      pure ⟨destination, .loc (Calling.resultPlace ctx .current result)⟩
    let seed := Command.data (.setValue target
      (.list (.ofArray (Array.replicate (table.width root.initial.signature.result) (.int 0)))))
    let finish : List (Command .plain) := if canFail then [
        .when .positive (.matches status (.exact 1)) (.data (.setFrom path target)),
        .data (.remove target),
        .when .negative (.matches status (.exact 1)) .returnFail,
        .returnValue 0] else [.returnValue 0]
    wrappers := wrappers ++ [⟨.plain, ⟨entry, .plain ((seed :: commands) ++ finish).toArray⟩⟩]
    initializers := initializers.push ⟨entry, ctx.resources[i]⟩
    let some id := ctx.config.rootNames.get? root.ref.name | throw (.unknownRoot root.ref.name)
    rootTypes := rootTypes.push (id, root.initial.signature.result)
  let schema ← Persistent.Initialize.manifest table rootTypes
  let initFunctions ← Persistent.Initialize.generate cfg schema initializers
  let runtime ← Persistent.Runtime.generate cfg
  let promote ← Persistent.Promote.generate cfg program.persistent
  pure (wrappers ++ initFunctions ++ runtime ++ promote)

/-- Recover a shortest source dependency prefix from a registered task to the priced
region. The suffix is the exact path through final target functions. Called on cost errors. -/
private def taskOrigin (program : Oria.Program.ClosedProgram) (config : Config) (rs : Array Registration)
    (diag : Diagnostic) : Diagnostic := Id.run do
  let .unboundedTaskRegion why path := diag | return diag
  let .physical _ (some goal) :: _ := path | return diag
  let mut frontier : Array (Lean.Name × List TaskFrame) := #[]
  for reg in rs do
    if let .task p ref _ := reg then
      let .named n := ref.key
      frontier := frontier.push (n, [.physical (FunctionId.ofParts config.resourceNamespace p.val).render none])
  let mut seen : Std.HashSet Lean.Name := {}
  for _ in [:program.members.size+1] do
    if frontier.isEmpty then break
    let mut next := #[]
    for (name, rev) in frontier do
      if name == goal then return .unboundedTaskRegion why (rev.reverse ++ path)
      unless seen.contains name do
        seen := seen.insert name
        if let some i := program.position? name then
          for dep in program.members[i].dependencies.functions do
            let .named child := dep.ref.key
            unless seen.contains child do next := next.push (child, .source name :: rev)
    frontier := next
  return diag

-- A call whose results flow straight into the enclosing return can become a
-- fallthrough path in its unique predecessor. Intern surviving adapters after layout.
private def returnAdapter {fs : List Machine.Signature} {bs : List Nat} {r n : Nat} :
    Machine.Body fs bs r n → Bool
  | .step (.call ..) (.done (.ret _)) => true
  | _ => false

private def taskClosure (ctx : Calling.Context program k) :
    Vector (Std.HashSet Nat) (Machine.signatures program.table source).length := Id.run do
  let count := (Machine.signatures program.table source).length
  let edges := Vector.ofFn (Resources.callees ctx.plan)
  let mut closure := Vector.replicate count ({} : Std.HashSet Nat)
  for group in Lean.SCC.scc (List.finRange count) (fun i => edges[i]) do
    let reached := group.foldl (init := ({} : Std.HashSet Nat)) fun reached i =>
      edges[i].foldl (fun reached j => reached.union closure[j]) (reached.insert i.val)
    for i in group do closure := closure.set i reached
  return closure

private structure SourceCode where
  functions : Array PackedFunction := #[]
  owners : Std.HashMap String Lean.Name := {}
  adapters : Std.HashSet String := {}

private def synchronousCode (ctx : Calling.Context program k) (catalog : Oria.Command.Catalog)
    (included : Task.Member program → Bool) : Except Diagnostic SourceCode := do
  let mut code : SourceCode := {}
  for i in List.finRange (Machine.signatures program.table source).length do
    if !included i then continue
    let owner := source.members[Machine.memberPosition program.table source i].source
    for b in List.finRange (program.definitionAt i).layout.length do
      let body := (program.definitionAt i).blocks.get b
      let emitted ← emitBody ctx catalog i b 0 body
      let target ← ctx.config.function s!"m{i.val}/b{b.val}"
      let adapters := if returnAdapter body then code.adapters.insert target.id.render else code.adapters
      let owners := emitted.helpers.foldl (fun labels ⟨_, helper⟩ => labels.insert helper.ref.id.render owner)
        (code.owners.insert target.id.render owner)
      let definition : PackedFunction := ⟨.plain, ⟨target, .plain (Transfers.run emitted.commands).toArray⟩⟩
      code := ⟨code.functions.push definition ++ emitted.helpers.toArray, owners, adapters⟩
  return code

private def taskCode (ctx : Calling.Context program k) (catalog : Oria.Command.Catalog)
    (known : Vector Bool (Machine.signatures program.table source).length) (plan : Task.Plan program)
    (wake : Option (FunctionRef .plain)) (reachable : Nat → Bool) :
    Except Diagnostic (Task.Generated × Std.HashSet String) := do
  let task ← Task.generate ctx plan (emitOp ctx catalog) wake
  let sync ← synchronousCode ctx catalog (fun i => !known[i] && reachable i.val)
  let persistent ← if program.persistent.nodeCount != 0 || !ctx.config.collectors.isEmpty ||
      !source.collected.candidate.persistentRoots.isEmpty then do
    let memory ← ctx.config.memory
    pure ((← Persistent.Runtime.generate memory) ++ (← Persistent.Promote.generate memory program.persistent))
  else pure []
  return ({ task with
    functions := task.functions ++ sync.functions.toList ++ persistent
    owners := task.owners.insertMany sync.owners.toList }, sync.adapters)

private structure TaskCode where
  code : SourceCode := {}
  load : List (Command .plain) := []
  entries : Std.HashMap Nat Task.Entry := {}
  occupied : Option Score := none
  workspaces : List Workspace := []
  meter : Option (Metering ⊕ Scheduler.Generated) := none

private def lowerTasks (ctx : Calling.Context program k) (catalog : Oria.Command.Catalog)
    (known : Vector Bool (Machine.signatures program.table source).length) (roots : List (Task.Member program)) :
    Except Diagnostic TaskCode := do
  let capacity := min ctx.config.taskSlots roots.length
  let config := { ctx.config with placement := .task }
  let base ← config.workspace
  let directPhase : Score := ⟨.ofToken "#task.phase", config.objective⟩
  if capacity == 0 then
    let retire ← ctx.config.function "load/retire-direct"
    let cleanup := Task.resetDirect base config.objective ++ [.returnValue 0]
    return {
      code.functions := #[⟨.plain, ⟨retire, .plain cleanup.toArray⟩⟩]
      load := Scheduler.resetPool config base false ++
        [.when .positive (.matches directPhase (.atLeast 1)) (.function retire)] }
  let closure := taskClosure ctx
  let reached := roots.foldl (init := ({} : Std.HashSet Nat)) fun acc i => acc.union closure[i]
  let plan ← Task.prepare (p := program) known roots reached.contains
  if capacity == 1 then
    let taskCtx := { ctx with config, workspace := base }
    let wake ← config.function "resume"
    let (body, adapters) ← taskCode taskCtx catalog known plan (some wake) reached.contains
    let task ← Task.direct config base body
    return {
      code := ⟨task.functions.toArray, body.owners, adapters⟩
      load := task.load ++ Scheduler.resetPool config base false
      entries := task.entries
      workspaces := [base]
      occupied := some directPhase
      meter := some (.inl task.metering) }
  let owners := roots.map fun i =>
    (⟨i.val, source.members[Machine.memberPosition program.table source i].source, closure[i]⟩ : Scheduler.Owner)
  let slots ← Vector.ofFnM (n := capacity) fun i => do
    let slotConfig := { config with placement := .slot i.val }
    let slotCtx := { ctx with config := slotConfig, workspace := Scheduler.workspace base i.val }
    taskCode slotCtx catalog known plan none reached.contains
  let driver ← Scheduler.generate config ctx.bank base owners (slots.map Prod.fst)
  let bodies := slots.toArray.foldl (init := ({} : SourceCode)) fun acc (body, adapters) =>
    ⟨acc.functions ++ body.functions.toArray, acc.owners.insertMany body.owners.toList, acc.adapters.union adapters⟩
  return {
    code := { bodies with functions := bodies.functions ++ driver.functions.toArray }
    load := Task.resetDirect base config.objective ++ driver.load
    entries := driver.entries
    occupied := some (Scheduler.live config)
    meter := some (.inr driver)
    workspaces := (List.finRange capacity).map (fun i => Scheduler.workspace base i.val) }

/-- Assign words once, then emit register/stack operations using the shared call protocol. -/
public def lowerProfiled (config : Config) (program : Machine.Program source) (catalog : Oria.Command.Catalog)
    (registrations : Array Registration := #[]) : Except Diagnostic (Target.DP121.Program × Thunk Report) := do
  if config.registerBudget < 6 then throw (.invalidRegisterBudget config.registerBudget)
  if config.taskSlots == 0 then throw (.invalidTask "taskSlots must be positive")
  let k := config.registerBudget - 6
  let plan ← RegAlloc.build k program
  let bank ← Layout.allocate config.objective k
  let snapshots := Snapshots.analyze plan
  let ctx : Calling.Context program k :=
    ⟨config, plan, bank, ← config.workspace, Resources.analyze program plan snapshots, snapshots⟩
  let known := Analysis.Suspension.analyze program
  let roots ← registrations.toList.filterMapM fun registration => do
    if let .task _ _ _ := registration then return some (← rootTarget ctx registration.reference)
    let target ← rootTarget ctx registration.reference
    if known[target] then throw (.invalidTask "a suspending computation must be registered with Datapack.task")
    return none
  if registrations.isEmpty && known.toArray.any id then
    throw (.invalidTask "a suspending computation must be registered with Datapack.task")
  let tasks ← lowerTasks ctx catalog known roots.eraseDups
  let globals ← Globals.generate config
  let (entries, entryOwners) ← entryFunctions ctx registrations tasks.entries tasks.occupied tasks.load globals.commands
  let ordinary ← synchronousCode ctx catalog (fun i => !known[i])
  let owners := (tasks.code.owners.insertMany entryOwners.toList).insertMany ordinary.owners.toList
  let functions := (entries ++ globals.helpers ++ (← persistentFunctions ctx)).toArray ++
    ordinary.functions ++ tasks.code.functions
  let fixed := tasks.meter.map (Sum.elim Metering.fixed Scheduler.fixed) |>.getD {}
  let adapters := ordinary.adapters.union tasks.code.adapters
  let shared := Optimize.Sharing.run functions (fixed.union adapters) config.directory
  let prepared := Optimize.MacroArguments.run ctx.workspace (Optimize.Linearize.run shared fixed config.directory) fixed
  let prepared := tasks.workspaces.foldl (fun defs space => Optimize.MacroArguments.run space defs fixed) prepared
  let optimized := Optimize.Sharing.run prepared fixed config.directory
  let priced : Except Diagnostic (Array PackedFunction × Option Report.Task) := match tasks.meter with
    | none => pure (optimized, none)
    | some (.inl m) => (m.finish optimized config.directory).map (fun (out, t) => (out, some t))
    | some (.inr m) => (Scheduler.finish m optimized owners).map (fun (out, t) => (out, some t))
  let (complete, task) ← priced.mapError (taskOrigin source config registrations)
  -- Raw lowering without an export table also serves clients that enter Machine
  -- members directly. A registered pack has a complete set of external roots.
  let complete := if registrations.isEmpty then complete else Optimize.Reachability.run complete config.directory
  let complete ← ConstantPool.install config.objective (← config.function "load").id complete
  if unique : (complete.toList.map fun ⟨_, definition⟩ => definition.ref.id.render).Nodup then
    let target := Target.DP121.Program.of complete unique
    pure (target, Thunk.mk fun _ => profile config plan target owners task)
  else throw (.invalidResourceId "generated DP121 function identities")

/-- Emit the checked physical program. Profiling consumes the same allocation and quota plan. -/
public def lower (config : Config) (program : Machine.Program source) (catalog : Oria.Command.Catalog)
    (registrations : Array Registration := #[]) : Except Diagnostic Target.DP121.Program :=
  Prod.fst <$> lowerProfiled config program catalog registrations

end Oria.Lower.DP121
