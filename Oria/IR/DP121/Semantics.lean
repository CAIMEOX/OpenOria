module

public import Oria.IR.DP121.Syntax
public import Oria.IR.Common.I32

open Oria.Command (Objective ScoreOp)

namespace Oria.Target.DP121.Semantics

open Oria.Command

@[expose] public def CodecValue : {a : ObjTy} → HoleCodec a → Type
  | _, .i32 => Int32
  | _, .nativeNbt (t := t) => Nbt.ValueAt t

@[expose] public def CodecOption : {a : ObjTy} →
    (codec : HoleCodec a) → Option Nbt.Any → Option (CodecValue codec)
  | _, .i32, some ⟨.int, .int value⟩ => some value
  | _, .i32, _ => none
  | _, .nativeNbt (t := none), value => value
  | _, .nativeNbt (t := some t), some ⟨s, value⟩ =>
      if h : s = t then some (h ▸ value) else none
  | _, .nativeNbt (t := some _), none => none

@[expose] public def CodecValue.ofI32 : (codec : HoleCodec .i32) → Int32 → CodecValue codec
  | .i32, value => value

@[simp] public theorem CodecOption_some
    (codec : HoleCodec .i32) (value : Int32) :
    CodecOption codec (some ⟨.int, .int value⟩) = some (CodecValue.ofI32 codec value) := by
  cases codec
  rfl

public abbrev MacroValue (field : MacroField) :=
  CodecValue field.codec

public abbrev MacroEnv (schema : MacroSchema) :=
  Args MacroValue schema.fields

@[expose] public def ModeEnv : Mode → Type
  | .plain => Unit
  | .macro schema => MacroEnv schema

private def indexValue : (field : MacroField) → MacroValue field → field.ty = .i32 → Int
  | ⟨_, .i32⟩, value, _ => value.toInt
  | ⟨_, .nativeNbt⟩, _, h => nomatch h

/-- Substitute macro indices into ordinary storage paths before execution. -/
@[expose] public def dataPath {mode : Mode} (env : ModeEnv mode) : DataPath mode → StoragePath
  | .static path => path
  | .index (schema := schema) path i suffix numeric =>
      let index := private_decl% indexValue (schema.fields.get i) (env.get i) numeric
      ⟨path.storage, { path.path with tail := path.path.tail ++ .index index :: suffix }⟩
  | .key (schema := schema) path i suffix numeric =>
      let key := private_decl% indexValue (schema.fields.get i) (env.get i) numeric
      ⟨path.storage, { path.path with tail := path.path.tail ++ .key ⟨toString key⟩ :: suffix }⟩

@[expose] public def dataCommand {mode : Mode} (env : ModeEnv mode) : DataCommand mode → DataCommand
  | .setValue p v => .setValue (dataPath env p) v
  | .setFromScore p s => .setFromScore (dataPath env p) s
  | .setFrom p q => .setFrom (dataPath env p) (dataPath env q)
  | .appendValue p v => .appendValue (dataPath env p) v
  | .appendFrom p q => .appendFrom (dataPath env p) (dataPath env q)
  | .remove p => .remove (dataPath env p)
  | .get p => .get (dataPath env p)

/-- The observable channels of a native Minecraft command. -/
public structure Outcome where
  success : Bool
  result : Int32

namespace Outcome

@[expose] public def decode (outcome : Outcome) : Option Int32 :=
  if outcome.success then some outcome.result else none

@[expose] public def succeeded (result : Int32) : Outcome :=
  { success := true, result }

@[expose] public def failed : Outcome :=
  { success := false, result := 0 }

end Outcome

/-- A line either continues its frame or cuts it off. In each case a native result
callback may be absent; a delivered failure carries the concrete pair (false, 0). -/
public inductive Flow where
  | next : Option Outcome → Flow
  | returned : Option Outcome → Flow

/-- The receipt, if any, produced by this line or explicitly returned from a frame. -/
@[expose] public def Flow.receipt : Flow → Option Outcome
  | .next r | .returned r => r

/-- The return modifier discards the current frame's remaining commands before it
dispatches its inner command. -/
public inductive ChainMode where
  | ordinary
  | returning

/-- Forward a frame receipt in tail position, otherwise resume the caller's next line. -/
@[expose] public def ChainMode.finish (mode : ChainMode) (o : Option Outcome) : Flow :=
  match mode with | .ordinary => .next o | .returning => .returned o

/-- An empty execution chain runs no source callback. In return mode vanilla queues
the frame's failure fallback. -/
@[expose] public def ChainMode.empty : ChainMode → Flow
  | .ordinary => .next none
  | .returning => .returned (some .failed)

/-- Command-source callbacks run after each executor, including each individual fork,
with the score and storage state at the time of delivery. -/
public abbrev Callback (Scores Storage : Type) := Outcome → Scores → Storage → Scores × Storage

namespace Callback

/-- An undecorated command source preserves the scores and storage at delivery. -/
@[expose] public def ignore {S T : Type} : Callback S T := fun _ s t => (s, t)

/-- Vanilla chains an outer store before the inner store, even when the targets alias. -/
@[expose] public def seq {S T : Type} (first second : Callback S T) : Callback S T :=
  fun o s t => let (s, t) := first o s t; second o s t

end Callback

public structure PrimitiveResult (S Trace : Type) where
  state : S
  outcome : Outcome
  trace : Array Trace

public structure ExternalResult (Scores Storage Trace : Type) where
  scores : Scores
  storage : Storage
  flow : Flow
  trace : Array Trace

/-- Report one external executor's native result through its current source callbacks. -/
@[expose] public def ExternalResult.deliver {S T E : Type} (mode : ChainMode) (cb : Callback S T)
    (s : S) (t : T) (o : Outcome) (trace : Array E) : ExternalResult S T E :=
  let (s, t) := cb o s t
  ⟨s, t, mode.finish (some o), trace⟩

/-- A fixed executor produces one receipt from its operation, then runs the source's
callbacks. Changing the capture mode or destinations preserves the primitive operation. -/
@[expose] public def SingleReceipt {S T E : Type}
    (run : ChainMode → Callback S T → ExternalResult S T E) : Prop :=
  ∃ (s : S) (t : T) (o : Outcome) (trace : Array E), ∀ mode cb,
    run mode cb = ExternalResult.deliver mode cb s t o trace

public structure OperationResult where
  target : Option Int32
  source : Option Int32
  outcome : Outcome

@[expose] public def materializeScore : Option Int32 → Int32
  | none => 0
  | some value => value

/-- Canonical Java scoreboard operation semantics, including floor division and failure. -/
@[expose] public def scoreOperation
    (operator : ScoreOp) (left right : Option Int32) : OperationResult :=
  let left := materializeScore left
  let right := materializeScore right
  match operator with
  | .divide =>
      match Oria.I32.divide left right with
      | none => ⟨some left, some right, .failed⟩
      | some value => ⟨some value, some right, .succeeded value⟩
  | .modulo =>
      match Oria.I32.modulo left right with
      | none => ⟨some left, some right, .failed⟩
      | some value => ⟨some value, some right, .succeeded value⟩
  | .assign => ⟨some right, some right, .succeeded right⟩
  | .add => ⟨some (left + right), some right, .succeeded (left + right)⟩
  | .subtract => ⟨some (left - right), some right, .succeeded (left - right)⟩
  | .multiply => ⟨some (left * right), some right, .succeeded (left * right)⟩
  | .minimum => ⟨some (min left right), some right, .succeeded (min left right)⟩
  | .maximum => ⟨some (max left right), some right, .succeeded (max left right)⟩
  | .swap => ⟨some right, some left, .succeeded right⟩

@[simp] public theorem scoreOperation_divide_zero (value : Int32) :
    scoreOperation .divide (some value) (some 0) =
      ⟨some value, some 0, .failed⟩ := by
  simp [scoreOperation, materializeScore, Oria.I32.divide]

/-- Initialized scoreboard division has exactly the language's normal/failure result. -/
public theorem scoreOperation_divide_decode (left right : Int32) :
    (scoreOperation .divide (some left) (some right)).outcome.decode = Oria.I32.divide left right := by
  simp only [scoreOperation, materializeScore]
  cases Oria.I32.divide left right <;> rfl

@[simp] public theorem scoreOperation_modulo_zero (value : Int32) :
    scoreOperation .modulo (some value) (some 0) =
      ⟨some value, some 0, .failed⟩ := by
  simp [scoreOperation, materializeScore]

@[simp] public theorem scoreOperation_missing_add :
    scoreOperation .add none none =
      ⟨some 0, some 0, .succeeded 0⟩ := by
  simp [scoreOperation, materializeScore]

@[simp] public theorem scoreOperation_missing_divide :
    scoreOperation .divide none none =
      ⟨some 0, some 0, .failed⟩ := by
  simp [scoreOperation, materializeScore]

/-- External Minecraft operations consumed by the typed command semantics. -/
public structure Model where
  Scores : Type
  Storage : Type
  Trace : Type
  objectiveExists : Objective → Scores → Bool
  score? : Score → Scores → Option Int32
  storageI32? : StoragePath → Storage → Option Int32
  storageNbt? : StoragePath → Storage → Option Nbt.Any
  scoreboard : Scoreboard → Scores → PrimitiveResult Scores Trace
  /-- External NBT primitive oracle; target simulation supplies its compatibility theorem. -/
  data : DataCommand → Storage → PrimitiveResult Storage Trace
  /-- Open command oracles deliver to the supplied callback at each native execution. -/
  invoke : {mode : Mode} → {sig : Command.Signature} →
    Invocation mode sig → ModeEnv mode → ChainMode → Callback Scores Storage → Scores → Storage →
      ExternalResult Scores Storage Trace
  native : {mode : Mode} → FragmentInvocation mode → ModeEnv mode → ChainMode → Callback Scores Storage →
    Scores → Storage → ExternalResult Scores Storage Trace
  schedule : FunctionRef .plain → ChainMode → Callback Scores Storage → Scores → Storage → ExternalResult Scores Storage Trace
  commandLimit : Scores → PrimitiveResult Scores Trace
  /-- The traversal evaluates the optional function condition on each selected source
  before dispatching any bodies. A nonzero return retains its source.
  It threads state through both phases. An empty traversal returns {lit}`ChainMode.empty`. -/
  execute : {mode : Mode} → FragmentInvocation mode → ModeEnv mode → ChainMode → Callback Scores Storage →
    Option (Scores → Storage → Option (ExternalResult Scores Storage Trace)) →
    (ChainMode → Callback Scores Storage → Scores → Storage → Option (ExternalResult Scores Storage Trace)) →
    Scores → Storage → Option (ExternalResult Scores Storage Trace)
  condition : ScoreCondition → Scores → Bool
  storeScore : Score → Int32 → Scores → Scores
  storeStorage : StoragePath → Int32 → Storage → Storage
  decodeMacro : {schema : MacroSchema} →
    MacroSource schema → Storage → Option (MacroEnv schema)
  /-- Brigadier can reject an expanded macro line even after its fields decode. -/
  macroValid : {schema : MacroSchema} → FunctionRef (.macro schema) → MacroEnv schema → Bool
  macroField? : {schema : MacroSchema} →
    (source : MacroSource schema) →
    (position : Fin schema.fields.length) →
    Storage → Option (MacroValue (schema.fields.get position))

@[expose] public def macroParameterPath {schema : MacroSchema}
    (source : MacroSource schema)
    (position : Fin schema.fields.length) : StoragePath :=
  let key := schema.parameterKey position
  let path := match source.path with
    | none => Nbt.Path.key key.text
    | some path => path.child (.key key)
  ⟨source.storage, path⟩

@[expose] public def IntRange.contains (range : IntRange) (value : Int32) : Bool :=
  let lower := match range.lower with
    | none => true
    | some lower => decide (lower ≤ value)
  let upper := match range.upper with
    | none => true
    | some upper => decide (value ≤ upper)
  lower && upper

@[expose] public def ScoreRelation.holds
    (relation : ScoreRelation) (left right : Int32) : Bool :=
  match relation with
  | .equal => left == right
  | .less => decide (left < right)
  | .lessOrEqual => decide (left ≤ right)
  | .greater => decide (left > right)
  | .greaterOrEqual => decide (left ≥ right)

@[expose] public def operationReady
    (model : Model) (target source : Score) (scores : model.Scores) : Bool :=
  model.objectiveExists target.objective scores &&
    model.objectiveExists source.objective scores

/-- Observable equations required of a DP121 command model. -/
public structure LawfulModel (model : Model) : Prop where
  /-- Catalog invocations with a recognized executor share its delivery contract. -/
  invokeReceipt : ∀ {mode sig} (i : Invocation mode sig) env s t, Piece.singleReceipt i.pieces →
    SingleReceipt (fun chain cb => model.invoke i env chain cb s t)
  /-- Compiler-owned fragments use the same terminal evidence as catalog invocations. -/
  nativeReceipt : ∀ {mode} (i : FragmentInvocation mode) env s t, Piece.singleReceipt i.pieces →
    SingleReceipt (fun chain cb => model.native i env chain cb s t)
  scoreImpliesObjective : ∀ score scores value,
    model.score? score scores = some value →
      model.objectiveExists score.objective scores = true
  objectiveAddOutcome : ∀ objective scores,
    (model.scoreboard (.objectiveAdd objective) scores).outcome =
      if model.objectiveExists objective scores then .failed else .succeeded 1
  objectiveAddObjectives : ∀ objective scores observed,
    model.objectiveExists observed
        (model.scoreboard (.objectiveAdd objective) scores).state =
      if observed = objective then true else model.objectiveExists observed scores
  objectiveAddScores : ∀ objective scores observed,
    model.score? observed (model.scoreboard (.objectiveAdd objective) scores).state =
      model.score? observed scores
  setOutcome : ∀ target value scores,
    (model.scoreboard (.set target value) scores).outcome =
      if model.objectiveExists target.objective scores then .succeeded value else .failed
  setScores : ∀ target value scores observed,
    model.score? observed (model.scoreboard (.set target value) scores).state =
      if model.objectiveExists target.objective scores then
        if observed = target then some value else model.score? observed scores
      else model.score? observed scores
  setObjectives : ∀ target value scores (observed : Score),
    model.objectiveExists observed.objective
        (model.scoreboard (.set target value) scores).state =
      model.objectiveExists observed.objective scores
  addOutcome : ∀ target amount h scores,
    (model.scoreboard (.add target amount h) scores).outcome =
      if model.objectiveExists target.objective scores then
        .succeeded ((model.score? target scores).getD 0 + amount) else .failed
  addScores : ∀ target amount h scores observed,
    model.score? observed (model.scoreboard (.add target amount h) scores).state =
      if model.objectiveExists target.objective scores then
        if observed = target then some ((model.score? target scores).getD 0 + amount)
        else model.score? observed scores
      else model.score? observed scores
  addObjectives : ∀ target amount h scores observed,
    model.objectiveExists observed (model.scoreboard (.add target amount h) scores).state =
      model.objectiveExists observed scores
  removeOutcome : ∀ target amount h scores,
    (model.scoreboard (.remove target amount h) scores).outcome =
      if model.objectiveExists target.objective scores then
        .succeeded ((model.score? target scores).getD 0 - amount) else .failed
  removeScores : ∀ target amount h scores observed,
    model.score? observed (model.scoreboard (.remove target amount h) scores).state =
      if model.objectiveExists target.objective scores then
        if observed = target then some ((model.score? target scores).getD 0 - amount)
        else model.score? observed scores
      else model.score? observed scores
  removeObjectives : ∀ target amount h scores observed,
    model.objectiveExists observed (model.scoreboard (.remove target amount h) scores).state =
      model.objectiveExists observed scores
  getOutcome : ∀ target scores,
    (model.scoreboard (.get target) scores).outcome =
      match model.score? target scores with
      | none => .failed
      | some value => .succeeded value
  getScores : ∀ target scores observed,
    model.score? observed (model.scoreboard (.get target) scores).state =
      model.score? observed scores
  getObjectives : ∀ target scores observed,
    model.objectiveExists observed
        (model.scoreboard (.get target) scores).state =
      model.objectiveExists observed scores
  operationOutcome : ∀ target operator source scores,
    (model.scoreboard (.operation target operator source) scores).outcome =
      if operationReady model target source scores then
        (scoreOperation operator (model.score? target scores)
          (model.score? source scores)).outcome
      else .failed
  operationScores : ∀ target operator source scores observed,
    model.score? observed (model.scoreboard (.operation target operator source) scores).state =
      if operationReady model target source scores then
        let expected := scoreOperation operator (model.score? target scores)
          (model.score? source scores)
        if observed = target then expected.target
        else if observed = source then expected.source
        else model.score? observed scores
      else model.score? observed scores
  operationObjectives : ∀ target operator source scores observed,
    model.objectiveExists observed
        (model.scoreboard (.operation target operator source) scores).state =
      model.objectiveExists observed scores
  matchesCondition : ∀ score range scores,
    model.condition (.matches score range) scores =
      match model.score? score scores with
      | none => false
      | some value => IntRange.contains range value
  compareCondition : ∀ left relation right scores,
    model.condition (.compare left relation right) scores =
      match model.score? left scores, model.score? right scores with
      | some left, some right => ScoreRelation.holds relation left right
      | _, _ => false
  storeScore : ∀ target value scores observed,
    model.score? observed (model.storeScore target value scores) =
      if observed = target then some value else model.score? observed scores
  storeStorage : ∀ target value storage observed,
    model.storageI32? observed (model.storeStorage target value storage) =
      if observed = target then some value else model.storageI32? observed storage
  macroFieldStorage : ∀ {schema} (source : MacroSource schema) storage position,
    model.macroField? source position storage =
      CodecOption (schema.fields.get position).codec
        (model.storageNbt? (macroParameterPath source position) storage)
  decodeSome : ∀ {schema} (source : MacroSource schema) storage env,
    model.decodeMacro source storage = some env →
      ∀ position, model.macroField? source position storage = some (env.get position)
  decodeComplete : ∀ {schema} (source : MacroSource schema) storage env,
    (∀ position, model.macroField? source position storage = some (env.get position)) →
      model.decodeMacro source storage = some env

public theorem LawfulModel.decode_missing {model : Model} {schema : MacroSchema}
    (lawful : LawfulModel model)
    (source : MacroSource schema)
    (storage : model.Storage)
    (position : Fin schema.fields.length)
    (missing : model.macroField? source position storage = none) :
    model.decodeMacro source storage = none := by
  match decoded : model.decodeMacro source storage with
  | none => rfl
  | some env =>
      have present := lawful.decodeSome source storage env decoded position
      rw [missing] at present
      contradiction

/-- A total typed function catalogue used by direct and with-storage calls. -/
public structure Code where
  body : {kind : FunctionKind} → FunctionRef kind → FunctionBody kind

@[expose] public def FunctionKind.mode : FunctionKind → Mode
  | .plain => .plain
  | .macro schema => .macro schema

public abbrev FunctionEnv (kind : FunctionKind) :=
  ModeEnv (FunctionKind.mode kind)

public structure State (model : Model) where
  scores : model.Scores
  storage : model.Storage
  trace : Array model.Trace

public structure Result (model : Model) where
  state : State model
  flow : Flow

namespace State

@[expose] public def applyScore {model : Model}
    (state : State model)
    (result : PrimitiveResult model.Scores model.Trace) : State model :=
  { state with scores := result.state, trace := state.trace ++ result.trace }

@[expose] public def applyData {model : Model}
    (state : State model)
    (result : PrimitiveResult model.Storage model.Trace) : State model :=
  { state with storage := result.state, trace := state.trace ++ result.trace }

@[expose] public def applyExternal {model : Model}
    (state : State model)
    (result : ExternalResult model.Scores model.Storage model.Trace) : State model :=
  { scores := result.scores
    storage := result.storage
    trace := state.trace ++ result.trace }

end State

@[expose] public def StoreKind.value (kind : StoreKind) (outcome : Outcome) : Int32 :=
  match kind with
  | .success => if outcome.success then 1 else 0
  | .result => outcome.result

@[expose] public def Polarity.accepts (polarity : Polarity) (condition : Bool) : Bool :=
  match polarity with
  | .positive => condition
  | .negative => !condition

/-- The state update installed by a single store modifier. -/
@[expose] public def Model.storeCallback (model : Model) (kind : StoreKind) (target : StoreTarget) :
    Callback model.Scores model.Storage := fun o scores storage =>
  let v := Oria.Target.DP121.Semantics.StoreKind.value kind o
  match target with
  | .score score => (model.storeScore score v scores, storage)
  | .storageI32 path => (scores, model.storeStorage path v storage)

/-- Publish to the source callbacks without changing the current frame's control flow. -/
@[expose] public def State.notify {model : Model} (state : State model)
    (cb : Callback model.Scores model.Storage) (o : Outcome) : State model :=
  let (scores, storage) := cb o state.scores state.storage
  {state with scores, storage}

/-- An executor delivers to its source and finishes in the requested return mode. -/
@[expose] public def State.deliver {model : Model} (state : State model) (mode : ChainMode)
    (cb : Callback model.Scores model.Storage) (o : Outcome) : Result model :=
  ⟨state.notify cb o, mode.finish (some o)⟩

/-- A natural fallthrough invokes the return-chain fallback only. A frame already
discarded by a failing macro instantiation supplies no frame receipt to its caller. -/
@[expose] public def Result.fromCall {model : Model} (mode : ChainMode)
    (cb : Callback model.Scores model.Storage) (result : Result model) : Result model :=
  match result.flow with
  | .returned (some o) => result.state.deliver mode cb o
  | .returned none => ⟨result.state, mode.finish none⟩
  | .next _ => ⟨result.state, mode.empty⟩

mutual
  /-- Execute one command with its Brigadier source callback and frame return mode.
  The option surrounding the result is interpreter fuel; missing native callbacks
  are represented inside {lit}`Flow`. -/
  @[expose] public def evalWith {mode : Mode} (model : Model) (code : Code) (fuel : Nat)
      (env : ModeEnv mode) (state : State model) (command : Command mode) (chain : ChainMode)
      (cb : Callback model.Scores model.Storage) : Option (Result model) :=
    match fuel with
    | 0 => none
    | fuel + 1 =>
      match command with
      | .scoreboard c =>
        let r := model.scoreboard c state.scores
        some ((state.applyScore r).deliver chain cb r.outcome)
      | .commandLimit =>
        let r := model.commandLimit state.scores
        some ((state.applyScore r).deliver chain cb r.outcome)
      | .data c =>
        let op := match dataCommand env c with
          | .setFromScore path s => .setValue path (.int ((model.score? s state.scores).getD 0))
          | op => op
        let r := model.data op state.storage
        some ((state.applyData r).deliver chain cb r.outcome)
      | .schedule f =>
        let r := model.schedule f chain cb state.scores state.storage
        some ⟨state.applyExternal r, r.flow⟩
      | .invoke i =>
        let r := model.invoke i env chain cb state.scores state.storage
        some ⟨state.applyExternal r, r.flow⟩
      | .native i =>
        let r := model.native i env chain cb state.scores state.storage
        some ⟨state.applyExternal r, r.flow⟩
      | .execute scope f condition => do
        let run (callee : FunctionRef .plain) (mode : ChainMode) (callback : Callback model.Scores model.Storage)
            (scores : model.Scores) (storage : model.Storage) :
            Option (ExternalResult model.Scores model.Storage model.Trace) := do
          let r ← evalBody model code fuel (kind := .plain) () ⟨scores, storage, #[]⟩ (code.body callee)
          let r := r.fromCall mode callback
          return ⟨r.state.scores, r.state.storage, r.flow, r.state.trace⟩
        let test := condition.map fun c => run c .returning Callback.ignore
        let r ← model.execute scope env chain cb test (run f) state.scores state.storage
        return ⟨state.applyExternal r, r.flow⟩
      | .function f => do
        let r ← evalBody model code fuel (kind := .plain) () state (code.body f)
        return r.fromCall chain cb
      | .functionWithStorage f source =>
        match (model.decodeMacro source state.storage).filter (model.macroValid f) with
        | none =>
          let flow := match chain with | .ordinary => .next (some .failed) | .returning => .returned none
          some ⟨state.notify cb .failed, flow⟩
        | some args => do
          let r ← evalBody model code fuel (kind := .macro _) args state (code.body f)
          return r.fromCall chain cb
      | .when pol c inner =>
        if Oria.Target.DP121.Semantics.Polarity.accepts pol (model.condition c state.scores) then
          evalWith model code fuel env state inner chain cb
        else some ⟨state, chain.empty⟩
      | .store kind target inner =>
        evalWith model code fuel env state inner chain (cb.seq (model.storeCallback kind target))
      | .returnValue n => some (state.deliver .returning cb (.succeeded n))
      | .returnFail => some (state.deliver .returning cb .failed)
      | .returnRun inner => evalWith model code fuel env state inner .returning cb

  /-- Evaluate one function frame. A function's ordinary commands do not publish
  their receipts to its caller; a return instruction ends the frame. -/
  @[expose] public def evalBody {kind : FunctionKind} (model : Model) (code : Code) (fuel : Nat)
      (env : FunctionEnv kind) (state : State model) (body : FunctionBody kind) : Option (Result model) :=
    match fuel with
    | 0 => none
    | fuel + 1 =>
      match body, env with
      | .plain commands, () => evalPlainLines model code fuel commands.toList state
      | .macro lines, args => evalMacroLines model code fuel lines.toList args state

  @[expose] public def evalPlainLines (model : Model) (code : Code) (fuel : Nat)
      (commands : List (Command .plain)) (state : State model) : Option (Result model) :=
    match fuel with
    | 0 => none
    | fuel + 1 =>
      match commands with
      | [] => some ⟨state, .next none⟩
      | c :: cs => do
        let r ← evalWith model code fuel (mode := .plain) () state c .ordinary .ignore
        match r.flow with
        | .returned _ => pure r
        | .next _ => evalPlainLines model code fuel cs r.state

  @[expose] public def evalMacroLines {schema : MacroSchema} (model : Model) (code : Code) (fuel : Nat)
      (lines : List (FunctionLine schema)) (env : MacroEnv schema) (state : State model) : Option (Result model) :=
    match fuel with
    | 0 => none
    | fuel + 1 =>
      match lines with
      | [] => some ⟨state, .next none⟩
      | line :: rest => do
        let r ← match line with
          | .static c => evalWith model code fuel (mode := .plain) () state c .ordinary .ignore
          | .macro l => evalWith model code fuel (mode := .macro schema) env state l.command .ordinary .ignore
        match r.flow with
        | .returned _ => pure r
        | .next _ => evalMacroLines model code fuel rest env r.state
end

/-- The integer score provider supplies the exact word to an ordinary NBT set,
including the set's native receipt when the destination already contains that word. -/
public theorem evalWith_setFromScore {mode : Mode} (model : Model) (code : Code) (fuel : Nat)
    (env : ModeEnv mode) (state : State model) (path : DataPath mode) (s : Score)
    (chain : ChainMode) (cb : Callback model.Scores model.Storage) :
    evalWith model code fuel env state (.data (.setFromScore path s)) chain cb =
      evalWith model code fuel env state
        (.data (.setValue path (.int ((model.score? s state.scores).getD 0)))) chain cb := by
  cases fuel <;> rfl

/-- Evaluate one native command with the initial single source. -/
@[expose] public def evalCommand {mode : Mode} (model : Model) (code : Code) (fuel : Nat)
    (env : ModeEnv mode) (state : State model) (command : Command mode) : Option (Result model) :=
  evalWith model code fuel env state command .ordinary .ignore

end Oria.Target.DP121.Semantics
