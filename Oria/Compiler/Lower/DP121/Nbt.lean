module

public import Oria.Compiler.Lower.DP121.Command
public import Oria.Compiler.Lower.DP121.Memory
public import Oria.IR.Common.Nbt
import Oria.Nbt.Syntax

namespace Oria.Lower.DP121.Nbt

open Oria.IR Oria.Target.DP121

private abbrev Operand := Transfer.Source Place
private abbrev Fragment := Oria.Command.Fragment (fun _ => Operand)

private def score (config : Config) (name : Oria.Command.SyntaxToken) (h : OrdinaryName name := by decide) : Score :=
  ⟨.ofToken name h, config.objective⟩

private def tokens {v : ObjTy → Type} (xs : List Oria.Command.SyntaxToken) : Oria.Command.Fragment v :=
  .spaced (xs.map .token)

private def atStorage {v : ObjTy → Type} (path : StoragePath) : Oria.Command.Fragment v :=
  .spaced [.token "storage", .token (.ofResourceId path.storage),
    ⟨[.literal (.path path.path)], Req.none⟩]

private def captureSuccess (flag : Score) (emitted : Emitted) : Emitted :=
  match emitted.commands.reverse with
  | [] => emitted
  | command :: before =>
    let captured := Receipt.capture {success := some flag} emitted.helpers command
    {emitted with commands := before.reverse ++ captured}

private def requireSuccess (flag : Score) : Command .plain :=
  .when .negative (.matches flag (.exact 1)) .returnFail

private def append (left right : Emitted) : Emitted :=
  ⟨left.commands ++ right.commands, left.helpers ++ right.helpers⟩

private def checked (flag : Score) (emitted : Emitted) : Emitted :=
  let emitted := captureSuccess flag emitted
  { emitted with commands := emitted.commands ++ [requireSuccess flag] }

private def query {as : List ObjTy} (values : Args (fun _ => Operand) as) (suffix : Bool)
    (q : IR.Nbt.Query (IR.Nbt.V as)) : Fragment :=
  (q.mapOperands (fun x => x.lookup values)).fragment suffix

private def receiver {as : List ObjTy} {r : ReqRow} (values : Args (fun _ => Operand) as)
    (t : IR.Nbt.Target (IR.Nbt.V as) r) : Fragment :=
  (t.map (fun x => x.lookup values)).fragment

/-- Render semantic fields and indices only at the target encoding seam. -/
private def selection {as : List ObjTy} (values : Args (fun _ => Operand) as)
    (path : IR.Nbt.Path (Scope.Var Unit as .i32)) : Fragment :=
  path.segments.foldl (init := .empty) fun out segment =>
    out.append (match segment with
      | .key key => ⟨[.token ".", .literal (.path (.key key.text))], Req.none⟩
      | .index index => .append (.token "[")
          (.append (.hole .i32 (index.lookup values)) (.token "]"))
      | .all => .token "[]"
      | .matching impossible => nomatch impossible)

private def refPath {k : Nat} (config : Config) (bank : Layout k) (index : Nat)
    (pointer : Operand) (suffix : Fragment) (persistent : Bool := false) : Except Diagnostic (Emitted × Fragment) := do
  let path : StoragePath ← if persistent then
    pure ⟨(← config.memory).storage, .key "slots"⟩
  else pure ((← config.workspace).field "arena")
  let target : Score := ⟨Layout.nbtAddress index, config.objective⟩
  let (before, pointer) := Arithmetic.operand bank.scratch[0] pointer
  let commands := before ++ [Command.scoreboard (.set target (-1)),
    .scoreboard (.operation target (if persistent then .add else .subtract) pointer)]
  let base := (atStorage path).append
    ((Oria.Command.Fragment.token "[").append
      ((Oria.Command.Fragment.hole .i32 (.loc (.score target))).append (.token "].value")))
  return (⟨commands, []⟩, base.append suffix)

private def base {as : List ObjTy} {k : Nat} (config : Config) (bank : Layout k) (index : Nat)
    (values : Args (fun _ => Operand) as) :
    IR.Nbt.Base as → Except Diagnostic (Emitted × Fragment)
  | .arena root => refPath config bank index (root.lookup values) .empty
  | .global ref => do return (⟨[], []⟩, atStorage (← config.global ref))

/-- Resolve the address source retained by the typed operation. Named storage needs no pointer decode. -/
private def address {as : List ObjTy} {k : Nat} (config : Config) (bank : Layout k) (index : Nat)
    (values : Args (fun _ => Operand) as) (root : IR.Nbt.Base as)
    (suffix : IR.Nbt.Path (Scope.Var Unit as .i32)) : Except Diagnostic (Emitted × Fragment) := do
  let (before, target) ← base config bank index values root
  return (before, target.append (selection values suffix))

private def snapshotSource {k : Nat} (config : Config) (bank : Layout k)
    (name : String) (pointer : Operand) (path : Option Fragment)
    (staged : Option Command.StagedValue := none) :
    Except Diagnostic (Emitted × Fragment × Option Fragment × Fragment) := do
  if let some input := Command.stagedPath staged pointer then
    let target := atStorage input
    return (⟨[], []⟩, target, path, target.append (path.getD .empty))
  let input := (← config.workspace).field "nbt_input"
  let load ← Memory.project config bank (name ++ "/input") pointer
    [([.key ⟨"value"⟩], .storage input)] .either
  let load := { load with commands := [.data (.remove input)] ++ load.commands }
  let target := atStorage input
  pure (load, target, path, target.append (path.getD .empty))

private def source {as : List ObjTy} {k : Nat} (config : Config) (bank : Layout k)
    (name : String) (values : Args (fun _ => Operand) as) (value : IR.Nbt.Source as) :
    Except Diagnostic (Emitted × Fragment × Option Fragment × Fragment) := do
  match value with
  | .external target path =>
      let target := receiver values target
      let path := path.map (query values false)
      pure (⟨[], []⟩, target, path, .spaced (target :: path.toList))
  | .value pointer path =>
      snapshotSource config bank name (pointer.lookup values) (path.map (query values true))
  | .reference root path =>
      let (before, target) ← base config bank 0 values root
      let path := selection values path
      pure (before, target, some path, target.append path)

private def publish (config : Config) (workspace : Workspace) (flag result : Score) : List (Command .plain) :=
  match Heap.publish ⟨workspace, config.objective⟩ (.score result) with
  | [] => []
  | command :: rest =>
      [.store .success (.score flag) command,
        requireSuccess flag] ++ rest

private def read {as : List ObjTy} {k : Nat} (config : Config) (bank : Layout k) (name : String)
    (mode : IR.Nbt.ReadMode) (input : IR.Nbt.Source as) (values : Args (fun _ => Operand) as)
    (wanted : Bool) : Except Diagnostic Emitted := do
  let workspace ← config.workspace
  let flag := score config "#nbt_ok"
  let count := score config "#nbt_count"
  let result := score config "#nbt_result"
  let draft := workspace.field "draft"
  let output := Heap.draftValue workspace
  let (before, target, path, selected) ← source config bank name values input
  let initial : Oria.Nbt.Value .compound := match mode with
    | .one => nbt% {tag: 0, payload: []}
    | .all => nbt% {tag: 0, payload: [], value: []}
  let mut emitted := append before ⟨[.data (.setValue draft initial)], []⟩
  let query := Oria.Command.Fragment.spaced [tokens ["data", "get"],
    if mode == .one then selected else target]
  -- A field/index selection is singular. Setting the fresh draft field checks
  -- presence and native copy success in the same command, including zero-valued tags.
  let check : Bool := match input with
    | .reference _ path => mode != .one ||
        (path.check != .available && path.segments.any (fun | .all => true | _ => false))
    | _ => true
  let temporaries := match input with | .reference .. => TemporaryEffect.preserves | _ => .unknown
  if check then
    emitted := append emitted (checked flag (← Command.fragment config bank (name ++ "/check") (some 1)
      query (temporaries := temporaries)))
  if mode == .all then
    match path with
    | none => emitted := append emitted ⟨[.scoreboard (.set count 1)], []⟩
    | some _ =>
        let query := .spaced [tokens ["execute", "if", "data"], selected]
        let probe ← Command.fragment config bank (name ++ "/count") (some 2) query
          { result := some count } (some 1)
        emitted := append emitted (checked flag probe)
  let operation := if mode == .one then tokens ["set", "from"] else tokens ["append", "from"]
  let copy := .spaced [tokens ["data", "modify"], atStorage output, operation, selected]
  let copy := checked flag (← Command.fragment config bank (name ++ "/copy") (some 1)
    copy (temporaries := temporaries))
  let copy := if mode == .all then
      { copy with commands := copy.commands.map (.when .positive (.matches count (.atLeast 1))) }
    else copy
  emitted := append emitted copy
  let finish := if wanted then publish config workspace flag result ++
      [.returnRun (.scoreboard (.get result))]
    else [.returnValue 0]
  pure (append emitted ⟨finish, []⟩)

private def helper (config : Config) (name : String) (body : Emitted) : Except Diagnostic Emitted := do
  let ref ← config.function name
  pure ⟨[.function ref], ⟨.plain, ⟨ref, .plain body.commands.toArray⟩⟩ :: body.helpers⟩

private def capturedHelper {k : Nat} (config : Config) (bank : Layout k) (name : String)
    (out : Vector (Option Place) 2) (body : Emitted) :
    Except Diagnostic Emitted := do
  Command.captureAfter bank out (← helper config name body)

/-- Native source clauses retain the operand's physical home. Allocated registers are
initialized I32 scores; the fixed score provider reads them without staging an IntTag. -/
private def writeSource {k} (config : Config) (bank : Layout k) (name : String)
    (v : IR.Nbt.Write (fun _ => Operand)) (staged : Option Command.StagedValue) :
    Except Diagnostic (Emitted × Fragment) := do
  let direct (f : Fragment) : Emitted × Fragment := (⟨[], []⟩, f)
  match v with
  | .literal value =>
      value.2.checkSnbt.mapError (fun error => .invalidCommandNbt (reprStr error))
      return direct (.spaced [tokens ["value"], .nbt value.2])
  | .i32 (.imm value) => return direct (.spaced [tokens ["value"], .nbt (.int value)])
  | .i32 (.loc (.storage src)) => return direct (.spaced [tokens ["from"], atStorage src])
  | .i32 (.loc (.score src)) =>
      return direct (.spaced [tokens ["compute", "default", "integer"], .nbt src.intProvider])
  | .snapshot ptr | .tagged ptr =>
      let (before, _, _, selected) ← snapshotSource config bank name ptr none staged
      return (before, .spaced [tokens ["from"], selected])
  | .quoted xs =>
      let delim : Fragment := .inline (← Oria.Command.Inline.parse "\"")
      let text := xs.foldl (fun f x => f.append (.hole (.nativeNbt (t := some .string)) x)) delim
      return direct (.spaced [tokens ["value"], text.append delim])

private def modifier (mode : IR.Nbt.Modify) : Fragment :=
  match mode with
  | .set => .token "set"
  | .prepend => .token "prepend"
  | .append | .appendAll => .token "append"

private def inspect (selected : Fragment) (numeric : Bool) : Fragment :=
  .spaced ([tokens ["data", "get"], selected] ++ if numeric then [.i32 1] else [])

/-- Native NBT operations retain the ordinary scalar-word call and result convention. -/
public def emit {as : List ObjTy} {a : ObjTy} {k : Nat} (config : Config) (bank : Layout k)
    (name : String) (op : IR.Nbt.Op as a) (values : Args (fun _ => Transfer.Source Place) as)
    (out : Vector (Option Place) op.width) (staged : Option Command.StagedValue := none) :
    Except Diagnostic Emitted := do
  let workspace ← config.workspace
  let flag := score config "#nbt_ok"
  let result := score config "#nbt_result"
  match (dependent := true) op, values with
  | .newRef _ value, .nil =>
      value.2.checkSnbt.mapError (fun error => .invalidCommandNbt (reprStr error))
      let body : Emitted := ⟨[
        .data (.remove (workspace.field "draft")),
        .store .success (.score flag)
          (.data (.setValue (workspace.field "draft") (nbt% {tag: 0, payload: [], value: $(value)}))),
        requireSuccess flag] ++ publish config workspace flag result ++
        [.returnRun (.scoreboard (.get result))], []⟩
      Command.capture bank out (← helper config name body)
  | .inspectRef root suffix numeric, values =>
      let (address, selected) ← address config bank 0 values root suffix
      let command ← Command.fragment config bank name (some 1) (inspect selected numeric)
        (temporaries := .preserves)
      Command.capture bank out (append address command)
  | .queryRef root suffix q, values =>
      let (before, selected) ← address config bank 0 values root suffix
      let command ← Command.fragment config bank name (some 1)
        (.spaced [tokens ["data", "get"], selected.append (query values true q)]) (temporaries := .preserves)
        (staged := staged)
      Command.capture bank out (append before command)
  | .inspectValue root suffix numeric, values =>
      let pointer := root.lookup values
      let suffix := (suffix.map (query values true)).getD .empty
      if let some path := Command.stagedPath staged pointer then
        let get := inspect ((atStorage path).append suffix) numeric
        return ← Command.capture bank out (← Command.fragment config bank name (some 1) get
          (temporaries := .preserves) (staged := staged))
      let (loaded, original) := Arithmetic.operand bank.scratch[0] pointer
      let mut functions := []
      let mut refs := []
      for persistent in [true, false] do
        let tag := if persistent then "persistent" else "ephemeral"
        let (address, selected) ← refPath config bank 0 pointer suffix persistent
        let command ← Command.fragment config bank (name ++ "/" ++ tag ++ "/query") (some 1)
          (inspect selected numeric) (staged := staged)
        let last :: rest := command.commands.reverse | throw (.unsupportedMachineLowering .anonymous)
        let f ← config.function (name ++ "/" ++ tag)
        functions := functions ++ [⟨.plain, ⟨f, .plain
          (address.commands ++ rest.reverse ++ [Command.returnRun last]).toArray⟩⟩] ++ command.helpers
        refs := refs ++ [f]
      let [p, e] := refs | throw (.unsupportedMachineLowering .anonymous)
      let body : Emitted := ⟨loaded ++ [
        .when .positive (.matches original (.atLeast 1)) (.returnRun (.function p)),
        .returnRun (.function e)], functions⟩
      capturedHelper config bank name out body
  | .putRef root suffix v mode, values =>
      let (addr, dst) ← address config bank 0 values root suffix
      let (prep, src) ← writeSource config bank name (v.map (fun x => x.lookup values)) staged
      let cmd ← Command.fragment config bank name (some 1)
        (.spaced [tokens ["data", "modify"], dst, modifier mode, src]) (temporaries := .preserves)
        (staged := staged)
      Command.captureAfter bank #v[out[0]'(by simp [IR.Nbt.Op.width]), none] (append (append addr prep) cmd)
  | .copyRef dst p src q mode, values =>
      let (da, target) ← address config bank 0 values dst p
      let (sa, source) ← address config bank 1 values src q
      let source := if mode == .appendAll then source.append (.token "[]") else source
      let cmd ← Command.fragment config bank name (some 1)
        (.spaced [tokens ["data", "modify"], target, modifier mode, .token "from", source]) (temporaries := .preserves)
      Command.captureAfter bank #v[out[0]'(by simp [IR.Nbt.Op.width]), none] (append (append da sa) cmd)
  | .removeRef root p i, values =>
      let (before, target) ← address config bank 0 values root p
      let item := target.append <| (Oria.Command.Fragment.token "[").append <|
        (Oria.Command.Fragment.hole .i32 (i.lookup values)).append (.token "]")
      let cmd ← Command.fragment config bank name (some 1) (.spaced [tokens ["data", "remove"], item]) (temporaries := .preserves)
      Command.captureAfter bank #v[out[0]'(by simp [IR.Nbt.Op.width]), none] (append before cmd)
  | .sliceRef dst p src q range, values =>
      let (da, target) ← address config bank 0 values dst p
      let (sa, source) ← address config bank 1 values src q
      let index (i : IR.Nbt.V _ .i32) : Fragment := .hole .i32 (i.lookup values)
      let bounds := match range with | .all => [] | .from x => [index x] | .between x y => [index x, index y]
      let cmd ← Command.fragment config bank name (some 1)
        (.spaced ([tokens ["data", "modify"], target, tokens ["set", "string"], source] ++ bounds)) (temporaries := .preserves)
      Command.captureAfter bank #v[out[0]'(by simp [IR.Nbt.Op.width]), none] (append (append da sa) cmd)
  | .exportRef root suffix target dest, values =>
      let (address, source) ← address config bank 0 values root suffix
      let dest := .spaced [receiver values target, query values false dest]
      let write ← Command.fragment config bank name target.cost
        (.spaced [tokens ["data", "modify"], dest, tokens ["set", "from"], source])
      Command.captureAfter bank #v[out[0]'(by simp [IR.Nbt.Op.width]), none] (append address write)
  | .forget, .cons value .nil =>
      pure ⟨(out[0]'(by simp [IR.Nbt.Op.width])).toList.map
        (fun target => Stack.move ⟨target, value⟩), []⟩
  | .literal value, .nil =>
      value.checkSnbt.mapError (fun error => .invalidCommandNbt (reprStr error))
      let some target := out[0]'(by simp [IR.Nbt.Op.width]) | return ⟨[], []⟩
      let initial := nbt% {tag: 0, payload: [], value: $(value)}
      let body : Emitted := ⟨[
        .data (.remove (workspace.field "draft")),
        .store .success (.score flag) (.data (.setValue (workspace.field "draft") initial)),
        requireSuccess flag] ++ publish config workspace flag result ++
        [.returnRun (.scoreboard (.get result))], []⟩
      let emitted ← helper config name body
      let emitted ← Command.capture bank #v[some (.score flag), some target] emitted
      pure { emitted with commands := emitted.commands ++ [
        .when .negative (.matches flag (.exact 1))
          (.scoreboard (.set (score config "#panic") 1)), requireSuccess flag] }
  | .integer, .cons value .nil =>
      let some target := out[0] | return ⟨[], []⟩
      let initial := nbt% {tag: 0, payload: [], value: 0}
      let draft := workspace.field "draft"
      pure ⟨[.data (.setValue draft initial),
        Stack.move ⟨.storage (Heap.draftValue workspace), value⟩] ++
        Heap.publish ⟨workspace, config.objective⟩ target, []⟩
  | .read mode input, values =>
      let body ← read config bank name mode input values
        (out[1]'(by simp [IR.Nbt.Op.width])).isSome
      capturedHelper config bank name out body
  | .write target path pointer, values =>
      let pointer := pointer.lookup values
      let (load, input) ← match Command.stagedPath staged pointer with
        | some path => pure (⟨[], []⟩, path)
        | none => do
          let input := workspace.field "nbt_input"
          let load ← Memory.project config bank (name ++ "/input") pointer
            [([.key ⟨"value"⟩], .storage input)] .either
          pure (load, input)
      let command ← Command.fragment config bank (name ++ "/write") target.cost
        (.spaced [tokens ["data", "modify"], receiver values target, query values false path,
          tokens ["set", "from"], atStorage input]) (staged := staged)
      Command.capture bank out (append load command)

end Oria.Lower.DP121.Nbt
