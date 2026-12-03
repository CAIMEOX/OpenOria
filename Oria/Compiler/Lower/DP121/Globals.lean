module

public import Oria.Compiler.Lower.DP121.Emit
import Oria.IR.Common.Json
import Lean.Data.Json.Printer

namespace Oria.Lower.DP121.Globals

open Oria Oria.Target.DP121

/-- Native schema identity is independent of registration order and initializer contents. -/
private def manifest (globals : Array (IR.Nbt.GlobalDecl × StoragePath)) : String :=
  let roots := globals.map fun (decl, target) =>
    Lean.Json.mkObj [("storage", .str target.storage.text),
      ("path", .str (decl.ref.path.format.pretty 120)), ("schema", Lean.toJson decl.ref.schema)]
  (Lean.Json.arr (roots.qsort fun a b => a.compress < b.compress)).compress

private def requireStatus (status panic : Score) (n : Int32) : List (Command .plain) := [
  .when .negative (.matches status (.exact n)) (.scoreboard (.set panic 1)),
  .when .negative (.matches status (.exact n)) .returnFail]

-- Both storage media have first-install seeds and matching-schema checks.
-- Their manifest locations are independent, including an installation that adds scores.
private def guarded (config : Config) (family : String) (schema : StoragePath) (expected : String)
    (seeds present : List (Command .plain)) : Except Diagnostic Emitted := do
  let memory ← config.memory
  let load ← config.function (family ++ "/load")
  let fresh ← config.function (family ++ "/fresh")
  let check ← config.function (family ++ "/check")
  let ready : Score := ⟨.ofToken "#ready", config.objective⟩
  let panic : Score := ⟨.ofToken "#panic", config.objective⟩
  let status : Score := ⟨.ofToken "#global_ok", config.objective⟩
  let scratch : StoragePath := ⟨memory.runtime, .key "schema_check"⟩
  let loadBody : List (Command .plain) := [
    .when .negative (.matches ready (.exact 1)) .returnFail,
    .scoreboard (.set panic 0), .scoreboard (.set ready 0),
    .store .success (.score status) (.data (.get schema)),
    .when .negative (.matches status (.exact 1)) (.returnRun (.function fresh)),
    .returnRun (.function check)]
  let freshBody := seeds ++ [Command.data (.setValue schema (.string expected)),
    .scoreboard (.set ready 1), .returnValue 0]
  let checkBody := [Command.data (.setFrom scratch schema),
    .store .success (.score status) (.data (.setValue scratch (.string expected))),
    .data (.remove scratch)] ++ requireStatus status panic 0 ++ present ++ [
    .scoreboard (.set ready 1), .returnValue 0]
  return ⟨[.function load], [⟨.plain, ⟨load, .plain loadBody.toArray⟩⟩,
    ⟨.plain, ⟨fresh, .plain freshBody.toArray⟩⟩, ⟨.plain, ⟨check, .plain checkBody.toArray⟩⟩]⟩

private def documents (config : Config) : Except Diagnostic Emitted := do
  if config.globals.isEmpty then return ⟨[], []⟩
  let memory ← config.memory
  let globals ← config.globals.mapM fun decl => return (decl, ← config.global decl.ref)
  let status : Score := ⟨.ofToken "#global_ok", config.objective⟩
  let panic : Score := ⟨.ofToken "#panic", config.objective⟩
  let seeds := globals.toList.flatMap fun (decl, target) =>
    [.data (.remove target),
      .store .success (.score status) (.data (.setValue target decl.initial.2))] ++ requireStatus status panic 1
  let present := globals.toList.flatMap fun (_, target) =>
    [.store .success (.score status) (.data (.get target))] ++ requireStatus status panic 1
  guarded config "__oria/globals" ⟨memory.storage, .key "globals"⟩ (manifest globals) seeds present

private def tables (config : Config) : Except Diagnostic Emitted := do
  if config.scores.isEmpty then return ⟨[], []⟩
  let memory ← config.memory
  let panic : Score := ⟨.ofToken "#panic", config.objective⟩
  let mut seeds := []
  let mut check := []
  let mut constants := []
  for t in config.scores do
    for (v, i) in t.initial.zipIdx do
      let cell := config.cell ⟨t.name, i⟩
      let set := Command.scoreboard (mode := .plain) (.set cell v)
      match t.access with
      | .constant => constants := set :: constants
      | .mutable =>
        seeds := set :: seeds
        let present := ScoreCondition.matches cell (.atLeast (-2147483648))
        check := Command.when .negative present .returnFail ::
          .when .negative present (.scoreboard (.set panic 1)) :: check
  let rows := config.scores.map fun t => Lean.Json.arr #[
    .str t.name.render, .str (match t.access with | .mutable => "mutable" | .constant => "constant"), Lean.toJson t.initial.size]
  let schema := (Lean.Json.arr #[.str config.objective.token.text,
    .arr (rows.qsort fun x y => x.compress < y.compress)]).compress
  guarded config "__oria/scores" ⟨memory.storage, .key "scores"⟩ schema
    (seeds.reverse ++ constants.reverse) (check.reverse ++ constants.reverse)

/-- Initialize both kinds of owned global before callbacks. Reloading validates the
schema, retains mutable contents, and reinstalls declared constant words. -/
public def generate (config : Config) : Except Diagnostic Emitted := do
  let docs ← documents config
  let scores ← tables config
  return ⟨docs.commands ++ scores.commands, docs.helpers ++ scores.helpers⟩

end Oria.Lower.DP121.Globals
