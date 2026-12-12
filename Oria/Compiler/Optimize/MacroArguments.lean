module

public import Oria.IR.DP121.Program
import Oria.Compiler.Lower.DP121.Stack
import Std.Data.HashSet.Basic

namespace Oria.Optimize.MacroArguments

open Oria.Target.DP121 Oria.Lower.DP121

private abbrev Definition := (kind : FunctionKind) × FunctionDef kind
private inductive Fact where
  | argument (path : StoragePath) (value : Transfer.Source Place)
  | address (target : Score) (op : Oria.Command.ScoreOp) (pointer : Score)
  deriving BEq

private abbrev Cache := List Fact
private abbrev Known := Std.HashSet String

private def segments (path : StoragePath) : List Nbt.PathSegment :=
  path.path.head :: path.path.tail

private def separateKeys : List Nbt.PathSegment → List Nbt.PathSegment → Bool
  | .key a :: as, .key b :: bs => a != b || separateKeys as bs
  | _, _ => false

private def separate (a b : StoragePath) : Bool :=
  a.storage != b.storage || separateKeys (segments a) (segments b)

private def inside (base path : StoragePath) : Bool :=
  base.storage == path.storage && (segments base).isPrefixOf (segments path)

private def parameter (workspace : Workspace) (path : StoragePath) : Bool :=
  let compound := workspace.field "macro"
  inside compound path &&
    match (segments path).drop (segments compound).length with | [.key _] => true | _ => false

private def temporary (workspace : Workspace) (path : StoragePath) : Bool :=
  !separate (workspace.field "macro") path || !separate (workspace.field "stack") path

private def base {m : Mode} : DataPath m → StoragePath
  | .static path | .index path .. | .key path .. => path

private def preservesData {m : Mode} (workspace : Workspace) : DataCommand m → Bool
  | .get _ => true
  | .setValue p _ | .setFromScore p _ | .setFrom p _ | .appendValue p _ | .appendFrom p _ | .remove p =>
      !temporary workspace (base p)

private def preserves {m : Mode} (workspace : Workspace) (known : Known) : Command m → Bool
  | .scoreboard (.get _) => true
  | .scoreboard _ => false
  | .data op => preservesData workspace op
  | .native value => value.temporaries == .preserves
  | .function ref | .functionWithStorage ref _ => known.contains ref.id.render
  | .when _ _ inner | .returnRun inner => preserves workspace known inner
  | .store _ (.storageI32 path) inner =>
      !temporary workspace path && preserves workspace known inner
  | .returnValue _ | .returnFail => true
  | _ => false

private def preservesBody {k : FunctionKind} (workspace : Workspace) (known : Known) :
    FunctionBody k → Bool
  | .plain commands => commands.all (preserves workspace known)
  | .macro lines => lines.all fun
      | .static command => preserves workspace known command
      | .macro line => preserves workspace known line.command

private def summaries (workspace : Workspace) (definitions : Array Definition) (opaqueCalls : Known) : Known := Id.run do
  let mut known : Known := {}
  let mut changed := true
  while changed do
    let old := known.size
    for ⟨_, d⟩ in definitions do
      if !opaqueCalls.contains d.ref.id.render && preservesBody workspace known d.body then
        known := known.insert d.ref.id.render
    changed := old != known.size
  return known

private def score (target : Score) (cache : Cache) : Cache :=
  cache.filter fun
    | .argument _ value => value != .loc (.score target)
    | .address dst _ ptr => dst != target && ptr != target

private def write (workspace : Workspace) (target : StoragePath) (cache : Cache) : Cache :=
  cache.filter fun
    | .address .. => true
    | .argument path value =>
      (if parameter workspace target then path != target else separate path target) &&
        match value with
        | .loc (.storage source) => separate source target
        | _ => true

private def touch (workspace : Workspace) (known : Known) (cache : Cache) : Command .plain → Cache
  | .scoreboard (.get _) => cache
  | .scoreboard (.set target _) | .scoreboard (.add target ..) | .scoreboard (.remove target ..) =>
      score target cache
  | .scoreboard (.operation target op source) =>
      let cache := score target cache
      if op == .swap then score source cache else cache
  | .scoreboard (.objectiveAdd _) => []
  | .data (.get _) => cache
  | .data (.setValue (.static p) _) | .data (.setFromScore (.static p) _) | .data (.setFrom (.static p) _) |
      .data (.appendValue (.static p) _) | .data (.appendFrom (.static p) _) |
      .data (.remove (.static p)) => write workspace p cache
  | .when _ _ (.returnRun _) | .when _ _ (.returnValue _) | .when _ _ .returnFail => cache
  | .when _ _ inner | .returnRun inner => touch workspace known cache inner
  | .store _ (.score target) inner => score target (touch workspace known cache inner)
  | .store _ (.storageI32 target) inner => write workspace target (touch workspace known cache inner)
  | command => if preserves workspace known command then cache else []

/-- Only compiler-owned scalar argument stores are candidates. Native NBT arguments
retain their copy semantics; frame sources are invalidated by every stack mutation. -/
private def preparation (workspace : Workspace) : Command .plain → Option (StoragePath × Transfer.Source Place)
  | .store .result (.storageI32 target) (.scoreboard (.get source)) | .data (.setFromScore (.static target) source) =>
      if parameter workspace target then some (target, .loc (.score source)) else none
  | .data (.setValue (.static target) (.int value)) =>
      if parameter workspace target then some (target, .imm value) else none
  | .data (.setFrom (.static target) (.static source)) =>
      if parameter workspace target && inside (workspace.field "stack") source then
        some (target, .loc (.storage source))
      else none
  | _ => none

-- Nbt.refPath lowers an arena or persistent pointer to -1 minus/plus the
-- pointer. Treat the pair as one assignment so a redundant decode also keeps
-- the fact that the matching macro field already contains the address.
private def address? : Command .plain → List (Command .plain) → Option (Score × Oria.Command.ScoreOp × Score)
  | .scoreboard (.set dst initial), .scoreboard (.operation target op pointer) :: _ => do
    guard (initial == -1 && dst == target && dst != pointer && (op == .subtract || op == .add))
    guard (dst.holder == Layout.nbtAddress 0 || dst.holder == Layout.nbtAddress 1)
    return (dst, op, pointer)
  | _, _ => none

private def rewrite (workspace : Workspace) (known : Known) (commands : Array (Command .plain)) :
    Array (Command .plain) := Id.run do
  let some last := commands.back? | return #[]
  let mut cache : Cache := []
  let mut result := #[]
  let mut pending := commands.pop.toList
  while let command :: rest := pending do
    pending := rest
    if let some (dst, op, ptr) := address? command rest then
      pending := rest.tail
      let fact := Fact.address dst op ptr
      if cache.contains fact then continue
      cache := fact :: score dst cache
      result := (result.push command).push (.scoreboard (.operation dst op ptr))
      continue
    let mut emitted := command
    if let some entry := preparation workspace command then
      let fact := Fact.argument entry.1 entry.2
      if cache.contains fact then continue
      if let .loc (.score source) := entry.2 then
        emitted := .data (.setFromScore entry.1 source)
      cache := fact :: touch workspace known cache emitted
    else cache := touch workspace known cache command
    result := result.push emitted
  return result.push last

/-- Reuse prepared scalar fields within each linearized target function. Lowering supplies
native temporary effects; unknown calls, source writes, stack changes, and macro overwrites
invalidate facts. Capture destinations remain ordinary writes, including on failure. -/
public def run (workspace : Workspace)
    (definitions : Array ((kind : FunctionKind) × FunctionDef kind))
    (opaqueCalls : Std.HashSet String := {}) :
    Array ((kind : FunctionKind) × FunctionDef kind) :=
  let known := summaries workspace definitions opaqueCalls
  definitions.map fun ⟨kind, d⟩ =>
    match kind, d.body with
    | .plain, .plain commands => ⟨.plain, {d with body := .plain (rewrite workspace known commands)}⟩
    | .macro schema, _ => ⟨.macro schema, d⟩

end Oria.Optimize.MacroArguments
