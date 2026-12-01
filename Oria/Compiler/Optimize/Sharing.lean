module

public import Oria.IR.DP121.Program
import Oria.IR.DP121.Transform
import Oria.IR.DP121.Pretty
import Std.Data.HashMap.Basic
import Std.Data.HashSet.Basic

namespace Oria.Optimize.Sharing

open Oria.Datapack Oria.Target.DP121

private abbrev Definition := (kind : FunctionKind) × FunctionDef kind
private abbrev Alias := Std.HashMap String FunctionId

/-- Public entries and tag dispatchers retain their externally referenced resource identities. -/
private def shareable (id : FunctionId) : Bool :=
  decide id.path.Internal && id.path.val != "__oria/load" && id.path.val != "__oria/tick"

private def rename (aliases : Alias) {k : FunctionKind} (ref : FunctionRef k) : FunctionRef k :=
  .ofId (aliases.getD ref.id.render ref.id)

/- The rendered key establishes byte equality. Contracts consumed by subsequent
passes also have to agree, including the position of a native fragment under wrappers. -/
private def sameCommand {m : Mode} : Command m → Command m → Bool
  | .when _ _ x, .when _ _ y | .store _ _ x, .store _ _ y | .returnRun x, .returnRun y =>
      sameCommand x y
  | .invoke a, .invoke b => a.resolved.resolved.decl.cost == b.resolved.resolved.decl.cost
  | .native a, .native b => a.cost == b.cost && a.temporaries == b.temporaries
  | .functionWithStorage (schema := a) .., .functionWithStorage (schema := b) .. => decide (a = b)
  | .scoreboard _, .scoreboard _ | .data _, .data _ | .function _, .function _
  | .schedule _, .schedule _ | .execute .., .execute .. | .commandLimit, .commandLimit
  | .returnFail, .returnFail | .returnValue _, .returnValue _ => true
  | _, _ => false

private def sameContracts {k : FunctionKind} : FunctionBody k → FunctionBody k → Bool
  | .plain xs, .plain ys => xs.isEqv ys sameCommand
  | .macro xs, .macro ys => xs.isEqv ys fun a b => match a, b with
    | .static x, .static y => sameCommand x y
    | .macro x, .macro y => sameCommand x.command y.command
    | _, _ => false

/- The existing DP121 renderer supplies exact command bytes. Schema equality remains an
   independent condition: identical $(p0) text can have different typed field contracts.
   Calls are rewritten in the structured IR, never by replacing text in rendered commands. -/
private def step (definitions : Array Definition) (fixed : Std.HashSet String) : Array Definition := Id.run do
  let mut known : Std.HashMap String (List Definition) := {}
  let mut aliases : Alias := {}
  for ⟨kind, definition⟩ in definitions do
    if shareable definition.ref.id && !fixed.contains definition.ref.id.render then
      let key := definition.body.pretty 120
      let candidates := known.getD key []
      match candidates.find? (fun ⟨k, d⟩ =>
        if h : k = kind then sameContracts (h ▸ d.body) definition.body else false) with
      | some ⟨_, d⟩ => aliases := aliases.insert definition.ref.id.render d.ref.id
      | none => known := known.insert key (⟨kind, definition⟩ :: candidates)
  return definitions.filterMap fun ⟨kind, definition⟩ =>
    if aliases.contains definition.ref.id.render then none
    else some ⟨kind, { definition with body := definition.body.mapFunctions (rename aliases) }⟩

/-- Intern private definitions by exact emitted body and call kind. Revisit callers after
renaming exposes further sharing; each nonterminal round strictly reduces the file count. -/
public def run (definitions : Array ((kind : FunctionKind) × FunctionDef kind))
    (fixed : Std.HashSet String := {}) :
    Array ((kind : FunctionKind) × FunctionDef kind) :=
  let next := step definitions fixed
  if _h : next.size < definitions.size then run next fixed else next
termination_by definitions.size

end Oria.Optimize.Sharing
