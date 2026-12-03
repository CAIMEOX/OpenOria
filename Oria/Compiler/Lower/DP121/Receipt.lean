module

public import Oria.Compiler.Lower.DP121.Emit

set_option doc.verso true
set_option linter.missingDocs true

namespace Oria.Lower.DP121.Receipt
open Oria.Target.DP121

private def leaf {m : Mode} : Command m → Bool
  | .data _ | .scoreboard _ | .commandLimit => true
  | .native f => Piece.singleReceipt f.pieces
  | .invoke f => Piece.singleReceipt f.pieces
  | _ => false

-- Is every exit a delivery to the *function caller*? A non-returning line
-- continues with 'tail'. A conditional return must work on both alternatives.
private def exits {m : Mode} (tail : Bool) : Command m → Bool
  | .returnValue _ | .returnFail => true
  | .returnRun c => leaf c
  | .store _ _ c => exits tail c
  | .when _ _ c => tail && exits tail c
  | .invoke f => tail && Piece.singleReceipt f.pieces
  | .native f => tail && Piece.singleReceipt f.pieces
  | .execute .. => false
  | _ => tail

private def returns {k : FunctionKind} : FunctionBody k → Bool
  | .plain cs => cs.foldr (fun c tail => exits tail c) false
  | .macro ls => ls.foldr (fun l tail => match l with
      | .static c => exits tail c | .macro l => exits tail l.command) false

/-- Sufficient structural condition for both demanded stores to receive a callback
in a single command context. A linked helper is checked in its own call mode;
failed instantiation of a direct macro invocation also supplies a failure receipt. -/
public def guaranteed {m : Mode} (helpers : List PackedFunction) : Command m → Bool
  | .function f => helpers.any fun ⟨_, d⟩ => d.ref.id.render == f.id.render && returns d.body
  | .functionWithStorage f _ => helpers.any fun ⟨_, d⟩ => d.ref.id.render == f.id.render && returns d.body
  | .store _ _ c => guaranteed helpers c
  | c => leaf c

/-- Execute the captured command once. Observable channels start at zero when
the native command may complete without notifying its callback. -/
public def capture {m : Mode} (outputs : Capture) (helpers : List PackedFunction)
    (command : Command m) : List (Command m) :=
  let initial := if guaranteed helpers command then [] else
    (outputs.success.toList ++ outputs.result.toList).map fun s => Command.scoreboard (.set s 0)
  initial ++ [outputs.wrap command]

end Oria.Lower.DP121.Receipt
