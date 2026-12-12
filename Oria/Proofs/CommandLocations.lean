module

import Oria.Compiler.Lower.DP121.Command
import Oria.IR.DP121.Pretty
meta import Oria.Compiler.Lower.DP121.Command
meta import Oria.IR.DP121.Pretty

namespace Oria.Proofs.CommandLocations

open Oria Oria.Lower.DP121 Oria.Target.DP121

private def check : Except Diagnostic Bool := do
  let bank ← Layout.allocate (.ofString "command.oria") 0
  let target := Stack.slot ⟨.ofString "command:runtime", none⟩ .current .locals 0
  let captured ← Command.capture bank #v[some (.storage target), none]
    ⟨[.scoreboard (.get bank.scratch[0])], []⟩
  let [.store .success (.score flag) (.scoreboard (.get source)),
      .store .result (.storageI32 dst) (.scoreboard (.get result))] := captured.commands | return false
  return source == bank.scratch[0] && flag == bank.scratch[2] && result == flag && dst == target

#guard check.toOption == some true

end Oria.Proofs.CommandLocations
