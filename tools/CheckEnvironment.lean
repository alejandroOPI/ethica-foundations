import Lean
import Ethica
open Lean in
run_cmd do
  let env ← getEnv
  let mut proofs : Nat := 0
  for (n, info) in env.constants do
    let name := privateToUserName n
    unless (`Ethica).isPrefixOf name do continue
    if let .axiomInfo _ := info then throwError "Unexpected axiom {name}"
    if let .thmInfo _ := info then proofs := proofs + 1
    if let some value := info.value? true then
      if value.getUsedConstants.contains ``sorryAx then throwError "Sorry in {name}"
  logInfo m!"Checked Ethica namespace including generated declarations. {proofs} theorem constants."
