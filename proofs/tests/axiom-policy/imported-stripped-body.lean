module

meta import AxiomPolicyFixtures.FreshProvider
import AxiomPolicyFixtures.StrippedRoot

open Lean Elab Command

namespace AxiomPolicyFixtures.ImportedStrippedBody

run_cmd do
  let env ← getEnv
  let dependencyName := `AxiomPolicyFixtures.StrippedBase.witness
  let capabilityName := `AxiomPolicyFixtures.StrippedBase.capability
  match env.checked.get.find? dependencyName with
  | some (.defnInfo _) | some (.thmInfo _) | some (.opaqueInfo _) =>
      throwError "fixture did not erase the privately imported definition body"
  | _ => pure ()
  let actual ← FreshProvider.collectAxioms ``StrippedBody.exposed
  unless actual == #[capabilityName] do
    throwError m!"stripped-body mismatch: expected {[capabilityName]}, actual {actual}"

end AxiomPolicyFixtures.ImportedStrippedBody
