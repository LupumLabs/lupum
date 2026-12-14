import AxiomPolicyFixtures.Provider
import Batteries.Tactic.Alias

namespace AxiomPolicyFixtures

alias declarationAlias := AliasPrimary.unique

alias ⟨declarationForward, declarationReverse⟩ := AliasPrimary.equivalence

example : True → True ∧ True := declarationForward

example : True ∧ True → True := declarationReverse

run_cmd do
  assertDeclaredAliasAxioms ``declarationAlias
    `AxiomPolicyFixtures.declarationAlias #[``externalTruth]
  assertDeclaredAliasAxioms ``declarationForward
    `AxiomPolicyFixtures.declarationForward #[``externalTruth]
  assertDeclaredAliasAxioms ``declarationReverse
    `AxiomPolicyFixtures.declarationReverse #[``externalTruth]

end AxiomPolicyFixtures
