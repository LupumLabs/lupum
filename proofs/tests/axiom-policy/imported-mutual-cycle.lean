import AxiomPolicyFixtures.Provider

namespace AxiomPolicyFixtures.ImportedMutualCycle

run_cmd do
  assertExactAxioms ``Right.plain #[``capability]
  assertBuiltinExactAxioms ``Right.plain #[``capability]

end AxiomPolicyFixtures.ImportedMutualCycle
