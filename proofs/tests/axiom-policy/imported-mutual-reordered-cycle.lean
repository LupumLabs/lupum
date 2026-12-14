import AxiomPolicyFixtures.Provider

namespace AxiomPolicyFixtures.ImportedMutualReorderedCycle

run_cmd do
  assertExactAxioms ``RightReordered.plain #[``capability]
  assertBuiltinExactAxioms ``RightReordered.plain #[``capability]

end AxiomPolicyFixtures.ImportedMutualReorderedCycle
