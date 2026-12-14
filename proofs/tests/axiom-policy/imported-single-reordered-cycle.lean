import AxiomPolicyFixtures.Provider

namespace AxiomPolicyFixtures.ImportedSingleReorderedCycle

run_cmd do
  assertExactAxioms ``CarrierReordered.plain #[``capability]
  assertBuiltinExactAxioms ``CarrierReordered.plain #[``capability]

end AxiomPolicyFixtures.ImportedSingleReorderedCycle
