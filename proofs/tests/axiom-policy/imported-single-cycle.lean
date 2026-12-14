import AxiomPolicyFixtures.Provider

namespace AxiomPolicyFixtures.ImportedSingleCycle

run_cmd do
  assertExactAxioms ``Carrier.plain #[``capability]
  assertBuiltinExactAxioms ``Carrier.plain #[``capability]

end AxiomPolicyFixtures.ImportedSingleCycle
