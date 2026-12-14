import AxiomPolicyFixtures.Provider

namespace AxiomPolicyFixtures.ImportedMutualLeftCycle

run_cmd do
  assertExactAxioms ``Left.fromRight #[``capability]
  assertBuiltinExactAxioms ``Left.fromRight #[``capability]

end AxiomPolicyFixtures.ImportedMutualLeftCycle
