import AxiomPolicyFixtures.Provider

namespace AxiomPolicyFixtures.ImportedCyclicReachable

run_cmd do
  assertExactAxioms ``Carrier #[``capability]
  assertExactAxioms ``Carrier.carries #[``capability]
  assertExactAxioms ``Carrier.rec #[``capability]
  assertExactAxioms ``CarrierReordered #[``capability]
  assertExactAxioms ``CarrierReordered.carries #[``capability]
  assertExactAxioms ``CarrierReordered.rec #[``capability]
  assertExactAxioms ``Left #[``capability]
  assertExactAxioms ``Left.carries #[``capability]
  assertExactAxioms ``Left.rec #[``capability]
  assertExactAxioms ``Right #[``capability]
  assertExactAxioms ``Right.fromLeft #[``capability]
  assertExactAxioms ``Right.rec #[``capability]
  assertExactAxioms ``LeftReordered #[``capability]
  assertExactAxioms ``LeftReordered.carries #[``capability]
  assertExactAxioms ``LeftReordered.fromRight #[``capability]
  assertExactAxioms ``LeftReordered.rec #[``capability]
  assertExactAxioms ``RightReordered #[``capability]
  assertExactAxioms ``RightReordered.fromLeft #[``capability]
  assertExactAxioms ``RightReordered.rec #[``capability]
  assertExactAxioms ``plainCarrier #[``capability]
  assertExactAxioms ``plainCarrierExists #[``capability]
  assertExactAxioms ``plainRight #[``capability]

end AxiomPolicyFixtures.ImportedCyclicReachable
