import AxiomPolicyFixtures.GeneratedAttributes

open AxiomPolicyFixtures

run_cmd do
  assertExactAxioms ``GeneratedAttributes.GeneratedStructure
    #[``GeneratedAttributes.structureCapability]
  assertBuiltinExactAxioms ``GeneratedAttributes.GeneratedStructure
    #[``GeneratedAttributes.structureCapability]
