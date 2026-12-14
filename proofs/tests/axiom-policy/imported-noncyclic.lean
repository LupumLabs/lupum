import AxiomPolicyFixtures.DeclarationAlias
import AxiomPolicyFixtures.GeneratedAttributes

namespace AxiomPolicyFixtures.ImportedNoncyclic

example : True → True ∧ True := declarationForward

example : True ∧ True → True := declarationReverse

run_cmd do
  assertExactAxioms ``axiomFree #[]
  assertExactAxioms ``axiomFreeDefinition #[]
  assertExactAxioms ``usesPropext #[``propext]
  assertExactAxioms ``usesChoice #[``Classical.choice]
  assertExactAxioms ``usesQuotSound #[``Quot.sound]
  assertExactAxioms ``usesSorryAx #[``sorryAx]
  assertExactAxioms ``externalTruth #[``externalTruth]
  assertExactAxioms ``secondaryTruth #[``secondaryTruth]
  assertExactAxioms ``AliasPrimary.equivalence #[``externalTruth]
  assertDeclaredAliasAxioms ``declarationAlias
    `AxiomPolicyFixtures.declarationAlias #[``externalTruth]
  assertDeclaredAliasAxioms ``declarationForward
    `AxiomPolicyFixtures.declarationForward #[``externalTruth]
  assertDeclaredAliasAxioms ``declarationReverse
    `AxiomPolicyFixtures.declarationReverse #[``externalTruth]
  assertUniqueAliasAxioms `AxiomPolicyFixtures.ExportedAliases.unique
    ``AliasPrimary.unique #[``externalTruth]
  assertExactAxioms ``AliasPrimary.shared #[``externalTruth]
  assertExactAxioms ``AliasSecondary.shared #[``secondaryTruth]
  assertOverloadedAliasRejected `AxiomPolicyFixtures.ExportedAliases.shared
    [``AliasPrimary.shared, ``AliasSecondary.shared]
  assertExactAxioms ``throughPrivateHelperChain #[``externalTruth]
  assertExactAxioms ``privateTruthName #[]
  assertExactAxioms ``throughPrivateAxiomChain #[privateTruthName]
  assertExactAxioms ``axiomFreeOpaque #[]
  assertExactAxioms ``capabilityOpaque #[``externalTruth]
  assertExactAxioms ``axiomWithDependency #[``axiomWithDependency, ``dependency]
  assertExactAxioms ``privateAxiomWithDependencyName #[]
  assertExactAxioms ``throughPrivateDependentAxiomChain
    #[``dependency, privateAxiomWithDependencyName]
  assertExactAxioms ``usesCapabilityTwice #[``externalTruth]
  assertExactAxioms ``GeneratedAttributes.GeneratedStructure.mk
    #[``GeneratedAttributes.structureCapability]
  assertExactAxioms ``GeneratedAttributes.GeneratedStructure.ext
    #[``GeneratedAttributes.structureCapability]
  assertExactAxioms ``GeneratedAttributes.GeneratedStructure.ext_iff
    #[``GeneratedAttributes.structureCapability]
  assertExactAxioms ``GeneratedAttributes.ExtCarrier.ext
    #[``GeneratedAttributes.extCarrierEq]
  assertExactAxioms ``GeneratedAttributes.ExtCarrier.ext_iff
    #[``GeneratedAttributes.extCarrierEq]
  assertExactAxioms ``GeneratedAttributes.generatedProjection
    #[``GeneratedAttributes.projectionValue]
  assertExactAxioms ``GeneratedAttributes.generatedProjection_first
    #[``GeneratedAttributes.projectionValue]
  assertExactAxioms ``GeneratedAttributes.generatedProjection_second
    #[``GeneratedAttributes.projectionValue]
  assertExactAxioms ``GeneratedAttributes.generatedComposition
    #[``GeneratedAttributes.compositionEq]
  assertExactAxioms ``GeneratedAttributes.generatedComposition_assoc
    #[``Quot.sound, ``GeneratedAttributes.compositionEq]

end AxiomPolicyFixtures.ImportedNoncyclic
