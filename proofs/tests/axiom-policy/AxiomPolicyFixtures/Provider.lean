import AxiomPolicyFixtures.FreshProvider

namespace AxiomPolicyFixtures

open Lean Elab Command

def assertExactAxioms (target : Name) (expected : Array Name) : CommandElabM Unit := do
  let actual ← FreshProvider.collectAxioms target
  unless actual == expected do
    throwError m!"axiom-provider mismatch for '{target}': expected {expected}, actual {actual}"

def assertBuiltinExactAxioms (target : Name) (expected : Array Name) : CommandElabM Unit := do
  let actual ← Lean.collectAxioms target
  unless actual == expected do
    throwError m!"builtin axiom-provider mismatch for '{target}': expected {expected}, actual {actual}"

def assertDeclaredAliasAxioms (resolved declared : Name) (expected : Array Name) :
    CommandElabM Unit := do
  unless resolved == declared do
    throwError m!"declaration-alias mismatch: expected '{declared}', actual '{resolved}'"
  assertExactAxioms declared expected

private def uniqueAliasTarget? : List Name → Option Name
  | [target] => some target
  | _ => none

def assertUniqueAliasAxioms (alias target : Name) (expected : Array Name) :
    CommandElabM Unit := do
  let targets := Lean.getAliases (← getEnv) alias false
  match uniqueAliasTarget? targets with
  | some actualTarget =>
      unless actualTarget == target do
        throwError m!"alias-provider mismatch for '{alias}': expected '{target}', actual '{actualTarget}'"
      assertExactAxioms actualTarget expected
  | none =>
      throwError m!"alias-provider mismatch for '{alias}': expected one target, actual {targets}"

def assertOverloadedAliasRejected (alias : Name) (expected : List Name) :
    CommandElabM Unit := do
  let actual := Lean.getAliases (← getEnv) alias false
  unless actual.length == expected.length && expected.all actual.contains &&
      actual.all expected.contains do
    throwError m!"alias-provider mismatch for '{alias}': expected targets {expected}, actual {actual}"
  unless (uniqueAliasTarget? actual).isNone do
    throwError m!"alias-provider mismatch for '{alias}': overloaded alias resolved uniquely"

theorem axiomFree : True := trivial

def axiomFreeDefinition : Nat := 0

theorem usesPropext (a b : Prop) (h : a ↔ b) : a = b := propext h

theorem usesChoice {p : Prop} (h : Nonempty p) : p := Classical.choice h

theorem usesQuotSound {α : Type} {r : α → α → Prop} {a b : α} (h : r a b) :
    Quot.mk r a = Quot.mk r b :=
  Quot.sound h

/-- warning: declaration uses `sorry` -/
#guard_msgs in
theorem usesSorryAx : True := sorryAx True true

axiom externalTruth : True

axiom secondaryTruth : True

namespace AliasPrimary

theorem unique : True := externalTruth

theorem shared : True := externalTruth

theorem equivalence : True ↔ True ∧ True :=
  ⟨fun _ => ⟨externalTruth, externalTruth⟩, fun _ => externalTruth⟩

end AliasPrimary

namespace AliasSecondary

theorem shared : True := secondaryTruth

end AliasSecondary

namespace ExportedAliases

export AliasPrimary (unique shared)
export AliasSecondary (shared)

end ExportedAliases

private theorem throughPrivateHelper : True := externalTruth

theorem throughPrivateHelperChain : True := throughPrivateHelper

private axiom privateTruth : True

private theorem throughPrivateAxiom : True := privateTruth

theorem throughPrivateAxiomChain : True := throughPrivateAxiom

/-- The canonical mangled name expected after serialization. -/
def privateTruthName : Name := ``privateTruth

opaque axiomFreeOpaque : Nat := 0

opaque capabilityOpaque : True := externalTruth

axiom dependency : Prop

axiom axiomWithDependency : dependency

private axiom privateAxiomWithDependency : dependency

private theorem throughPrivateDependentAxiom : dependency :=
  privateAxiomWithDependency

theorem throughPrivateDependentAxiomChain : dependency :=
  throughPrivateDependentAxiom

/-- The canonical mangled name expected after serialization. -/
def privateAxiomWithDependencyName : Name := ``privateAxiomWithDependency

theorem usesCapabilityTwice : True ∧ True := ⟨externalTruth, externalTruth⟩

axiom capability : Prop

inductive Carrier where
  | plain : Carrier
  | carries : capability → Carrier

inductive CarrierReordered where
  | carries : capability → CarrierReordered
  | plain : CarrierReordered

mutual
  inductive Left where
    | fromRight : Right → Left
    | carries : capability → Left

  inductive Right where
    | plain : Right
    | fromLeft : Left → Right
end

def plainCarrier : Carrier := Carrier.plain

theorem plainCarrierExists : Nonempty Carrier := ⟨Carrier.plain⟩

def plainRight : Right := Right.plain

mutual
  inductive LeftReordered where
    | carries : capability → LeftReordered
    | fromRight : RightReordered → LeftReordered

  inductive RightReordered where
    | fromLeft : LeftReordered → RightReordered
    | plain : RightReordered
end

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
  assertExactAxioms ``Carrier #[``capability]
  assertExactAxioms ``Carrier.plain #[``capability]
  assertExactAxioms ``Carrier.carries #[``capability]
  assertExactAxioms ``Carrier.rec #[``capability]
  assertExactAxioms ``CarrierReordered #[``capability]
  assertExactAxioms ``CarrierReordered.carries #[``capability]
  assertExactAxioms ``CarrierReordered.plain #[``capability]
  assertExactAxioms ``CarrierReordered.rec #[``capability]
  assertExactAxioms ``Left #[``capability]
  assertExactAxioms ``Left.fromRight #[``capability]
  assertExactAxioms ``Left.carries #[``capability]
  assertExactAxioms ``Left.rec #[``capability]
  assertExactAxioms ``Right #[``capability]
  assertExactAxioms ``Right.plain #[``capability]
  assertExactAxioms ``Right.fromLeft #[``capability]
  assertExactAxioms ``Right.rec #[``capability]
  assertExactAxioms ``LeftReordered #[``capability]
  assertExactAxioms ``LeftReordered.carries #[``capability]
  assertExactAxioms ``LeftReordered.fromRight #[``capability]
  assertExactAxioms ``LeftReordered.rec #[``capability]
  assertExactAxioms ``RightReordered #[``capability]
  assertExactAxioms ``RightReordered.fromLeft #[``capability]
  assertExactAxioms ``RightReordered.plain #[``capability]
  assertExactAxioms ``RightReordered.rec #[``capability]
  assertExactAxioms ``plainCarrier #[``capability]
  assertExactAxioms ``plainCarrierExists #[``capability]
  assertExactAxioms ``plainRight #[``capability]

end AxiomPolicyFixtures
