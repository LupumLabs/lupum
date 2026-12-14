import MinervaOrder.CoherentComprehension
import MinervaOrder.FutureEvidenceIndexedAdjunction
import MinervaOrder.FunctorToTypesComprehension
import MinervaOrder.FunctorToTypesUnit

/-!
# Comprehension for the complete-profile model's value indexing

The instance uses ordinary natural transformations for substitutions. Its
canonical display lifts are the existing total-space extension maps, so the
pullback theorem, full faithfulness, and democracy refer to the same choices.
-/

namespace MinervaOrder.FutureEvidence

open CategoryTheory FunctorToTypesSlice

universe u

variable (C : Type u) [Category.{u} C]

def valueTerminals : CoherentValueTerminals (valueIndexing C) where
  one _ := FunctorToTypesUnit.unit
  oneIsTerminal _ := FunctorToTypesUnit.unitIsTerminal
  oneComparison _ := Iso.refl _
  one_identity _ := rfl
  one_composition _ _ := rfl

def comprehensionData : CoherentComprehensionData (valueIndexing C) where
  toCoherentValueTerminals := valueTerminals C
  empty := FunctorToTypesUnit.unit
  emptyIsTerminal := FunctorToTypesUnit.unitIsTerminal
  display := fromElements
  displayFullyFaithful _ := FunctorToTypesComprehension.displayFullyFaithful
  representation σ A := FunctorToTypesComprehension.representation A σ
  representation_substitution _ _ _ _ := rfl
  representation_natural := by intros; rfl
  democracy := FunctorToTypesUnit.democracyEquivalence
  democracy_display := Iso.refl _

theorem comprehension_generic {Γ : C ⥤ Type u} (A : Γ.Elements ⥤ Type u) :
    (comprehensionData C).generic A = FunctorToTypesComprehension.generic A := rfl

theorem comprehension_extensionMap {Γ Δ : C ⥤ Type u} (σ : Δ ⟶ Γ)
    (A : Γ.Elements ⥤ Type u) :
    (comprehensionData C).extensionMap σ A = RestrictedEvidence.extensionMap σ A := rfl

/-- Full faithful democratic comprehension, with the canonical cartesian lifts. -/
def comprehension : CoherentComprehension (valueIndexing C) where
  toCoherentComprehensionData := comprehensionData C
  cartesian σ A := FunctorToTypesComprehension.comprehension_isPullback A σ

end MinervaOrder.FutureEvidence

/-- info: 'MinervaOrder.FutureEvidence.valueTerminals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.valueTerminals

/-- info: 'MinervaOrder.FutureEvidence.comprehensionData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.comprehensionData

/-- info: 'MinervaOrder.FutureEvidence.comprehension_generic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.comprehension_generic

/-- info: 'MinervaOrder.FutureEvidence.comprehension_extensionMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.comprehension_extensionMap

/-- info: 'MinervaOrder.FutureEvidence.comprehension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.comprehension
