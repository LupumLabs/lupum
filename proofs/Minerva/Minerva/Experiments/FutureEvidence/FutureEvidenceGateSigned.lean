import Minerva.Experiments.FutureEvidence.FutureEvidenceGateSeparation
import MinervaOrder.FutureEvidenceNestedExtension
import MinervaOrder.FutureEvidenceSafeChart
import MinervaOrder.FutureEvidenceTailSubstitution

/-!
# Signed families on a fixed gate

Gate membership restricts the negative tail over the full profile diagram.
Separation gives a map to the existing safe tail, whose displayed generators
already have coherent forward transport. Same-gate kernels give a comparison
from the source-restricted tail into the native Kleisli pullback.
-/

namespace Minerva.Experiments.FutureEvidence.GateSigned

open CategoryTheory
open MinervaOrder
open MinervaOrder.FutureEvidence
open FunctorToTypesSlice RestrictedEvidence Refinement GateSeparation

universe u

variable {C : Type u} [Category.{u} C] {A B X : C ⥤ Type u}

variable (U : Set C)

/-- A tail value carries membership of its profile in the fixed gate. -/
def gatedTail (Θ : (MinervaOrder.FutureEvidence.diagram A).Elements ⥤ Type u) :
    (MinervaOrder.FutureEvidence.diagram A).Elements ⥤ Type u where
  obj x := { δ : Θ.obj x // GateThin U x.2 }
  map f := ↾fun δ => ⟨Θ.map f δ.val, by
    have gate := δ.property.restrict f.val
    change GateThin U ((MinervaOrder.FutureEvidence.diagram A).map f.val _) at gate
    rwa [f.property] at gate⟩
  map_id x := by
    apply ConcreteCategory.hom_ext
    intro δ
    exact Subtype.ext (Θ.map_id_apply x δ.val)
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro δ
    exact Subtype.ext (Θ.map_comp_apply f g δ.val)

variable {Θ : (MinervaOrder.FutureEvidence.diagram A).Elements ⥤ Type u}

/-- Backward tail restriction retains gate membership by heredity under inclusion. -/
def gatedNegative (N : NegativeTail Θ) : NegativeTail (gatedTail U Θ) where
  restriction := {
    app p := ↾fun δ =>
      ⟨N.restriction.app p δ.val, δ.property.of_included p.2.included⟩
    naturality x y f := by
      apply ConcreteCategory.hom_ext
      intro δ
      apply Subtype.ext
      change N.restriction.app y ((reindex (upperProjection A) Θ).map f δ.val) =
        (reindex (lowerProjection A) Θ).map f (N.restriction.app x δ.val)
      exact N.restriction.naturality_apply f δ.val }
  identity c R δ := Subtype.ext (N.identity c R δ.val)
  composition c p δ := Subtype.ext (N.composition c p δ.val)

/-- Restricting the tail to the gate retains every pure branch and tail value. -/
def pureTailEquiv (c : C) (a : A.obj c) :
    (gatedTail U Θ).obj ⟨c, Behavior.pure a⟩ ≃ Θ.obj ⟨c, Behavior.pure a⟩ where
  toFun δ := δ.val
  invFun δ := ⟨δ, GateThin.pure a⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forget only gate membership, preserving the tail value and its restrictions. -/
def forgetGate (N : NegativeTail Θ) : NegativeMap (gatedNegative U N) N where
  map := { app _ := ↾Subtype.val, naturality _ _ _ := rfl }
  preserves := rfl

/-- A signed tail supported on a separating gate maps to the existing safe tail. -/
def toSafe (N : NegativeTail Θ) (π : X ⟶ A) (separates : Separates U π)
    (supported : ∀ x : (MinervaOrder.FutureEvidence.diagram A).Elements,
      Θ.obj x → GateThin U x.2) :
    NegativeMap N (SafeChart.safeTail π) :=
  SafeChart.toChart N (fun c R δ => safe_of_separates separates (supported ⟨c, R⟩ δ))

/-- The free displayed-return family pulls back with its positive transport. -/
noncomputable abbrev displayedFamily (N : NegativeTail Θ) (π : X ⟶ A)
    (separates : Separates U π) :=
  (toSafe U (gatedNegative U N) π separates (fun _ δ => δ.property)).positiveFamily
    (SafeChart.retFamily π).free

/-- Forgetting a displayed witness remains a positive motive map on the gate. -/
noncomputable abbrev discardDisplay (N : NegativeTail Θ) (π : X ⟶ A)
    (separates : Separates U π) :=
  (toSafe U (gatedNegative U N) π separates (fun _ δ => δ.property)).positiveMap
    ((SafeChart.freeToW2 π).comp (SafeChart.safeDiscard π))

variable {Ψ : (MinervaOrder.FutureEvidence.diagram B).Elements ⥤ Type u}

/-- Closure sends the gated source tail into the pullback of the gated target tail.
The comparison preserves the actual tail value and derives the target gate proof. -/
noncomputable def kleisliComparison (k : A ⟶ MinervaOrder.FutureEvidence.diagram B)
    (N : NegativeTail Ψ) (hk : ∀ (c : C) (a : A.obj c), GateThin U (k.app c a)) :
    NegativeMap (gatedNegative U (KleisliRefinement.negativeTail k N))
      (KleisliRefinement.negativeTail k (gatedNegative U N)) where
  map := {
    app _ := ↾fun δ => ⟨δ.val, δ.property.bind k hk⟩
    naturality _ _ _ := rfl }
  preserves := rfl

theorem kleisliComparison_forget (k : A ⟶ MinervaOrder.FutureEvidence.diagram B)
    (N : NegativeTail Ψ) (hk : ∀ (c : C) (a : A.obj c), GateThin U (k.app c a)) :
    (kleisliComparison U k N hk).comp (KleisliRefinement.negativeMap k (forgetGate U N)) =
      forgetGate U (KleisliRefinement.negativeTail k N) := rfl

/-- Ordinary bind reassociates with signed extension on the actual gated source
tail, with the induced pure body and algebra both reindexed along the comparison. -/
theorem kleisliComposition (k : A ⟶ MinervaOrder.FutureEvidence.diagram B)
    {N : NegativeTail Ψ} (hk : ∀ (c : C) (a : A.obj c), GateThin U (k.app c a))
    {P : Algebra (totalFunctor (gatedTail U Ψ)).Elements}
    (F : PositiveFamily (gatedNegative U N) P) (b : DependentExtension.Body P) :
    let h := kleisliComparison U k N hk
    DependentExtension.extend (h.positiveFamily (KleisliRefinement.positiveFamily k F))
        (TailSubstitution.body h (NestedExtension.body k (DependentExtension.extend F b))) =
      (NestedExtension.pulledSection k (DependentExtension.extend F b)).precompose
        (CategoryOfElements.map (totalNatTrans h.map)) := by
  dsimp only
  rw [TailSubstitution.extend_pull, NestedExtension.composition]

end Minerva.Experiments.FutureEvidence.GateSigned

/-- info: 'Minerva.Experiments.FutureEvidence.GateSigned.gatedTail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSigned.gatedTail

/-- info: 'Minerva.Experiments.FutureEvidence.GateSigned.gatedNegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSigned.gatedNegative

/-- info: 'Minerva.Experiments.FutureEvidence.GateSigned.pureTailEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSigned.pureTailEquiv

/-- info: 'Minerva.Experiments.FutureEvidence.GateSigned.forgetGate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSigned.forgetGate

/-- info: 'Minerva.Experiments.FutureEvidence.GateSigned.toSafe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSigned.toSafe

/-- info: 'Minerva.Experiments.FutureEvidence.GateSigned.displayedFamily' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSigned.displayedFamily

/-- info: 'Minerva.Experiments.FutureEvidence.GateSigned.discardDisplay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSigned.discardDisplay

/-- info: 'Minerva.Experiments.FutureEvidence.GateSigned.kleisliComparison' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSigned.kleisliComparison

/-- info: 'Minerva.Experiments.FutureEvidence.GateSigned.kleisliComparison_forget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSigned.kleisliComparison_forget

/-- info: 'Minerva.Experiments.FutureEvidence.GateSigned.kleisliComposition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSigned.kleisliComposition
