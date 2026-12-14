import Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionFinite
import Minerva.Experiments.FutureEvidence.ProfileExtensionMultiplicationControls

/-!
Opt-in falsification controls. Removing reflection already breaks finite bound
detection on the existing idempotent action. This is not claimed to satisfy the
selected square laws: the existing chain example also fails stability. The old
parallel and multiplication controls are reused without replacing their data.
-/

namespace Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionControls

open CategoryTheory CategoryTheory.Limits
open MinervaOrder.FutureEvidence
open ProfileExtension ProfileAdmissible ProfileCofinalExtension
open ProfileExtensionControls

noncomputable def collapsedSelection : Selection Loop := by
  classical
  exact ⟨fun c => {⟨c, (0 : WithZero Unit)⟩}⟩

/-- Every arrow factors to the selected zero, but that continuation need not
reflect the order. Factorization alone is deliberately weaker than Cofinal. -/
theorem factors_without_reflection {c d : Loop} (f : c ⟶ d) :
    ∃ e ∈ collapsedSelection.arrows c, ∃ g : d ⟶ e.1, f ≫ g = e.2 := by
  refine ⟨⟨c, (0 : WithZero Unit)⟩, Finset.mem_singleton_self _, (0 : WithZero Unit), ?_⟩
  cases f <;> rfl

theorem selected_eta_one_bound :
    ∀ e ∈ collapsedSelection.arrows root,
      ∀ a ∈ (Behavior.pure (B := values) (c := root) (1 : Fin 4)).app e.2,
        chain.le a (values.map e.2 (0 : Fin 4)) := by
  intro e he a ha
  have same : e = ⟨root, (0 : WithZero Unit)⟩ := Finset.mem_singleton.mp he
  subst e
  have value := (Behavior.pure_app_mem (B := values) (1 : Fin 4) _ _).mp ha
  change a = (0 : Fin 4) at value
  subst a
  exact chain.refl _

theorem eta_one_not_upperBound :
    ¬ chain.ordered.UpperBound
      (Behavior.pure (B := values) (c := root) (1 : Fin 4)) (0 : Fin 4) := by
  intro bound
  have below := (chain.ordered.upperBound_pure (c := root) (1 : Fin 4) (0 : Fin 4)).mp bound
  exact (by decide : ¬ (1 : Fin 4) ≤ 0) below

theorem reflection_cannot_be_deleted : ¬ Cofinal chain collapsedSelection := by
  intro cover
  exact eta_one_not_upperBound
    ((selected_upperBound_iff chain collapsedSelection cover _ _).mpr selected_eta_one_bound)

/-- The selected transported value is 0 while the original current value is 1.
This falsifies detection/unit reconstruction, not every remaining T3 premise. -/
theorem selected_value_loses_unit :
    values.map (show root ⟶ root from (0 : WithZero Unit)) (1 : Fin 4) = (0 : Fin 4) ∧
      (0 : Fin 4) ≠ 1 := by
  constructor <;> decide

theorem parallel_squareValues_empty {X : WalkingParallelPair ⥤ Type}
    (a : X.obj WalkingParallelPair.one)
    (ha : Admissible WalkingParallelPairHom.left a) :
    squareValues WalkingParallelPairHom.left WalkingParallelPairHom.right a ha
      (𝟙 WalkingParallelPair.one) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro z member
  obtain ⟨g, impossible, _⟩ := (mem_squareValues _ _ _ _ _ _).mp member
  cases g
  cases impossible

theorem parallel_births_stay_distinct :
    Behavior.principal (B := PrincipalExamples.parallelValues) WalkingParallelPairHom.left () ≠
      Behavior.principal WalkingParallelPairHom.right () :=
  PrincipalExamples.parallel_births_distinct

/-- Selecting every outgoing arrow still does not repair the failed square
law for the prescribed chain joins. The underlying thin action does extend
with a different join order, as in the landed control. -/
theorem chain_no_cofinalCriterion :
    ¬ Nonempty (CofinalCriterion thin chain
      (ProfileCofinalExtensionFinite.selection (C := Loop))) := by
  rintro ⟨K⟩
  exact chain_no_fixed_extension ⟨K.fixedExtension⟩

theorem beta_still_not_associative :
    multiplication values ≫ ProfileExtensionMultiplicationControls.betaMap ≠
      MinervaOrder.FutureEvidence.map ProfileExtensionMultiplicationControls.betaMap ≫
        ProfileExtensionMultiplicationControls.betaMap :=
  ProfileExtensionMultiplicationControls.beta_not_associative

theorem beta_results_remain_three_and_two :
    ProfileExtensionMultiplicationControls.beta
      ProfileExtensionMultiplicationControls.delayedOuter.join = (3 : Fin 4) ∧
    ProfileExtensionMultiplicationControls.beta
      (ProfileExtensionMultiplicationControls.delayedOuter.map
        ProfileExtensionMultiplicationControls.betaMap) = (2 : Fin 4) :=
  ⟨ProfileExtensionMultiplicationControls.beta_flatten,
    ProfileExtensionMultiplicationControls.beta_image⟩

end Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionControls

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionControls.collapsedSelection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionControls.collapsedSelection

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionControls.factors_without_reflection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionControls.factors_without_reflection

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionControls.selected_eta_one_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionControls.selected_eta_one_bound

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionControls.eta_one_not_upperBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionControls.eta_one_not_upperBound

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionControls.reflection_cannot_be_deleted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionControls.reflection_cannot_be_deleted

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionControls.selected_value_loses_unit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionControls.selected_value_loses_unit

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionControls.parallel_squareValues_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionControls.parallel_squareValues_empty

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionControls.parallel_births_stay_distinct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionControls.parallel_births_stay_distinct

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionControls.chain_no_cofinalCriterion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionControls.chain_no_cofinalCriterion

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionControls.beta_still_not_associative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionControls.beta_still_not_associative

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionControls.beta_results_remain_three_and_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionControls.beta_results_remain_three_and_two
