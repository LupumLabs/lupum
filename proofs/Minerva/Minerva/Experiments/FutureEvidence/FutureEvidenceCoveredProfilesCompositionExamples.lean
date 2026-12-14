import Minerva.Experiments.FutureEvidence.FutureEvidenceCoveredProfilesComposition
import Minerva.Experiments.FutureEvidence.FutureEvidenceCoveredProfilesExamples
import Mathlib.CategoryTheory.Products.Basic

/-! Two-stage reconstruction controls with exact intermediate admission. -/

namespace Minerva.Experiments.FutureEvidence.CoveredProfiles.Composition.Controls

open CategoryTheory MinervaOrder.FutureEvidence MinervaOrder.FutureEvidence.WorldLift
open CategoryTheory.Limits WalkingParallelPair WalkingParallelPairHom
open Minerva.Experiments.FutureEvidence.CoveredProfiles.Controls

def projection : WalkingParallelPair × Fin 2 ⥤ WalkingParallelPair :=
  CategoryTheory.Prod.fst WalkingParallelPair (Fin 2)

def root : WalkingParallelPair × Fin 2 := (zero, 0)

theorem projection_covered : CoveredFutureMap projection := by
  intro p
  rintro ⟨e, f⟩
  exact ⟨⟨(e, p.2), (f, 𝟙 p.2)⟩, rfl⟩

theorem projection_not_unique : ¬ UniqueFutureLift projection := by
  intro lifts
  have same : futureMap projection root ⟨root, 𝟙 root⟩ =
      futureMap projection root ⟨(zero, 1), (𝟙 zero, step)⟩ := rfl
  have objects := congrArg Sigma.fst ((lifts root).injective same)
  have hidden : (0 : Fin 2) = 1 := congrArg Prod.snd objects
  exact (by decide : (0 : Fin 2) ≠ 1) hidden

noncomputable def publicFirst : FibreConstantProfile projection (collapse ⋙ publicValues) root :=
  restrictProfile projection coherent

theorem public_first_reconstruct : reconstruct projection projection_covered publicFirst = coherent :=
  reconstruct_precompose projection projection_covered (B := collapse ⋙ publicValues)
    (d := root) coherent

theorem public_intermediate_admitted :
    FibreConstant collapse (reconstruct projection projection_covered publicFirst) :=
  public_first_reconstruct.symm ▸ coherent_admitted

theorem public_composite_admitted :
    FibreConstant (projection ⋙ collapse) (B := publicValues) (d := root) publicFirst.val :=
  (fibreConstant_comp_iff_intermediate collapse projection parallel_covered projection_covered
    publicFirst).mpr public_intermediate_admitted

noncomputable def publicWhole : FibreConstantProfile (projection ⋙ collapse) publicValues root :=
  ⟨publicFirst.val, public_composite_admitted⟩

theorem public_two_stage :
    reconstruct (projection ⋙ collapse)
      (covered_comp collapse projection parallel_covered projection_covered) publicWhole =
        reconstruct collapse parallel_covered
          ⟨reconstruct projection projection_covered publicFirst, public_intermediate_admitted⟩ :=
  reconstruct_comp collapse projection parallel_covered projection_covered publicFirst
    public_intermediate_admitted

open scoped Classical in
theorem public_two_stage_retains_pairs :
    (reconstruct (projection ⋙ collapse)
      (covered_comp collapse projection parallel_covered projection_covered) publicWhole).app step =
        {short, long} := by
  have middle :
      (⟨reconstruct projection projection_covered publicFirst, public_intermediate_admitted⟩ :
        FibreConstantProfile collapse publicValues zero) = coherentProfile :=
    Subtype.ext public_first_reconstruct
  have results := public_two_stage.trans
    (congrArg (fun R : FibreConstantProfile collapse publicValues zero =>
      reconstruct collapse parallel_covered R) middle)
  exact (congrArg (fun Q : Behavior publicValues (0 : Fin 2) => Q.app step) results).trans
    coherent_reconstruction_retains_pairs

noncomputable def receiptFirst : FibreConstantProfile projection (collapse ⋙ receiptValues) root :=
  restrictProfile projection receiptSensitive

theorem receipt_first_reconstruct :
    reconstruct projection projection_covered receiptFirst = receiptSensitive :=
  reconstruct_precompose projection projection_covered (B := collapse ⋙ receiptValues)
    (d := root) receiptSensitive

theorem receipt_intermediate_rejected :
    ¬ FibreConstant collapse (reconstruct projection projection_covered receiptFirst) :=
  fun admission => receipt_rejected (receipt_first_reconstruct ▸ admission)

theorem receipt_composite_rejected :
    ¬ FibreConstant (projection ⋙ collapse) (B := receiptValues) (d := root) receiptFirst.val :=
  fun whole => receipt_intermediate_rejected
    ((fibreConstant_comp_iff_intermediate collapse projection parallel_covered projection_covered
      receiptFirst).mp whole)

theorem receipt_composite_does_not_descend :
    ¬ ∃ Q : Behavior receiptValues ((projection ⋙ collapse).obj root),
      Q.precompose (projection ⋙ collapse) = receiptFirst.val :=
  fun descent => receipt_composite_rejected
    ((fibreConstant_iff_descends (projection ⋙ collapse)
      (covered_comp collapse projection parallel_covered projection_covered)
      (B := receiptValues) (d := root) receiptFirst.val).mpr
        descent)

theorem identity_reconstruction_control :
    reconstruct (𝟭 WalkingParallelPair) covered_id (B := collapse ⋙ publicValues)
      ⟨coherent, fibreConstant_id coherent⟩ = coherent :=
  reconstruct_id coherent

end Minerva.Experiments.FutureEvidence.CoveredProfiles.Composition.Controls

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.Composition.Controls.projection' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.Composition.Controls.projection

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.Composition.Controls.root' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.Composition.Controls.root

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.Composition.Controls.projection_covered' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.Composition.Controls.projection_covered

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.Composition.Controls.projection_not_unique' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.Composition.Controls.projection_not_unique

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.Composition.Controls.publicFirst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.Composition.Controls.publicFirst

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.Composition.Controls.public_first_reconstruct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.Composition.Controls.public_first_reconstruct

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.Composition.Controls.public_intermediate_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.Composition.Controls.public_intermediate_admitted

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.Composition.Controls.public_composite_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.Composition.Controls.public_composite_admitted

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.Composition.Controls.publicWhole' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.Composition.Controls.publicWhole

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.Composition.Controls.public_two_stage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.Composition.Controls.public_two_stage

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.Composition.Controls.public_two_stage_retains_pairs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.Composition.Controls.public_two_stage_retains_pairs

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.Composition.Controls.receiptFirst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.Composition.Controls.receiptFirst

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.Composition.Controls.receipt_first_reconstruct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.Composition.Controls.receipt_first_reconstruct

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.Composition.Controls.receipt_intermediate_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.Composition.Controls.receipt_intermediate_rejected

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.Composition.Controls.receipt_composite_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.Composition.Controls.receipt_composite_rejected

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.Composition.Controls.receipt_composite_does_not_descend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.Composition.Controls.receipt_composite_does_not_descend

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.Composition.Controls.identity_reconstruction_control' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.Composition.Controls.identity_reconstruction_control
