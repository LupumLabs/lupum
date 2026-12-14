import Minerva.Experiments.FutureEvidence.FutureEvidenceCoveredProfiles

/-! T8: composition is proved on its exact intermediate admitted domain. -/

namespace Minerva.Experiments.FutureEvidence.CoveredProfiles.Composition

open CategoryTheory MinervaOrder.FutureEvidence MinervaOrder.FutureEvidence.WorldLift

universe u

variable {C D E : Type u} [Category.{u} C] [Category.{u} D] [Category.{u} E]
variable (J : D ⥤ C) (K : E ⥤ D)

theorem covered_id : CoveredFutureMap (𝟭 C) := fun _ p => ⟨p, rfl⟩

theorem covered_comp (outer : CoveredFutureMap J) (inner : CoveredFutureMap K) :
    CoveredFutureMap (K ⋙ J) := fun e => (outer (K.obj e)).comp (inner e)

/-- These are equalities of the actual profiles, including strict dependent types. -/
theorem precompose_comp {B : C ⥤ Type u} {e : E}
    (Q : Behavior B (J.obj (K.obj e))) :
    (Q.precompose J).precompose K = Q.precompose (K ⋙ J) := rfl

theorem precompose_id {B : C ⥤ Type u} {c : C} (Q : Behavior B c) :
    Q.precompose (𝟭 C) = Q := rfl

theorem fibreConstant_id {B : C ⥤ Type u} {c : C} (Q : Behavior B c) :
    FibreConstant (𝟭 C) Q := by
  intro p q same
  exact congrArg (entry (𝟭 C) Q) same

theorem reconstruct_id {B : C ⥤ Type u} {c : C} (Q : Behavior B c) :
    reconstruct (𝟭 C) covered_id ⟨Q, fibreConstant_id Q⟩ = Q := by
  apply Behavior.ext
  intro d f
  exact reconstruct_app_map (𝟭 C) covered_id ⟨Q, fibreConstant_id Q⟩ f

theorem fibreConstant_comp_to_first (outer : CoveredFutureMap J) (inner : CoveredFutureMap K)
    {B : C ⥤ Type u} {e : E} (R : Behavior ((K ⋙ J) ⋙ B) e)
    (whole : FibreConstant (K ⋙ J) R) : FibreConstant K (B := J ⋙ B) R := by
  obtain ⟨Q, same⟩ := (fibreConstant_iff_descends (K ⋙ J) (covered_comp J K outer inner) R).mp whole
  rw [← same, ← precompose_comp]
  exact precompose_fibreConstant K (Q.precompose J)

theorem fibreConstant_comp_iff_intermediate
    (outer : CoveredFutureMap J) (inner : CoveredFutureMap K)
    {B : C ⥤ Type u} {e : E} (R : FibreConstantProfile K (J ⋙ B) e) :
    FibreConstant (K ⋙ J) R.val ↔ FibreConstant J (reconstruct K inner R) := by
  constructor
  · intro whole
    obtain ⟨Q, same⟩ :=
      (fibreConstant_iff_descends (K ⋙ J) (covered_comp J K outer inner) R.val).mp whole
    change Behavior B (J.obj (K.obj e)) at Q
    have middle : reconstruct K inner R = Q.precompose J := by
      apply precompose_injective K inner
      change (reconstruct K inner R).precompose K = (Q.precompose J).precompose K
      exact (precompose_reconstruct K inner R).trans
        ((precompose_comp J K Q).trans same).symm
    rw [middle]
    exact precompose_fibreConstant J Q
  · intro intermediate
    obtain ⟨Q, same⟩ :=
      (fibreConstant_iff_descends J outer (reconstruct K inner R)).mp intermediate
    apply (fibreConstant_iff_descends (K ⋙ J) (covered_comp J K outer inner) R.val).mpr
    exact ⟨Q, (precompose_comp J K Q).symm.trans
      ((congrArg (fun S : Behavior (J ⋙ B) (K.obj e) => S.precompose K) same).trans
        (precompose_reconstruct K inner R))⟩

/-- The existential binds the first admission proof used to type reconstruction. -/
theorem fibreConstant_comp_iff (outer : CoveredFutureMap J) (inner : CoveredFutureMap K)
    {B : C ⥤ Type u} {e : E} (R : Behavior ((K ⋙ J) ⋙ B) e) :
    FibreConstant (K ⋙ J) R ↔ ∃ first : FibreConstant K (B := J ⋙ B) R,
      FibreConstant J (reconstruct K inner (B := J ⋙ B) ⟨R, first⟩) := by
  constructor
  · intro whole
    let first := fibreConstant_comp_to_first J K outer inner R whole
    exact ⟨first, (fibreConstant_comp_iff_intermediate J K outer inner ⟨R, first⟩).mp whole⟩
  · rintro ⟨first, intermediate⟩
    exact (fibreConstant_comp_iff_intermediate J K outer inner ⟨R, first⟩).mpr intermediate

theorem precompose_reconstruct_comp (outer : CoveredFutureMap J) (inner : CoveredFutureMap K)
    {B : C ⥤ Type u} {e : E} (R : FibreConstantProfile K (J ⋙ B) e)
    (intermediate : FibreConstant J (reconstruct K inner R)) :
    (reconstruct J outer ⟨reconstruct K inner R, intermediate⟩).precompose (K ⋙ J) = R.val :=
  (precompose_comp J K _).symm.trans
    ((congrArg (fun S : Behavior (J ⋙ B) (K.obj e) => S.precompose K)
      (precompose_reconstruct J outer ⟨reconstruct K inner R, intermediate⟩)).trans
        (precompose_reconstruct K inner R))

theorem reconstruct_comp (outer : CoveredFutureMap J) (inner : CoveredFutureMap K)
    {B : C ⥤ Type u} {e : E} (R : FibreConstantProfile K (J ⋙ B) e)
    (intermediate : FibreConstant J (reconstruct K inner R)) :
    reconstruct (K ⋙ J) (covered_comp J K outer inner)
      ⟨R.val, (fibreConstant_comp_iff_intermediate J K outer inner R).mpr intermediate⟩ =
        reconstruct J outer ⟨reconstruct K inner R, intermediate⟩ := by
  apply precompose_injective (K ⋙ J) (covered_comp J K outer inner)
  change
    (reconstruct (K ⋙ J) (covered_comp J K outer inner)
      ⟨R.val, (fibreConstant_comp_iff_intermediate J K outer inner R).mpr intermediate⟩).precompose
        (K ⋙ J) =
          (reconstruct J outer ⟨reconstruct K inner R, intermediate⟩).precompose (K ⋙ J)
  exact (precompose_reconstruct (K ⋙ J) (covered_comp J K outer inner) _).trans
    (precompose_reconstruct_comp J K outer inner R intermediate).symm

variable {F : Type u} [Category.{u} F] (L : F ⥤ E)

theorem precompose_three {B : C ⥤ Type u} {f : F}
    (Q : Behavior B (J.obj (K.obj (L.obj f)))) :
    ((Q.precompose J).precompose K).precompose L = Q.precompose ((L ⋙ K) ⋙ J) := rfl

theorem precompose_reconstruct_three
    (outerCoverage : CoveredFutureMap J) (middleCoverage : CoveredFutureMap K)
    (innerCoverage : CoveredFutureMap L) {B : C ⥤ Type u} {f : F}
    (R : FibreConstantProfile L (K ⋙ (J ⋙ B)) f)
    (middleAdmission : FibreConstant K (B := J ⋙ B) (reconstruct L innerCoverage R))
    (outerAdmission : FibreConstant J
      (reconstruct K middleCoverage ⟨reconstruct L innerCoverage R, middleAdmission⟩)) :
    (reconstruct J outerCoverage
      ⟨reconstruct K middleCoverage ⟨reconstruct L innerCoverage R, middleAdmission⟩,
        outerAdmission⟩).precompose ((L ⋙ K) ⋙ J) = R.val := by
  let S : FibreConstantProfile K (J ⋙ B) (L.obj f) :=
    ⟨reconstruct L innerCoverage R, middleAdmission⟩
  let T : FibreConstantProfile J B (K.obj (L.obj f)) :=
    ⟨reconstruct K middleCoverage S, outerAdmission⟩
  exact (precompose_three J K L (reconstruct J outerCoverage T)).symm.trans
    ((congrArg (fun Q : Behavior (J ⋙ B) (K.obj (L.obj f)) =>
      (Q.precompose K).precompose L) (precompose_reconstruct J outerCoverage T)).trans
        ((congrArg (fun Q : Behavior (K ⋙ (J ⋙ B)) (L.obj f) => Q.precompose L)
          (precompose_reconstruct K middleCoverage S)).trans
            (precompose_reconstruct L innerCoverage R)))

/-- Both parenthesizations equal the same three-stage result on the admitted domain. -/
theorem reconstruct_associative
    (outerCoverage : CoveredFutureMap J) (middleCoverage : CoveredFutureMap K)
    (innerCoverage : CoveredFutureMap L) {B : C ⥤ Type u} {f : F}
    (R : FibreConstantProfile L (K ⋙ (J ⋙ B)) f)
    (middleAdmission : FibreConstant K (B := J ⋙ B) (reconstruct L innerCoverage R))
    (outerAdmission : FibreConstant J
      (reconstruct K middleCoverage ⟨reconstruct L innerCoverage R, middleAdmission⟩)) :
    let Q := reconstruct J outerCoverage
      ⟨reconstruct K middleCoverage ⟨reconstruct L innerCoverage R, middleAdmission⟩,
        outerAdmission⟩
    ∃ whole : FibreConstant ((L ⋙ K) ⋙ J) R.val,
      reconstruct ((L ⋙ K) ⋙ J)
        (covered_comp J (L ⋙ K) outerCoverage (covered_comp K L middleCoverage innerCoverage))
        ⟨R.val, whole⟩ = Q ∧
      reconstruct (L ⋙ (K ⋙ J))
        (covered_comp (K ⋙ J) L (covered_comp J K outerCoverage middleCoverage) innerCoverage)
        ⟨R.val, (show FibreConstant (L ⋙ (K ⋙ J)) R.val from whole)⟩ = Q := by
  let Q := reconstruct J outerCoverage
    ⟨reconstruct K middleCoverage ⟨reconstruct L innerCoverage R, middleAdmission⟩,
      outerAdmission⟩
  have same : Q.precompose ((L ⋙ K) ⋙ J) = R.val :=
    precompose_reconstruct_three J K L outerCoverage middleCoverage innerCoverage R
      middleAdmission outerAdmission
  let leftCoverage :=
    covered_comp J (L ⋙ K) outerCoverage (covered_comp K L middleCoverage innerCoverage)
  let rightCoverage :=
    covered_comp (K ⋙ J) L (covered_comp J K outerCoverage middleCoverage) innerCoverage
  have whole :=
    (fibreConstant_iff_descends ((L ⋙ K) ⋙ J) leftCoverage R.val).mpr ⟨Q, same⟩
  refine ⟨whole, ?_, ?_⟩
  · apply precompose_injective ((L ⋙ K) ⋙ J) leftCoverage
    change (reconstruct ((L ⋙ K) ⋙ J) leftCoverage ⟨R.val, whole⟩).precompose
      ((L ⋙ K) ⋙ J) = Q.precompose ((L ⋙ K) ⋙ J)
    exact (precompose_reconstruct ((L ⋙ K) ⋙ J) leftCoverage _).trans same.symm
  · apply precompose_injective (L ⋙ (K ⋙ J)) rightCoverage
    change (reconstruct (L ⋙ (K ⋙ J)) rightCoverage
      ⟨R.val, (show FibreConstant (L ⋙ (K ⋙ J)) R.val from whole)⟩).precompose
        (L ⋙ (K ⋙ J)) = Q.precompose (L ⋙ (K ⋙ J))
    have same' : Q.precompose (L ⋙ (K ⋙ J)) = R.val := same
    exact (precompose_reconstruct (L ⋙ (K ⋙ J)) rightCoverage _).trans same'.symm

end Minerva.Experiments.FutureEvidence.CoveredProfiles.Composition

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.Composition.covered_id' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.Composition.covered_id

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.Composition.covered_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.Composition.covered_comp

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.Composition.precompose_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.Composition.precompose_comp

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.Composition.precompose_id' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.Composition.precompose_id

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.Composition.fibreConstant_id' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.Composition.fibreConstant_id

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.Composition.reconstruct_id' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.Composition.reconstruct_id

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.Composition.fibreConstant_comp_to_first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.Composition.fibreConstant_comp_to_first

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.Composition.fibreConstant_comp_iff_intermediate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.Composition.fibreConstant_comp_iff_intermediate

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.Composition.fibreConstant_comp_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.Composition.fibreConstant_comp_iff

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.Composition.precompose_reconstruct_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.Composition.precompose_reconstruct_comp

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.Composition.reconstruct_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.Composition.reconstruct_comp

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.Composition.precompose_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.Composition.precompose_three

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.Composition.precompose_reconstruct_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.Composition.precompose_reconstruct_three

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.Composition.reconstruct_associative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.Composition.reconstruct_associative
