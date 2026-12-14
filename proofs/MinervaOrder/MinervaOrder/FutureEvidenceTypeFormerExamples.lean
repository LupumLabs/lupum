import MinervaOrder.FutureEvidenceProducts
import MinervaOrder.FutureEvidenceDependentProduct
import MinervaOrder.FutureEvidenceAlgebraExamples

namespace MinervaOrder.FutureEvidence.TypeFormerExamples

open CategoryTheory CategoryTheory.Limits RestrictedEvidence Worlds SupportedExamples

private abbrev base : Type := Discrete PUnit
private abbrev point : base := ⟨PUnit.unit⟩
private abbrev constant (B : Type) : base ⥤ Type := (Functor.const _).obj B

private def profile {B : Type} (s : Finset B) : Behavior (constant B) point where
  app _ := s
  transport := by
    intro d e f g b member
    exact member

private def coordinate (i : Bool) : constant (Bool × Bool) ⟶ constant Bool where
  app _ := ↾fun p => if i then p.2 else p.1
  naturality _ _ _ := rfl

private noncomputable def separateCoordinates :
    monad.free.obj (constant (Bool × Bool)) ⟶
      Algebra.product (fun _ : Bool => monad.free.obj (constant Bool)) :=
  Algebra.productLift (fun i => monad.free.map (coordinate i))

set_option backward.isDefEq.respectTransparency false in
theorem coordinate_product_loses_correlation :
    ¬Function.Injective (separateCoordinates.f.app point) := by
  classical
  intro injective
  have projected : separateCoordinates.f.app point (profile {(false, false), (true, true)}) =
      separateCoordinates.f.app point
        (profile {(false, false), (false, true), (true, false), (true, true)}) := by
    funext i
    change (profile {(false, false), (true, true)}).map (coordinate i) =
      (profile {(false, false), (false, true), (true, false), (true, true)}).map (coordinate i)
    apply Behavior.ext
    intro d f
    dsimp [Behavior.map, profile, coordinate, constant]
    ext b
    change Bool at b
    cases i <;> cases b <;> simp
  have equal := congrArg (fun R => R.app (𝟙 point)) (injective projected)
  change ({(false, false), (true, true)} : Finset (Bool × Bool)) =
    {(false, false), (false, true), (true, false), (true, true)} at equal
  have member : (false, true) ∈ ({(false, false), (true, true)} : Finset (Bool × Bool)) := by
    rw [equal]
    simp
  simp at member

theorem unequal_supports_have_no_relation :
    ¬∃ R : Finset (Bool × Bool), R.image Prod.fst = {false} ∧ R.image Prod.snd = ∅ := by
  rintro ⟨R, first, second⟩
  have member : false ∈ R.image Prod.fst := by rw [first]; simp
  obtain ⟨p, hp, _⟩ := Finset.mem_image.mp member
  have projected : p.2 ∈ R.image Prod.snd := Finset.mem_image.mpr ⟨p, hp, rfl⟩
  rw [second] at projected
  exact Finset.notMem_empty p.2 projected

noncomputable def terminalComputation : IsTerminal (Algebra.terminal (C := base)) :=
  Algebra.terminalIsTerminal

theorem merging_product_projection (X : Bool → Algebra neutralRoot.Elements) (i : Bool) :
    ¬Cartesian mergingSubstitution.map ∧
    (Algebra.productReindex mergingSubstitution.map X).hom ≫
        Algebra.productProjection (fun j => (Algebra.reindex mergingSubstitution.map).obj (X j)) i =
      (Algebra.reindex mergingSubstitution.map).map (Algebra.productProjection X i) :=
  ⟨merging_not_cartesian, Algebra.productReindex_projection _ X i⟩

theorem merging_product_lift {X : Bool → Algebra neutralRoot.Elements} {Y : Algebra neutralRoot.Elements}
    (f : ∀ i, Y ⟶ X i) :
    (Algebra.reindex mergingSubstitution.map).map (Algebra.productLift f) ≫
        (Algebra.productReindex mergingSubstitution.map X).hom =
      Algebra.productLift (fun i => (Algebra.reindex mergingSubstitution.map).map (f i)) :=
  Algebra.productReindex_lift _ f

theorem merging_dependent_transpose (Y : Algebra neutralRoot.Elements) (X : Algebra merging.Elements)
    (f : (Algebra.reindex mergingSubstitution.map).obj Y ⟶ X) :
    ¬Cartesian mergingSubstitution.map ∧
    (Algebra.dependentProductHomEquiv mergingSubstitution.map Y X).symm
        (Algebra.dependentProductHomEquiv mergingSubstitution.map Y X f) = f :=
  ⟨merging_not_cartesian,
    (Algebra.dependentProductHomEquiv mergingSubstitution.map Y X).symm_apply_apply f⟩

theorem contraction_dependent_inverse
    (Y : Algebra (product RestrictedEvidence.Examples.merging RestrictedEvidence.Examples.merging).Elements)
    (X : Algebra RestrictedEvidence.Examples.merging.Elements)
    (f : Y ⟶ (Algebra.dependentProduct (diagonal RestrictedEvidence.Examples.merging)).obj X) :
    ¬Lifts (diagonal RestrictedEvidence.Examples.merging) ∧
    Algebra.dependentProductHomEquiv (diagonal RestrictedEvidence.Examples.merging) Y X
        ((Algebra.dependentProductHomEquiv (diagonal RestrictedEvidence.Examples.merging) Y X).symm f) = f :=
  ⟨RestrictedEvidence.Examples.merging_rejects_contraction,
    (Algebra.dependentProductHomEquiv (diagonal RestrictedEvidence.Examples.merging) Y X).apply_symm_apply f⟩

private abbrev truthValues (K : Type) [Category K] : K ⥤ Type := (Functor.const _).obj Bool

private noncomputable def pureFunction {C : Type} [Category C] {D E : C ⥤ Type} (θ : D ⟶ E) :
    monad.free.obj (truthValues E.Elements) ⟶
      (Algebra.dependentProduct θ).obj
        (monad.free.obj (CategoryOfElements.map θ ⋙ truthValues E.Elements)) :=
  Algebra.dependentProductHomEquiv θ (monad.free.obj (truthValues E.Elements))
    (monad.free.obj (CategoryOfElements.map θ ⋙ truthValues E.Elements))
    ((Algebra.freeReindex θ).hom.app (truthValues E.Elements))

private noncomputable def evaluatePureFunction {C : Type} [Category C] {D E : C ⥤ Type}
    (θ : D ⟶ E) (c : D.Elements) (b : Bool) :
    Behavior (CategoryOfElements.map θ ⋙ truthValues E.Elements) c :=
  (Algebra.dependentProductEvaluation θ
    (diagram (CategoryOfElements.map θ ⋙ truthValues E.Elements))).app c
      ((pureFunction θ).f.app ((CategoryOfElements.map θ).obj c) (Behavior.pure b))

private theorem evaluatePureFunction_eq {C : Type} [Category C] {D E : C ⥤ Type}
    (θ : D ⟶ E) (c : D.Elements) (b : Bool) :
    evaluatePureFunction θ c b = Behavior.pure b := by
  have beta := ((Algebra.valueDependentProductAdjunction θ).homEquiv
    (diagram (truthValues E.Elements))
    (diagram (CategoryOfElements.map θ ⋙ truthValues E.Elements))).symm_apply_apply
    (((Algebra.freeReindex θ).hom.app (truthValues E.Elements)).f)
  rw [Adjunction.homEquiv_counit] at beta
  have evaluated := congrArg (fun α => α.app c (Behavior.pure b)) beta
  change evaluatePureFunction θ c b = (contextIso θ (truthValues E.Elements)).hom.app c
    (Behavior.pure b) at evaluated
  exact evaluated.trans (contextIso_unit θ (B := truthValues E.Elements) c b)

theorem merging_dependent_evaluation (c : merging.Elements) (b : Bool) :
    evaluatePureFunction mergingSubstitution.map c b = Behavior.pure b :=
  evaluatePureFunction_eq _ c b

theorem contraction_dependent_evaluation (c : RestrictedEvidence.Examples.merging.Elements) (b : Bool) :
    evaluatePureFunction (diagonal RestrictedEvidence.Examples.merging) c b = Behavior.pure b :=
  evaluatePureFunction_eq _ c b

private abbrev growth := RestrictedEvidence.Examples.growing
private abbrev growthBase : RestrictedEvidence.Examples.World ⥤ Type := (Functor.const _).obj PUnit
private abbrev root : growthBase.Elements := ⟨0, PUnit.unit⟩
private abbrev later : growth.Elements := ⟨1, ()⟩
private abbrev growthValues : growth.Elements ⥤ Type := (Functor.const _).obj Bool
private abbrev inputs : growthBase.Elements ⥤ Type := (Functor.const _).obj PUnit

private def birth : root ⟶ (CategoryOfElements.map (forget growth)).obj later :=
  CategoryOfElements.homMk _ _ RestrictedEvidence.Examples.step rfl

private def constantResult (b : Bool) :
    CategoryOfElements.map (forget growth) ⋙ inputs ⟶ growthValues where
  app _ := ↾fun _ => b
  naturality _ _ _ := rfl

private noncomputable def futureFunction (b : Bool) :
    inputs ⟶ (Algebra.valueDependentProduct (forget growth)).obj (diagram growthValues) :=
  (Algebra.valueDependentProductAdjunction (forget growth)).homEquiv _ _
    (constantResult b ≫ unit growthValues)

private theorem futureFunction_evaluated (b : Bool) :
    (Algebra.dependentProductEvaluation (forget growth) (diagram growthValues)).app later
        (((Algebra.valueDependentProduct (forget growth)).obj (diagram growthValues)).map birth
          ((futureFunction b).app root PUnit.unit)) = Behavior.pure b := by
  have natural := (futureFunction b).naturality_apply birth PUnit.unit
  change (futureFunction b).app ((CategoryOfElements.map (forget growth)).obj later) PUnit.unit =
    ((Algebra.valueDependentProduct (forget growth)).obj (diagram growthValues)).map birth
      ((futureFunction b).app root PUnit.unit) at natural
  rw [← natural]
  have beta := ((Algebra.valueDependentProductAdjunction (forget growth)).homEquiv
    inputs (diagram growthValues)).symm_apply_apply (constantResult b ≫ unit growthValues)
  rw [Adjunction.homEquiv_counit] at beta
  exact congrArg (fun α => α.app later PUnit.unit) beta

theorem dependent_function_sees_future_arguments :
    IsEmpty (growth.obj 0) ∧
    ¬Subsingleton ((Algebra.dependentProductObj (forget growth)
      (monad.free.obj growthValues)).A.obj root) := by
  refine ⟨?_, ?_⟩
  · change IsEmpty Empty
    infer_instance
  intro unique
  have same := @Subsingleton.elim _ unique
    ((futureFunction false).app root PUnit.unit) ((futureFunction true).app root PUnit.unit)
  have evaluated := congrArg (fun f =>
    (Algebra.dependentProductEvaluation (forget growth) (diagram growthValues)).app later
      (((Algebra.valueDependentProduct (forget growth)).obj (diagram growthValues)).map birth f)) same
  rw [futureFunction_evaluated, futureFunction_evaluated] at evaluated
  have singleton := congrArg (fun R => R.app (𝟙 later)) evaluated
  change ({false} : Finset Bool) = {true} at singleton
  have member : false ∈ ({true} : Finset Bool) := by rw [← singleton]; simp
  simp at member

end MinervaOrder.FutureEvidence.TypeFormerExamples

/-- info: 'MinervaOrder.FutureEvidence.TypeFormerExamples.coordinate_product_loses_correlation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.TypeFormerExamples.coordinate_product_loses_correlation

/-- info: 'MinervaOrder.FutureEvidence.TypeFormerExamples.unequal_supports_have_no_relation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.TypeFormerExamples.unequal_supports_have_no_relation

/-- info: 'MinervaOrder.FutureEvidence.TypeFormerExamples.terminalComputation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.TypeFormerExamples.terminalComputation

/-- info: 'MinervaOrder.FutureEvidence.TypeFormerExamples.merging_product_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.TypeFormerExamples.merging_product_projection

/-- info: 'MinervaOrder.FutureEvidence.TypeFormerExamples.merging_product_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.TypeFormerExamples.merging_product_lift

/-- info: 'MinervaOrder.FutureEvidence.TypeFormerExamples.merging_dependent_transpose' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.TypeFormerExamples.merging_dependent_transpose

/-- info: 'MinervaOrder.FutureEvidence.TypeFormerExamples.contraction_dependent_inverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.TypeFormerExamples.contraction_dependent_inverse

/-- info: 'MinervaOrder.FutureEvidence.TypeFormerExamples.merging_dependent_evaluation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.TypeFormerExamples.merging_dependent_evaluation

/-- info: 'MinervaOrder.FutureEvidence.TypeFormerExamples.contraction_dependent_evaluation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.TypeFormerExamples.contraction_dependent_evaluation

/-- info: 'MinervaOrder.FutureEvidence.TypeFormerExamples.dependent_function_sees_future_arguments' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.TypeFormerExamples.dependent_function_sees_future_arguments
