import MinervaOrder.FutureEvidenceControlBase

/-! The record comparison retains each witness and transports its exact tuple index. -/

namespace MinervaOrder.FutureEvidence.RecordControl

open CategoryTheory FunctorToTypesSlice RestrictedEvidence Refinement Assignment

universe u

variable {C : Type u} [Category.{u} C] {D E : C ⥤ Type u} (θ : D ⟶ E)
  {A : E.Elements ⥤ Type u} (view : Readout A)

noncomputable def baseLift : totalFunctor (context (baseReadout θ view)) ⟶
    reindex θ (totalFunctor (context view)) :=
  totalNatTrans (controlBaseIso θ view).hom ≫ BaseSubstitution.lift θ (context view)

noncomputable def baseValues : (totalFunctor (context (baseReadout θ view))).Elements ⥤
    (totalFunctor (context view)).Elements :=
  elementsLift (CategoryOfElements.map θ) (baseLift θ view)

noncomputable def baseWitness {c : D.Elements} {R : Behavior (reindex θ A) c}
    (w : (support (reindex θ A)).obj ⟨c, R⟩) :
    (support A).obj ⟨(CategoryOfElements.map θ).obj c, R.extendContext θ⟩ :=
  ⟨w.val, by
    change w.val ∈ (R.extendContext θ).app (𝟙 _)
    rw [Behavior.extendContext_current]
    exact w.property⟩

theorem lookup_baseWitness {c : D.Elements} {R : Behavior (reindex θ A) c}
    (s : Assignment R) (w : (support (reindex θ A)).obj ⟨c, R⟩) :
    lookup (s.extendContext θ) (baseWitness θ w) = lookup s w := by
  have same := Assignment.extendContext_app_map θ s (𝟙 c) w.val w.property
    (by rw [R.extendContext_app_map]; exact w.property)
  exact ((s.extendContext θ).app_congr ((CategoryOfElements.map θ).map_id c).symm).trans same

theorem length_baseWitness {c : D.Elements} {R : Behavior (reindex θ A) c}
    (s : Control (baseReadout θ view) R) (w : (support (reindex θ A)).obj ⟨c, R⟩) :
    lookup (lengths view (extendControl θ view s)) (baseWitness θ w) =
      lookup (lengths (baseReadout θ view) s) w := by
  rw [lengths_extendControl]
  exact lookup_baseWitness θ _ w

noncomputable def recordBaseMap : record (baseReadout θ view) ⟶ baseValues θ view ⋙ record view where
  app x := ↾fun r => ⟨baseWitness θ r.1, fun i => r.2 (Fin.cast (length_baseWitness θ view x.2.2 r.1) i)⟩
  naturality x y h := by
    apply ConcreteCategory.hom_ext
    intro r
    refine Sigma.ext rfl (heq_of_eq ?_)
    funext i
    congr 1

private noncomputable def unbaseWitness {c : D.Elements} {R : Behavior (reindex θ A) c}
    (w : (support A).obj ⟨(CategoryOfElements.map θ).obj c, R.extendContext θ⟩) :
    (support (reindex θ A)).obj ⟨c, R⟩ :=
  ⟨w.val, by
    have member := w.property
    change w.val ∈ (R.extendContext θ).app (𝟙 _) at member
    rw [Behavior.extendContext_current] at member
    exact member⟩

private noncomputable def recordBaseInverse (x : (totalFunctor (context (baseReadout θ view))).Elements)
    (r : (record view).obj ((baseValues θ view).obj x)) : (record (baseReadout θ view)).obj x :=
  ⟨unbaseWitness θ r.1, fun i => r.2 (Fin.cast
    (length_baseWitness θ view x.2.2 (unbaseWitness θ r.1)).symm i)⟩

noncomputable def recordBaseEquiv (x : (totalFunctor (context (baseReadout θ view))).Elements) :
    (record (baseReadout θ view)).obj x ≃ (record view).obj ((baseValues θ view).obj x) where
  toFun := (recordBaseMap θ view).app x
  invFun := recordBaseInverse θ view x
  left_inv r := by
    rcases r with ⟨w, v⟩
    refine Sigma.ext rfl (heq_of_eq ?_)
    funext i
    congr 1
  right_inv r := by
    rcases r with ⟨w, v⟩
    refine Sigma.ext rfl (heq_of_eq ?_)
    funext i
    congr 1

noncomputable def recordBaseIso : record (baseReadout θ view) ≅ baseValues θ view ⋙ record view :=
  NatIso.ofComponents (fun x => (recordBaseEquiv θ view x).toIso)
    (fun h => (recordBaseMap θ view).naturality h)

theorem recordBase_complement :
    complement (baseReadout θ view) ≫ (recordBaseIso θ view).hom =
      (recordBaseIso θ view).hom ≫ Functor.whiskerLeft (baseValues θ view) (complement view) := by
  ext x r
  rfl

theorem recordBase_fill (entry : A ⟶ bits E.Elements)
    (x : (totalFunctor (context (baseReadout θ view))).Elements)
    (w : (MembershipTransport.generators (context (baseReadout θ view))).obj x) :
    (recordBaseIso θ view).hom.app x
      ((fill (baseReadout θ view) (Functor.whiskerLeft (CategoryOfElements.map θ) entry)).app x w) =
      (fill view entry).app ((baseValues θ view).obj x) (baseWitness θ w) := rfl

end MinervaOrder.FutureEvidence.RecordControl

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.baseLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.baseLift

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.baseValues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.baseValues

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.baseWitness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.baseWitness

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.lookup_baseWitness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.lookup_baseWitness

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.length_baseWitness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.length_baseWitness

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.recordBaseMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.recordBaseMap

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.recordBaseEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.recordBaseEquiv

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.recordBaseIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.recordBaseIso

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.recordBase_complement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.recordBase_complement

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.recordBase_fill' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.recordBase_fill
