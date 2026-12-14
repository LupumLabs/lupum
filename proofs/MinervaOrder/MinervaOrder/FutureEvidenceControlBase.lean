import MinervaOrder.FutureEvidenceAssignmentBase
import MinervaOrder.FutureEvidenceControlledGraph

/-! Base comparison retains both control choices and their dependent lengths. -/

namespace MinervaOrder.FutureEvidence.RecordControl

open CategoryTheory FunctorToTypesSlice RestrictedEvidence Refinement Assignment

universe u

variable {C : Type u} [Category.{u} C] {D E : C ⥤ Type u} (θ : D ⟶ E)
  {A : E.Elements ⥤ Type u} (view : Readout A)

def baseReadout : Readout (reindex θ A) := Functor.whiskerLeft (CategoryOfElements.map θ) view

noncomputable def pullControl {c : D.Elements} {R : Behavior (reindex θ A) c}
    (s : Control view (R.extendContext θ)) : Control (baseReadout θ view) R :=
  ⟨{ values := s.1.values.pullContext θ
     bounded := by
       intro d f a member
       rw [Assignment.pullContext_app]
       exact s.1.bounded ((CategoryOfElements.map θ).map f) a _ },
   { values := s.2.values.pullContext θ
     bounded := by
       intro d f a member
       rw [Assignment.pullContext_app, Assignment.pullContext_app]
       exact s.2.bounded _ _ _ }⟩

noncomputable def extendControl {c : D.Elements} {R : Behavior (reindex θ A) c}
    (s : Control (baseReadout θ view) R) : Control view (R.extendContext θ) :=
  ⟨{ values := s.1.values.extendContext θ
     bounded := by
       intro d f a member
       have bound := s.1.bounded (ContextLift.arrow θ f)
         (A.map (ContextLift.endpointIso θ f).inv a)
         ((R.mem_extendContext_iff θ f a).mp member)
       change _ ≤ (if (view.app _ (A.map (ContextLift.endpointIso θ f).inv a)).down.isSome
         then 1 else 0) at bound
       simp only [view_map] at bound
       exact bound },
   { values := s.2.values.extendContext θ
     bounded := by
       intro d f a member
       exact s.2.bounded (ContextLift.arrow θ f)
         (A.map (ContextLift.endpointIso θ f).inv a)
         ((R.mem_extendContext_iff θ f a).mp member) }⟩

theorem pullControl_extendControl {c : D.Elements} {R : Behavior (reindex θ A) c}
    (s : Control (baseReadout θ view) R) :
    pullControl θ view (extendControl θ view s) = s := by
  apply control_ext
  · exact Assignment.pullContext_extendContext θ s.1.values
  · exact Assignment.pullContext_extendContext θ s.2.values

theorem extendControl_pullControl {c : D.Elements} {R : Behavior (reindex θ A) c}
    (s : Control view (R.extendContext θ)) :
    extendControl θ view (pullControl θ view s) = s := by
  apply control_ext
  · exact Assignment.extendContext_pullContext θ s.1.values
  · exact Assignment.extendContext_pullContext θ s.2.values

noncomputable def controlBaseEquiv {c : D.Elements} (R : Behavior (reindex θ A) c) :
    Control (baseReadout θ view) R ≃ Control view (R.extendContext θ) where
  toFun := extendControl θ view
  invFun := pullControl θ view
  left_inv := pullControl_extendControl θ view
  right_inv := extendControl_pullControl θ view

noncomputable def controlBasePull :
    BaseSubstitution.native θ A ⋙ context view ⟶ context (baseReadout θ view) where
  app _ := ↾pullControl θ view
  naturality x y h := by
    apply ConcreteCategory.hom_ext
    intro s
    apply control_ext
    · exact (Assignment.basePull θ).naturality_apply h s.1.values
    · exact (Assignment.basePull θ).naturality_apply h s.2.values

noncomputable def controlBaseIso :
    context (baseReadout θ view) ≅ BaseSubstitution.native θ A ⋙ context view :=
  (NatIso.ofComponents (fun x => (controlBaseEquiv θ view x.2).symm.toIso)
    (fun h => (controlBasePull θ view).naturality h)).symm

theorem pullControl_restrict {c : D.Elements} {R S : Behavior (reindex θ A) c}
    (incl : S.Included R) (s : Control view (R.extendContext θ)) :
    pullControl θ view ((tail view).restriction.app
      ⟨_, ⟨S.extendContext θ, R.extendContext θ, incl.extendContext θ⟩⟩ s) =
      (tail (baseReadout θ view)).restriction.app ⟨c, ⟨S, R, incl⟩⟩ (pullControl θ view s) := by
  apply control_ext
  · exact Assignment.pullContext_restrict θ incl s.1.values
  · exact Assignment.pullContext_restrict θ incl s.2.values

noncomputable def controlNegativePull :
    NegativeMap (BaseSubstitution.negativeTail θ (tail view)) (tail (baseReadout θ view)) where
  map := controlBasePull θ view
  preserves := by
    ext x s
    exact (pullControl_restrict θ view x.2.included s).symm

noncomputable def controlNegativePush :
    NegativeMap (tail (baseReadout θ view)) (BaseSubstitution.negativeTail θ (tail view)) where
  map := (controlBaseIso θ view).hom
  preserves := by
    ext x s
    apply (controlBaseEquiv θ view x.2.lower).symm.injective
    change pullControl θ view (extendControl θ view
        ((tail (baseReadout θ view)).restriction.app x s)) =
      pullControl θ view ((tail view).restriction.app ((BaseSubstitution.pairs θ A).obj x)
        (extendControl θ view s))
    exact (pullControl_extendControl θ view
      ((tail (baseReadout θ view)).restriction.app x s)).trans
        ((pullControl_restrict θ view x.2.included (extendControl θ view s)).trans
          (congrArg (fun q => (tail (baseReadout θ view)).restriction.app x q)
            (pullControl_extendControl θ view s))).symm

theorem lengths_pullControl {c : D.Elements} {R : Behavior (reindex θ A) c}
    (s : Control view (R.extendContext θ)) :
    lengths (baseReadout θ view) (pullControl θ view s) = (lengths view s).pullContext θ := by
  apply Assignment.ext
  intro d f a member
  rw [Assignment.pullContext_app]
  change _ + (s.2.values.pullContext θ).app f a member = _
  rw [Assignment.pullContext_app]
  rfl

theorem lengths_extendControl {c : D.Elements} {R : Behavior (reindex θ A) c}
    (s : Control (baseReadout θ view) R) :
    lengths view (extendControl θ view s) = (lengths (baseReadout θ view) s).extendContext θ := by
  apply (Assignment.baseEquiv θ R).symm.injective
  change (lengths view (extendControl θ view s)).pullContext θ =
    ((lengths (baseReadout θ view) s).extendContext θ).pullContext θ
  rw [← lengths_pullControl, pullControl_extendControl, Assignment.pullContext_extendContext]

end MinervaOrder.FutureEvidence.RecordControl

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.baseReadout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.baseReadout

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.pullControl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.pullControl

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.extendControl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.extendControl

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.pullControl_extendControl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.pullControl_extendControl

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.extendControl_pullControl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.extendControl_pullControl

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.controlBaseEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.controlBaseEquiv

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.controlBasePull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.controlBasePull

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.controlBaseIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.controlBaseIso

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.pullControl_restrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.pullControl_restrict

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.controlNegativePull' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.controlNegativePull

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.controlNegativePush' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.controlNegativePush

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.lengths_pullControl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.lengths_pullControl

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.lengths_extendControl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.lengths_extendControl
