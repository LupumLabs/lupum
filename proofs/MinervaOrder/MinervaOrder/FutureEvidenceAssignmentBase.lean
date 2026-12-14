import MinervaOrder.FutureEvidenceAssignmentSelection
import MinervaOrder.FutureEvidenceBaseExtension

/-! Ordinary context substitution preserves assignments at every future witness. -/

namespace MinervaOrder.FutureEvidence

open CategoryTheory FunctorToTypesSlice RestrictedEvidence Refinement

universe u

variable {C : Type u} [Category.{u} C] {D E : C ⥤ Type u} (θ : D ⟶ E)
  {A : E.Elements ⥤ Type u}

theorem Behavior.extendContext_app_map {c d : D.Elements}
    (R : Behavior (reindex θ A) c) (f : c ⟶ d) :
    (R.extendContext θ).app ((CategoryOfElements.map θ).map f) = R.app f :=
  congrArg (fun Q : Behavior (reindex θ A) c => Q.app f) (R.precompose_extendContext θ)

theorem Behavior.mem_extendContext_iff {c : D.Elements}
    (R : Behavior (reindex θ A) c) {d : E.Elements}
    (f : (CategoryOfElements.map θ).obj c ⟶ d) (a : A.obj d) :
    a ∈ (R.extendContext θ).app f ↔
      A.map (ContextLift.endpointIso θ f).inv a ∈ R.app (ContextLift.arrow θ f) := by
  classical
  change a ∈ (R.app (ContextLift.arrow θ f)).image
    (A.map (ContextLift.endpointIso θ f).hom) ↔ _
  constructor
  · intro member
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp member
    rw [← A.map_comp_apply, Iso.hom_inv_id, A.map_id_apply]
    exact hb
  · intro member
    exact Finset.mem_image.mpr ⟨_, member, by
      rw [← A.map_comp_apply, Iso.inv_hom_id, A.map_id_apply]⟩

namespace Assignment

def precompose {K : Type u} [Category.{u} K] (J : K ⥤ C)
    {B : C ⥤ Type u} {c : K} {R : Behavior B (J.obj c)} (s : Assignment R) :
    Assignment (R.precompose J) where
  app f a member := s.app (J.map f) a member
  coherent f g a member := by
    change s.app (J.map (f ≫ g)) (B.map (J.map g) a) _ = _
    exact (s.app_congr (J.map_comp f g)).trans (s.coherent (J.map f) (J.map g) a member)

noncomputable def extendContext {c : D.Elements} {R : Behavior (reindex θ A) c}
    (s : Assignment R) : Assignment (R.extendContext θ) where
  app f a member := s.app (ContextLift.arrow θ f)
    (A.map (ContextLift.endpointIso θ f).inv a)
    ((R.mem_extendContext_iff θ f a).mp member)
  coherent f g a member := by
    have square : g ≫ (ContextLift.endpointIso θ (f ≫ g)).inv =
        (ContextLift.endpointIso θ f).inv ≫
          (CategoryOfElements.map θ).map (ContextLift.step θ f g) := by
      apply (cancel_mono (ContextLift.endpointIso θ (f ≫ g)).hom).mp
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
        ContextLift.step_square, Iso.inv_hom_id_assoc]
    have value : A.map (ContextLift.endpointIso θ (f ≫ g)).inv (A.map g a) =
        (reindex θ A).map (ContextLift.step θ f g)
          (A.map (ContextLift.endpointIso θ f).inv a) := by
      change A.map _ (A.map _ a) = A.map _ (A.map _ a)
      rw [← A.map_comp_apply, ← A.map_comp_apply, square]
    dsimp only
    simpa only [ContextLift.arrow_step, ← value]
      using s.coherent (ContextLift.arrow θ f) (ContextLift.step θ f g)
        (A.map (ContextLift.endpointIso θ f).inv a)
        ((R.mem_extendContext_iff θ f a).mp member)

theorem extendContext_app_map {c d : D.Elements} {R : Behavior (reindex θ A) c}
    (s : Assignment R) (f : c ⟶ d) (a : (reindex θ A).obj d)
    (member : a ∈ R.app f)
    (extended : a ∈ (R.extendContext θ).app ((CategoryOfElements.map θ).map f)) :
    (s.extendContext θ).app ((CategoryOfElements.map θ).map f) a extended =
      s.app f a member := by
  have moved := s.coherent (ContextLift.arrow θ ((CategoryOfElements.map θ).map f))
    (ContextLift.sourceIso θ f).hom
    (A.map (ContextLift.endpointIso θ ((CategoryOfElements.map θ).map f)).inv a)
    ((R.mem_extendContext_iff θ _ a).mp extended)
  change s.app _ (A.map ((CategoryOfElements.map θ).map (ContextLift.sourceIso θ f).hom)
    (A.map (ContextLift.endpointIso θ ((CategoryOfElements.map θ).map f)).inv a)) _ = _ at moved
  simp only [ContextLift.source_factor, ContextLift.source_map, ← A.map_comp_apply,
    Iso.inv_hom_id, A.map_id_apply] at moved
  exact moved.symm

def cast {B : C ⥤ Type u} {c : C} {R S : Behavior B c} (same : R = S)
    (s : Assignment R) : Assignment S := same ▸ s

theorem cast_app {B : C ⥤ Type u} {c d : C} {R S : Behavior B c} (same : R = S)
    (s : Assignment R) (f : c ⟶ d) (a : B.obj d) (member : a ∈ S.app f) :
    (s.cast same).app f a member = s.app f a (same ▸ member) := by
  subst S
  rfl

noncomputable def pullContext {c : D.Elements} {R : Behavior (reindex θ A) c}
    (s : Assignment (R.extendContext θ)) : Assignment R :=
  (s.precompose (CategoryOfElements.map θ)).cast (R.precompose_extendContext θ)

theorem pullContext_app {c d : D.Elements} {R : Behavior (reindex θ A) c}
    (s : Assignment (R.extendContext θ)) (f : c ⟶ d)
    (a : (reindex θ A).obj d) (member : a ∈ R.app f) :
    (s.pullContext θ).app f a member = s.app ((CategoryOfElements.map θ).map f) a
      (by
        have same := congrArg (fun Q : Behavior (reindex θ A) c => Q.app f)
          (R.precompose_extendContext θ)
        exact same.symm ▸ member) :=
  cast_app _ _ _ _ _

theorem pullContext_extendContext {c : D.Elements} {R : Behavior (reindex θ A) c}
    (s : Assignment R) : (s.extendContext θ).pullContext θ = s := by
  apply Assignment.ext
  intro d f a member
  rw [pullContext_app]
  exact extendContext_app_map θ s f a member _

theorem precompose_injective {c : D.Elements}
    {R : Behavior A ((CategoryOfElements.map θ).obj c)} :
    Function.Injective (precompose (CategoryOfElements.map θ) (R := R)) := by
  intro s t same
  apply Assignment.ext
  intro d f a member
  let i := ContextLift.endpointIso θ f
  have small : A.map i.inv a ∈ R.app ((CategoryOfElements.map θ).map (ContextLift.arrow θ f)) := by
    have moved := R.transport f i.inv member
    have factor : f ≫ i.inv = (CategoryOfElements.map θ).map (ContextLift.arrow θ f) := by
      exact (Iso.comp_inv_eq i).mpr (ContextLift.factor θ f).symm
    simpa only [factor] using moved
  have hs := s.coherent ((CategoryOfElements.map θ).map (ContextLift.arrow θ f)) i.hom
    (A.map i.inv a) small
  have ht := t.coherent ((CategoryOfElements.map θ).map (ContextLift.arrow θ f)) i.hom
    (A.map i.inv a) small
  have reads := congrArg (fun q : Assignment (R.precompose (CategoryOfElements.map θ)) =>
    q.app (ContextLift.arrow θ f) (A.map i.inv a) small) same
  dsimp only [precompose] at reads
  dsimp only [i] at hs ht
  simp only [ContextLift.factor, ← A.map_comp_apply, Iso.inv_hom_id, A.map_id_apply] at hs ht
  exact hs.trans (reads.trans ht.symm)

theorem cast_injective {B : C ⥤ Type u} {c : C} {R S : Behavior B c} (same : R = S) :
    Function.Injective (cast same) := by
  subst S
  exact fun _ _ same => same

theorem extendContext_pullContext {c : D.Elements} {R : Behavior (reindex θ A) c}
    (s : Assignment (R.extendContext θ)) : (s.pullContext θ).extendContext θ = s := by
  apply precompose_injective θ
  apply cast_injective (R.precompose_extendContext θ)
  exact pullContext_extendContext θ (s.pullContext θ)

noncomputable def baseEquiv {c : D.Elements} (R : Behavior (reindex θ A) c) :
    Assignment R ≃ Assignment (R.extendContext θ) where
  toFun := extendContext θ
  invFun := pullContext θ
  left_inv := pullContext_extendContext θ
  right_inv := extendContext_pullContext θ

noncomputable def basePull : BaseSubstitution.native θ A ⋙ assign A ⟶ assign (reindex θ A) where
  app _ := ↾pullContext θ
  naturality x y h := by
    apply ConcreteCategory.hom_ext
    intro s
    apply Assignment.ext
    intro d f a member
    change ((s.world _ ((BaseSubstitution.native θ A).map h).property).pullContext θ).app f a member =
      ((s.pullContext θ).world h.val h.property).app f a member
    rw [pullContext_app]
    change s.app ((CategoryOfElements.map θ).map h.val ≫ (CategoryOfElements.map θ).map f) a _ =
      (s.pullContext θ).app (h.val ≫ f) a _
    rw [pullContext_app]
    exact s.app_congr ((CategoryOfElements.map θ).map_comp h.val f).symm

noncomputable def baseIso : assign (reindex θ A) ≅ BaseSubstitution.native θ A ⋙ assign A :=
  (NatIso.ofComponents (fun x => (baseEquiv θ x.2).symm.toIso)
    (fun h => (basePull θ).naturality h)).symm

theorem pullContext_restrict {c : D.Elements} {R S : Behavior (reindex θ A) c}
    (incl : S.Included R) (s : Assignment (R.extendContext θ)) :
    (s.restrict (incl.extendContext θ)).pullContext θ = (s.pullContext θ).restrict incl := by
  apply Assignment.ext
  intro d f a member
  rw [pullContext_app]
  change s.app ((CategoryOfElements.map θ).map f) a _ = (s.pullContext θ).app f a _
  rw [pullContext_app]

noncomputable def baseNegativePull :
    NegativeMap (BaseSubstitution.negativeTail θ (assignTail A)) (assignTail (reindex θ A)) where
  map := basePull θ
  preserves := by
    ext x s
    exact (pullContext_restrict θ x.2.included s).symm

noncomputable def baseNegativePush :
    NegativeMap (assignTail (reindex θ A)) (BaseSubstitution.negativeTail θ (assignTail A)) where
  map := (baseIso θ).hom
  preserves := by
    ext x s
    apply (baseEquiv θ x.2.lower).symm.injective
    change ((s.restrict x.2.included).extendContext θ).pullContext θ =
      ((s.extendContext θ).restrict (x.2.included.extendContext θ)).pullContext θ
    exact (pullContext_extendContext θ (s.restrict x.2.included)).trans
      ((pullContext_restrict θ x.2.included (s.extendContext θ)).trans
        (congrArg (restrict x.2.included) (pullContext_extendContext θ s))).symm

end Assignment

end MinervaOrder.FutureEvidence

/-- info: 'MinervaOrder.FutureEvidence.Behavior.extendContext_app_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.extendContext_app_map

/-- info: 'MinervaOrder.FutureEvidence.Behavior.mem_extendContext_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.mem_extendContext_iff

/-- info: 'MinervaOrder.FutureEvidence.Assignment.precompose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.precompose

/-- info: 'MinervaOrder.FutureEvidence.Assignment.extendContext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.extendContext

/-- info: 'MinervaOrder.FutureEvidence.Assignment.extendContext_app_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.extendContext_app_map

/-- info: 'MinervaOrder.FutureEvidence.Assignment.cast' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.cast

/-- info: 'MinervaOrder.FutureEvidence.Assignment.cast_app' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.cast_app

/-- info: 'MinervaOrder.FutureEvidence.Assignment.pullContext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.pullContext

/-- info: 'MinervaOrder.FutureEvidence.Assignment.pullContext_app' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.pullContext_app

/-- info: 'MinervaOrder.FutureEvidence.Assignment.pullContext_extendContext' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.pullContext_extendContext

/-- info: 'MinervaOrder.FutureEvidence.Assignment.precompose_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.precompose_injective

/-- info: 'MinervaOrder.FutureEvidence.Assignment.cast_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.cast_injective

/-- info: 'MinervaOrder.FutureEvidence.Assignment.extendContext_pullContext' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.extendContext_pullContext

/-- info: 'MinervaOrder.FutureEvidence.Assignment.baseEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.baseEquiv

/-- info: 'MinervaOrder.FutureEvidence.Assignment.basePull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.basePull

/-- info: 'MinervaOrder.FutureEvidence.Assignment.baseIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.baseIso

/-- info: 'MinervaOrder.FutureEvidence.Assignment.pullContext_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.pullContext_restrict

/-- info: 'MinervaOrder.FutureEvidence.Assignment.baseNegativePull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.baseNegativePull

/-- info: 'MinervaOrder.FutureEvidence.Assignment.baseNegativePush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.baseNegativePush
