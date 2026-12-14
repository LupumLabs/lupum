import MinervaOrder.FutureEvidenceMonad

namespace MinervaOrder.FutureEvidence

open CategoryTheory

universe u

variable {C : Type u} [Category.{u} C] {B : C ⥤ Type u}

open scoped Classical in
theorem Behavior.image_iso {c d e : C} (R : Behavior B c) (f : c ⟶ d) (i : d ≅ e) :
    (R.app f).image (B.map i.hom) = R.app (f ≫ i.hom) := by
  classical
  ext b
  constructor
  · intro member
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp member
    exact R.transport f i.hom ha
  · intro member
    refine Finset.mem_image.mpr ⟨B.map i.inv b, ?_, ?_⟩
    · simpa using R.transport (f ≫ i.hom) i.inv member
    · rw [← B.map_comp_apply]
      simp

variable {D E : C ⥤ Type u} (θ : D ⟶ E)

namespace ContextLift

def target {c : D.Elements} {d : E.Elements} (f : (CategoryOfElements.map θ).obj c ⟶ d) :
    D.Elements := ⟨d.1, D.map f.val c.2⟩

def arrow {c : D.Elements} {d : E.Elements} (f : (CategoryOfElements.map θ).obj c ⟶ d) :
    c ⟶ target θ f := CategoryOfElements.homMk _ _ f.val rfl

def endpointIso {c : D.Elements} {d : E.Elements}
    (f : (CategoryOfElements.map θ).obj c ⟶ d) :
    (CategoryOfElements.map θ).obj (target θ f) ≅ d :=
  CategoryOfElements.isoMk _ _ (Iso.refl d.1) (by
    change E.map (𝟙 d.1) (θ.app d.1 (D.map f.val c.2)) = d.2
    rw [E.map_id_apply, θ.naturality_apply]
    exact f.property)

theorem factor {c : D.Elements} {d : E.Elements}
    (f : (CategoryOfElements.map θ).obj c ⟶ d) :
    (CategoryOfElements.map θ).map (arrow θ f) ≫ (endpointIso θ f).hom = f := by
  apply CategoryOfElements.ext
  change f.val ≫ 𝟙 d.1 = f.val
  exact Category.comp_id _

def step {c : D.Elements} {d e : E.Elements}
    (f : (CategoryOfElements.map θ).obj c ⟶ d) (g : d ⟶ e) :
    target θ f ⟶ target θ (f ≫ g) :=
  CategoryOfElements.homMk _ _ g.val (by
    change D.map g.val (D.map f.val c.2) = D.map (f.val ≫ g.val) c.2
    rw [D.map_comp_apply])

theorem arrow_step {c : D.Elements} {d e : E.Elements}
    (f : (CategoryOfElements.map θ).obj c ⟶ d) (g : d ⟶ e) :
    arrow θ f ≫ step θ f g = arrow θ (f ≫ g) := rfl

theorem step_square {c : D.Elements} {d e : E.Elements}
    (f : (CategoryOfElements.map θ).obj c ⟶ d) (g : d ⟶ e) :
    (CategoryOfElements.map θ).map (step θ f g) ≫ (endpointIso θ (f ≫ g)).hom =
      (endpointIso θ f).hom ≫ g := by
  apply CategoryOfElements.ext
  change g.val ≫ 𝟙 e.1 = 𝟙 d.1 ≫ g.val
  simp

def sourceIso {c d : D.Elements} (f : c ⟶ d) :
    target θ ((CategoryOfElements.map θ).map f) ≅ d :=
  CategoryOfElements.isoMk _ _ (Iso.refl d.1) (by
    change D.map (𝟙 d.1) (D.map f.val c.2) = d.2
    rw [D.map_id_apply]
    exact f.property)

theorem source_factor {c d : D.Elements} (f : c ⟶ d) :
    arrow θ ((CategoryOfElements.map θ).map f) ≫ (sourceIso θ f).hom = f := by
  apply CategoryOfElements.ext
  change f.val ≫ 𝟙 d.1 = f.val
  exact Category.comp_id _

theorem source_map {c d : D.Elements} (f : c ⟶ d) :
    (CategoryOfElements.map θ).map (sourceIso θ f).hom =
      (endpointIso θ ((CategoryOfElements.map θ).map f)).hom := rfl

end ContextLift

variable {B : E.Elements ⥤ Type u}

/-- Forward context trajectories reconstruct every future fibre, without predecessor lifting. -/
noncomputable def Behavior.extendContext {c : D.Elements}
    (R : Behavior (CategoryOfElements.map θ ⋙ B) c) :
    Behavior B ((CategoryOfElements.map θ).obj c) := by
  classical
  refine ⟨fun f => (R.app (ContextLift.arrow θ f)).image (B.map (ContextLift.endpointIso θ f).hom), ?_⟩
  intro d e f g b member
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp member
  refine Finset.mem_image.mpr
    ⟨B.map ((CategoryOfElements.map θ).map (ContextLift.step θ f g)) a, ?_, ?_⟩
  · have moved := R.transport (ContextLift.arrow θ f) (ContextLift.step θ f g) ha
    rw [ContextLift.arrow_step] at moved
    exact moved
  · rw [← B.map_comp_apply, ← B.map_comp_apply, ContextLift.step_square]

theorem Behavior.extendContext_precompose {c : D.Elements}
    (R : Behavior B ((CategoryOfElements.map θ).obj c)) :
    (R.precompose (CategoryOfElements.map θ)).extendContext θ = R := by
  classical
  apply Behavior.ext
  intro d f
  change (R.app ((CategoryOfElements.map θ).map (ContextLift.arrow θ f))).image
    (B.map (ContextLift.endpointIso θ f).hom) = R.app f
  rw [R.image_iso, ContextLift.factor]

theorem Behavior.precompose_extendContext {c : D.Elements}
    (R : Behavior (CategoryOfElements.map θ ⋙ B) c) :
    (R.extendContext θ).precompose (CategoryOfElements.map θ) = R := by
  classical
  apply Behavior.ext
  intro d f
  change (R.app (ContextLift.arrow θ ((CategoryOfElements.map θ).map f))).image
    (B.map (ContextLift.endpointIso θ ((CategoryOfElements.map θ).map f)).hom) = R.app f
  rw [← ContextLift.source_map]
  change (R.app (ContextLift.arrow θ ((CategoryOfElements.map θ).map f))).image
    ((CategoryOfElements.map θ ⋙ B).map (ContextLift.sourceIso θ f).hom) = R.app f
  rw [R.image_iso, ContextLift.source_factor]

noncomputable def contextEquiv (c : D.Elements) :
    Behavior B ((CategoryOfElements.map θ).obj c) ≃
      Behavior (CategoryOfElements.map θ ⋙ B) c where
  toFun R := R.precompose (CategoryOfElements.map θ)
  invFun R := R.extendContext θ
  left_inv := Behavior.extendContext_precompose θ
  right_inv := Behavior.precompose_extendContext θ

/-- The comparison is invertible for every ordinary natural context substitution. -/
noncomputable def contextIso (B : E.Elements ⥤ Type u) :
    CategoryOfElements.map θ ⋙ diagram B ≅ diagram (CategoryOfElements.map θ ⋙ B) :=
  NatIso.ofComponents (fun c => (contextEquiv θ (B := B) c).toIso)
    (fun f => (comparison (CategoryOfElements.map θ) B).naturality f)

theorem contextIso_hom (B : E.Elements ⥤ Type u) :
    (contextIso θ B).hom = comparison (CategoryOfElements.map θ) B := rfl

theorem contextIso_natural {B F : E.Elements ⥤ Type u} (β : B ⟶ F) :
    Functor.whiskerLeft (CategoryOfElements.map θ) (map β) ≫ (contextIso θ F).hom =
      (contextIso θ B).hom ≫ map (Functor.whiskerLeft (CategoryOfElements.map θ) β) := by
  ext c R
  apply Behavior.ext
  intro d f
  rfl

theorem contextIso_unit (c : D.Elements) (b : B.obj ((CategoryOfElements.map θ).obj c)) :
    (contextIso θ B).hom.app c (Behavior.pure b) =
      Behavior.pure (B := CategoryOfElements.map θ ⋙ B) b := rfl

theorem contextIso_multiplication (c : D.Elements)
    (R : Behavior (diagram B) ((CategoryOfElements.map θ).obj c)) :
    (contextIso θ B).hom.app c R.join =
      (((contextIso θ (diagram B)).hom.app c R).map (contextIso θ B).hom).join :=
  comparison_multiplication (CategoryOfElements.map θ) c R

theorem Behavior.extendContext_pure (c : D.Elements)
    (b : B.obj ((CategoryOfElements.map θ).obj c)) :
    (Behavior.pure (B := CategoryOfElements.map θ ⋙ B) b).extendContext θ =
      Behavior.pure b := by
  apply (contextEquiv θ (B := B) c).injective
  exact Behavior.precompose_extendContext θ (Behavior.pure b)

theorem Behavior.extendContext_map {F : E.Elements ⥤ Type u} (β : B ⟶ F)
    {c : D.Elements} (R : Behavior (CategoryOfElements.map θ ⋙ B) c) :
    (R.map (Functor.whiskerLeft (CategoryOfElements.map θ) β)).extendContext θ =
      (R.extendContext θ).map β := by
  apply (contextEquiv θ (B := F) c).injective
  have natural := congrArg (fun α => α.app c (R.extendContext θ)) (contextIso_natural θ β)
  change ((R.extendContext θ).map β).precompose (CategoryOfElements.map θ) =
    ((R.extendContext θ).precompose (CategoryOfElements.map θ)).map
      (Functor.whiskerLeft (CategoryOfElements.map θ) β) at natural
  change ((R.map (Functor.whiskerLeft (CategoryOfElements.map θ) β)).extendContext θ).precompose
    (CategoryOfElements.map θ) = ((R.extendContext θ).map β).precompose (CategoryOfElements.map θ)
  rw [Behavior.precompose_extendContext] at natural ⊢
  exact natural.symm

theorem Behavior.extendContext_join {c : D.Elements}
    (R : Behavior (diagram (CategoryOfElements.map θ ⋙ B)) c) :
    R.join.extendContext θ =
      ((R.map (contextIso θ B).inv).extendContext θ).join := by
  apply (contextEquiv θ (B := B) c).injective
  change (R.join.extendContext θ).precompose (CategoryOfElements.map θ) =
    (((R.map (contextIso θ B).inv).extendContext θ).join).precompose (CategoryOfElements.map θ)
  rw [Behavior.precompose_extendContext, comparison_multiplication,
    Behavior.precompose_extendContext]
  change R.join = ((R.map (contextIso θ B).inv).map (contextIso θ B).hom).join
  have maps := congrArg (fun α => α.app c R)
    (functor.map_comp (contextIso θ B).inv (contextIso θ B).hom)
  change R.map ((contextIso θ B).inv ≫ (contextIso θ B).hom) =
    (R.map (contextIso θ B).inv).map (contextIso θ B).hom at maps
  rw [Iso.inv_hom_id] at maps
  have identity := congrArg (fun α => α.app c R) (functor.map_id (diagram (CategoryOfElements.map θ ⋙ B)))
  change R.map (𝟙 _) = R at identity
  rw [← maps, identity]

theorem contextIso_identity (B : D.Elements ⥤ Type u) (c : D.Elements)
    (R : Behavior B c) : (contextIso (𝟙 D) B).hom.app c R = R := by
  apply Behavior.ext
  intro d f
  rfl

theorem contextIso_composition {F : C ⥤ Type u} (ρ : E ⟶ F)
    (B : F.Elements ⥤ Type u) (c : D.Elements)
    (R : Behavior B ((CategoryOfElements.map (θ ≫ ρ)).obj c)) :
    (contextIso (θ ≫ ρ) B).hom.app c R =
      (contextIso θ (CategoryOfElements.map ρ ⋙ B)).hom.app c
        ((contextIso ρ B).hom.app ((CategoryOfElements.map θ).obj c) R) := rfl

theorem Behavior.extendContext_identity (B : D.Elements ⥤ Type u) (c : D.Elements)
    (R : Behavior B c) : R.extendContext (𝟙 D) = R := by
  apply (contextEquiv (𝟙 D) (B := B) c).injective
  change (R.extendContext (𝟙 D)).precompose (CategoryOfElements.map (𝟙 D)) =
    R.precompose (CategoryOfElements.map (𝟙 D))
  rw [Behavior.precompose_extendContext]
  exact (contextIso_identity B c R).symm

theorem Behavior.extendContext_composition {F : C ⥤ Type u} (ρ : E ⟶ F)
    (B : F.Elements ⥤ Type u) (c : D.Elements)
    (R : Behavior (CategoryOfElements.map (θ ≫ ρ) ⋙ B) c) :
    (R.extendContext θ (B := CategoryOfElements.map ρ ⋙ B)).extendContext ρ =
      R.extendContext (θ ≫ ρ) := by
  apply (contextEquiv (θ ≫ ρ) (B := B) c).injective
  change (((R.extendContext θ (B := CategoryOfElements.map ρ ⋙ B)).extendContext ρ).precompose
      (CategoryOfElements.map ρ)).precompose (CategoryOfElements.map θ) =
    (R.extendContext (θ ≫ ρ)).precompose (CategoryOfElements.map (θ ≫ ρ))
  rw [Behavior.precompose_extendContext, Behavior.precompose_extendContext,
    Behavior.precompose_extendContext]

end MinervaOrder.FutureEvidence

/-- info: 'MinervaOrder.FutureEvidence.Behavior.image_iso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.image_iso

/-- info: 'MinervaOrder.FutureEvidence.Behavior.extendContext_precompose' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.extendContext_precompose

/-- info: 'MinervaOrder.FutureEvidence.Behavior.precompose_extendContext' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.precompose_extendContext

/-- info: 'MinervaOrder.FutureEvidence.contextIso_hom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.contextIso_hom

/-- info: 'MinervaOrder.FutureEvidence.contextIso_natural' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.contextIso_natural

/-- info: 'MinervaOrder.FutureEvidence.contextIso_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.contextIso_unit

/-- info: 'MinervaOrder.FutureEvidence.contextIso_multiplication' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.contextIso_multiplication

/-- info: 'MinervaOrder.FutureEvidence.contextIso_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.contextIso_identity

/-- info: 'MinervaOrder.FutureEvidence.contextIso_composition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.contextIso_composition

/-- info: 'MinervaOrder.FutureEvidence.Behavior.extendContext_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.extendContext_identity

/-- info: 'MinervaOrder.FutureEvidence.Behavior.extendContext_composition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.extendContext_composition

/-- info: 'MinervaOrder.FutureEvidence.contextEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.contextEquiv

/-- info: 'MinervaOrder.FutureEvidence.contextIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.contextIso

/-- info: 'MinervaOrder.FutureEvidence.Behavior.extendContext_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.extendContext_pure

/-- info: 'MinervaOrder.FutureEvidence.Behavior.extendContext_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.extendContext_map

/-- info: 'MinervaOrder.FutureEvidence.Behavior.extendContext_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.extendContext_join

/-- info: 'MinervaOrder.FutureEvidence.ContextLift.target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ContextLift.target

/-- info: 'MinervaOrder.FutureEvidence.ContextLift.arrow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ContextLift.arrow

/-- info: 'MinervaOrder.FutureEvidence.ContextLift.endpointIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ContextLift.endpointIso

/-- info: 'MinervaOrder.FutureEvidence.ContextLift.factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ContextLift.factor

/-- info: 'MinervaOrder.FutureEvidence.ContextLift.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ContextLift.step

/-- info: 'MinervaOrder.FutureEvidence.ContextLift.arrow_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ContextLift.arrow_step

/-- info: 'MinervaOrder.FutureEvidence.ContextLift.step_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ContextLift.step_square

/-- info: 'MinervaOrder.FutureEvidence.ContextLift.sourceIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ContextLift.sourceIso

/-- info: 'MinervaOrder.FutureEvidence.ContextLift.source_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ContextLift.source_factor

/-- info: 'MinervaOrder.FutureEvidence.ContextLift.source_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ContextLift.source_map
