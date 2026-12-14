import MinervaOrder.FutureEvidenceDependentProduct

namespace MinervaOrder.FutureEvidence

open CategoryTheory CategoryTheory.Limits

universe u

variable {K L : Type u} [Category.{u} K] [Category.{u} L]

/-- Values at every reachable argument agree along all future transports. -/
structure FutureFamily (J : K ⥤ L) (B : K ⥤ Type u) (c : L) where
  app : ∀ {d}, (c ⟶ J.obj d) → B.obj d
  naturality : ∀ {d e} (f : c ⟶ J.obj d) (g : d ⟶ e),
    B.map g (app f) = app (f ≫ J.map g)

variable {J : K ⥤ L} {B F : K ⥤ Type u}

@[ext]
theorem FutureFamily.ext {c : L} {b b' : FutureFamily J B c}
    (h : ∀ d (f : c ⟶ J.obj d), b.app f = b'.app f) : b = b' := by
  cases b
  cases b'
  congr
  exact funext fun d => funext (h d)

def FutureFamily.restrict {c c' : L} (b : FutureFamily J B c) (f : c ⟶ c') :
    FutureFamily J B c' where
  app g := b.app (f ≫ g)
  naturality g h := by simpa only [Category.assoc] using b.naturality (f ≫ g) h

def FutureFamily.map {c : L} (b : FutureFamily J B c) (β : B ⟶ F) : FutureFamily J F c where
  app f := β.app _ (b.app f)
  naturality f g := by rw [← β.naturality_apply, b.naturality]

def futureFamilyDiagram (J : K ⥤ L) (B : K ⥤ Type u) : L ⥤ Type u where
  obj := FutureFamily J B
  map f := ↾fun b => b.restrict f
  map_id c := by
    ext b d f
    simp [FutureFamily.restrict]
  map_comp f g := by
    ext b d h
    simp [FutureFamily.restrict]

def FutureFamily.sectionsEquiv (J : K ⥤ L) (B : K ⥤ Type u) (c : L) :
    FutureFamily J B c ≃ (StructuredArrow.proj c J ⋙ B).sections where
  toFun b := ⟨fun d => b.app d.hom, fun {d e} g => by
    change B.map g.right (b.app d.hom) = b.app e.hom
    rw [b.naturality, StructuredArrow.w g]⟩
  invFun b := {
    app f := b.val (StructuredArrow.mk f)
    naturality f g := by
      let k : StructuredArrow.mk f ⟶ StructuredArrow.mk (f ≫ J.map g) :=
        StructuredArrow.homMk g (by simp)
      exact b.property k
  }
  left_inv _ := rfl
  right_inv _ := rfl

namespace Algebra

variable {C : Type u} [Category.{u} C] {D E : C ⥤ Type u} (θ : D ⟶ E)

noncomputable def dependentFamilyEquiv (B : D.Elements ⥤ Type u) (c : E.Elements) :
    ((valueDependentProduct θ).obj B).obj c ≃ FutureFamily (CategoryOfElements.map θ) B c :=
  (Types.isLimitEquivSections
    ((CategoryOfElements.map θ).isPointwiseRightKanExtensionRanCounit B c)).trans
      (FutureFamily.sectionsEquiv _ B c).symm

theorem dependentFamilyEquiv_apply (B : D.Elements ⥤ Type u) (c : E.Elements)
    (b : ((valueDependentProduct θ).obj B).obj c) {d : D.Elements}
    (f : c ⟶ (CategoryOfElements.map θ).obj d) :
    (dependentFamilyEquiv θ B c b).app f =
      (dependentProductEvaluation θ B).app d (((valueDependentProduct θ).obj B).map f b) := by
  unfold dependentProductEvaluation valueDependentProductAdjunction
  rw [Functor.ranAdjunction_counit]
  rfl

theorem dependentFamilyEquiv_symm_apply (B : D.Elements ⥤ Type u) (c : E.Elements)
    (b : FutureFamily (CategoryOfElements.map θ) B c) {d : D.Elements}
    (f : c ⟶ (CategoryOfElements.map θ).obj d) :
    (dependentProductEvaluation θ B).app d
        (((valueDependentProduct θ).obj B).map f ((dependentFamilyEquiv θ B c).symm b)) =
      b.app f := by
  simpa only [dependentFamilyEquiv_apply] using
    congrArg (fun k => k.app f) ((dependentFamilyEquiv θ B c).apply_symm_apply b)

theorem dependentFamilyEquiv_restrict (B : D.Elements ⥤ Type u) {c c' : E.Elements}
    (f : c ⟶ c') (b : ((valueDependentProduct θ).obj B).obj c) :
    dependentFamilyEquiv θ B c' (((valueDependentProduct θ).obj B).map f b) =
      (dependentFamilyEquiv θ B c b).restrict f := by
  ext d g
  simp only [FutureFamily.restrict, dependentFamilyEquiv_apply]
  rw [Functor.map_comp_apply]

theorem dependentFamilyEquiv_map {B F : D.Elements ⥤ Type u} (β : B ⟶ F) (c : E.Elements)
    (b : ((valueDependentProduct θ).obj B).obj c) :
    dependentFamilyEquiv θ F c (((valueDependentProduct θ).map β).app c b) =
      (dependentFamilyEquiv θ B c b).map β := by
  ext d f
  simp only [FutureFamily.map, dependentFamilyEquiv_apply]
  rw [← NatTrans.naturality_apply]
  exact congrArg (fun α => α.app d (((valueDependentProduct θ).obj B).map f b))
    ((valueDependentProductAdjunction θ).counit.naturality β)

noncomputable def dependentFamilyIso (B : D.Elements ⥤ Type u) :
    (valueDependentProduct θ).obj B ≅ futureFamilyDiagram (CategoryOfElements.map θ) B :=
  NatIso.ofComponents (fun c => (dependentFamilyEquiv θ B c).toIso) (by
    intro c c' f
    ext b
    exact dependentFamilyEquiv_restrict θ B f b)

theorem dependentFamily_action (X : Algebra D.Elements) (c : E.Elements)
    (R : Behavior ((valueDependentProduct θ).obj X.A) c) {d : D.Elements}
    (f : c ⟶ (CategoryOfElements.map θ).obj d) :
    (dependentFamilyEquiv θ X.A c ((dependentProductObj θ X).a.app c R)).app f =
      X.a.app d (((R.restrict f).precompose (CategoryOfElements.map θ)).map
        (dependentProductEvaluation θ X.A)) := by
  rw [dependentFamilyEquiv_apply]
  change (dependentProductEvaluation θ X.A).app d
      (((valueDependentProduct θ).obj X.A).map f ((dependentProductAction θ X).app c R)) = _
  rw [← (dependentProductAction θ X).naturality_apply f R]
  let evaluated : CategoryOfElements.map θ ⋙ diagram ((valueDependentProduct θ).obj X.A) ⟶ X.A :=
    (contextIso θ ((valueDependentProduct θ).obj X.A)).hom ≫
      map (dependentProductEvaluation θ X.A) ≫ X.a
  have beta := ((valueDependentProductAdjunction θ).homEquiv _ _).symm_apply_apply evaluated
  rw [Adjunction.homEquiv_counit] at beta
  exact congrArg (fun α => α.app d (R.restrict f)) beta

end Algebra
end MinervaOrder.FutureEvidence

/-- info: 'MinervaOrder.FutureEvidence.FutureFamily.ext' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.FutureFamily.ext

/-- info: 'MinervaOrder.FutureEvidence.FutureFamily.restrict' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.FutureFamily.restrict

/-- info: 'MinervaOrder.FutureEvidence.FutureFamily.map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.FutureFamily.map

/-- info: 'MinervaOrder.FutureEvidence.futureFamilyDiagram' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.futureFamilyDiagram

/-- info: 'MinervaOrder.FutureEvidence.FutureFamily.sectionsEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.FutureFamily.sectionsEquiv

/-- info: 'MinervaOrder.FutureEvidence.Algebra.dependentFamilyEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.dependentFamilyEquiv

/-- info: 'MinervaOrder.FutureEvidence.Algebra.dependentFamilyEquiv_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.dependentFamilyEquiv_apply

/-- info: 'MinervaOrder.FutureEvidence.Algebra.dependentFamilyEquiv_symm_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.dependentFamilyEquiv_symm_apply

/-- info: 'MinervaOrder.FutureEvidence.Algebra.dependentFamilyEquiv_restrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.dependentFamilyEquiv_restrict

/-- info: 'MinervaOrder.FutureEvidence.Algebra.dependentFamilyEquiv_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.dependentFamilyEquiv_map

/-- info: 'MinervaOrder.FutureEvidence.Algebra.dependentFamilyIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.dependentFamilyIso

/-- info: 'MinervaOrder.FutureEvidence.Algebra.dependentFamily_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.dependentFamily_action
