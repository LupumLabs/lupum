import MinervaOrder.FunctorToTypesIso

namespace MinervaOrder.FunctorToTypesSigma

open CategoryTheory FunctorToTypesSlice RestrictedEvidence

universe u

variable {C : Type u} [Category.{u} C] {Γ : C ⥤ Type u}
variable (A : Γ.Elements ⥤ Type u) (B : (totalFunctor A).Elements ⥤ Type u)

/-- The second component remains indexed by the actual first component. -/
def sigma : Γ.Elements ⥤ Type u := totalFunctor (flattenElements A ⋙ B)

/-- Reassociation preserves the world, context, witness, and dependent payload. -/
def displayIso : totalFunctor B ≅ totalFunctor (sigma A B) :=
  NatIso.ofComponents (fun _ => Equiv.toIso {
    toFun := fun x => ⟨x.1.1, ⟨x.1.2, x.2⟩⟩
    invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }) (by
      intro c d f
      ext x
      rfl)

theorem displayIso_projection :
    (displayIso A B).hom ≫ totalProjection (sigma A B) =
      totalProjection B ≫ totalProjection A := rfl

theorem sigma_reindex {Δ : C ⥤ Type u} (θ : Δ ⟶ Γ) :
    reindex θ (sigma A B) =
      sigma (reindex θ A) (reindex (extensionMap θ A) B) := rfl

theorem displayIso_substitution {Δ : C ⥤ Type u} (θ : Δ ⟶ Γ) :
    extensionMap (extensionMap θ A) B ≫ (displayIso A B).hom =
      (displayIso (reindex θ A) (reindex (extensionMap θ A) B)).hom ≫
        extensionMap θ (sigma A B) := rfl

def associator (D : (totalFunctor B).Elements ⥤ Type u) :
    sigma A (sigma B D) ≅
      sigma (sigma A B) (reindex (displayIso A B).inv D) :=
  NatIso.ofComponents (fun _ => Equiv.toIso {
    toFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
    invFun := fun x => ⟨x.1.1, ⟨x.1.2, x.2⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }) (by
      intro c d f
      ext x
      rfl)

/-- Nested value reassociation agrees with the same change of display contexts. -/
theorem associator_display (D : (totalFunctor B).Elements ⥤ Type u) :
    extensionMap (displayIso A B).inv D ≫
        (displayIso B D).hom ≫ (displayIso A (sigma B D)).hom ≫
        totalNatTrans (associator A B D).hom =
      (displayIso (sigma A B) (reindex (displayIso A B).inv D)).hom := rfl

/-- The sum universal property uses the full displayed second-component family. -/
def homEquiv (D : Γ.Elements ⥤ Type u) :
    (sigma A B ⟶ D) ≃ (B ⟶ reindex (totalProjection A) D) where
  toFun f := {
    app x := ↾fun b => f.app ⟨x.1, x.2.1⟩ ⟨x.2.2, b⟩
    naturality := by
      intro x y k
      rcases x with ⟨x, γ, a⟩
      rcases y with ⟨y, δ, a'⟩
      rcases k with ⟨k, h⟩
      change x ⟶ y at k
      have hγ := congrArg Sigma.fst h
      change Γ.map k γ = δ at hγ
      subst δ
      have ha := eq_of_heq (Sigma.mk.inj h).2
      change A.map (CategoryOfElements.homMk _ _ k rfl) a = a' at ha
      subst a'
      ext b
      exact f.naturality_apply
        (CategoryOfElements.homMk ⟨x, γ⟩ ⟨y, Γ.map k γ⟩ k rfl) ⟨a, b⟩ }
  invFun f := {
    app x := ↾fun ab => f.app ⟨x.1, ⟨x.2, ab.1⟩⟩ ab.2
    naturality := by
      intro x y k
      rcases x with ⟨x, γ⟩
      rcases y with ⟨y, δ⟩
      rcases k with ⟨k, h⟩
      change x ⟶ y at k
      change Γ.map k γ = δ at h
      subst δ
      ext ab
      exact f.naturality_apply
        (CategoryOfElements.homMk (⟨x, ⟨γ, ab.1⟩⟩ : (totalFunctor A).Elements)
          ⟨y, (totalFunctor A).map k ⟨γ, ab.1⟩⟩ k rfl) ab.2 }
  left_inv _ := rfl
  right_inv _ := rfl

theorem homEquiv_natural {D E : Γ.Elements ⥤ Type u}
    (f : sigma A B ⟶ D) (g : D ⟶ E) :
    homEquiv A B E (f ≫ g) =
      homEquiv A B D f ≫ Functor.whiskerLeft (CategoryOfElements.map (totalProjection A)) g := rfl

def sigmaFunctor : ((totalFunctor A).Elements ⥤ Type u) ⥤ (Γ.Elements ⥤ Type u) where
  obj := sigma A
  map f := totalNatTrans (Functor.whiskerLeft (flattenElements A) f)
  map_id _ := rfl
  map_comp _ _ := rfl

def adjunction : sigmaFunctor A ⊣ elementsPrecomp (totalProjection A) :=
  Adjunction.mkOfHomEquiv {
    homEquiv := homEquiv A
    homEquiv_naturality_left_symm := by intros; rfl
    homEquiv_naturality_right := by intros; rfl }

theorem homEquiv_substitution {Δ : C ⥤ Type u} (θ : Δ ⟶ Γ)
    {D : Γ.Elements ⥤ Type u} (f : sigma A B ⟶ D) :
    homEquiv (reindex θ A) (reindex (extensionMap θ A) B) (reindex θ D)
        (Functor.whiskerLeft (CategoryOfElements.map θ) f) =
      Functor.whiskerLeft (CategoryOfElements.map (extensionMap θ A)) (homEquiv A B D f) := rfl

noncomputable def elimination (P Q : (totalFunctor (sigma A B)).Elements ⥤ Type u) :
    (P ⟶ Q) ≃
      (reindex (displayIso A B).hom P ⟶ reindex (displayIso A B).hom Q) :=
  FunctorToTypesIso.homEquiv (displayIso A B) P Q

theorem elimination_beta {P Q : (totalFunctor (sigma A B)).Elements ⥤ Type u}
    (f : reindex (displayIso A B).hom P ⟶ reindex (displayIso A B).hom Q) :
    elimination A B P Q ((elimination A B P Q).symm f) = f :=
  (elimination A B P Q).apply_symm_apply f

theorem elimination_eta {P Q : (totalFunctor (sigma A B)).Elements ⥤ Type u}
    (f : P ⟶ Q) : (elimination A B P Q).symm (elimination A B P Q f) = f :=
  (elimination A B P Q).symm_apply_apply f

theorem eliminate_substitution {Δ : C ⥤ Type u} (θ : Δ ⟶ Γ)
    {P Q : (totalFunctor (sigma A B)).Elements ⥤ Type u}
    (f : reindex (displayIso A B).hom P ⟶ reindex (displayIso A B).hom Q) :
    let e := displayIso (reindex θ A) (reindex (extensionMap θ A) B)
    let τ := extensionMap θ (sigma A B)
    let σ := extensionMap (extensionMap θ A) B
    let comparison := FunctorToTypesIso.reindexSquareIso
      (displayIso A B) e τ σ (displayIso_substitution A B θ)
    (elementsPrecomp τ).map ((elimination A B P Q).symm f) =
      (FunctorToTypesIso.homEquiv e (reindex τ P) (reindex τ Q)).symm
        (comparison.hom.app P ≫ (elementsPrecomp σ).map f ≫ comparison.inv.app Q) :=
  FunctorToTypesIso.eliminate_reindex (displayIso A B)
    (displayIso (reindex θ A) (reindex (extensionMap θ A) B))
    (extensionMap θ (sigma A B)) (extensionMap (extensionMap θ A) B)
    (displayIso_substitution A B θ) f

end MinervaOrder.FunctorToTypesSigma

/-- info: 'MinervaOrder.FunctorToTypesSigma.associator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesSigma.associator

/-- info: 'MinervaOrder.FunctorToTypesSigma.associator_display' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesSigma.associator_display

/-- info: 'MinervaOrder.FunctorToTypesSigma.sigma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesSigma.sigma

/-- info: 'MinervaOrder.FunctorToTypesSigma.displayIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesSigma.displayIso

/-- info: 'MinervaOrder.FunctorToTypesSigma.displayIso_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesSigma.displayIso_projection

/-- info: 'MinervaOrder.FunctorToTypesSigma.sigma_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesSigma.sigma_reindex

/-- info: 'MinervaOrder.FunctorToTypesSigma.displayIso_substitution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesSigma.displayIso_substitution

/-- info: 'MinervaOrder.FunctorToTypesSigma.homEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesSigma.homEquiv

/-- info: 'MinervaOrder.FunctorToTypesSigma.homEquiv_natural' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesSigma.homEquiv_natural

/-- info: 'MinervaOrder.FunctorToTypesSigma.sigmaFunctor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesSigma.sigmaFunctor

/-- info: 'MinervaOrder.FunctorToTypesSigma.adjunction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesSigma.adjunction

/-- info: 'MinervaOrder.FunctorToTypesSigma.homEquiv_substitution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesSigma.homEquiv_substitution

/-- info: 'MinervaOrder.FunctorToTypesSigma.elimination' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesSigma.elimination

/-- info: 'MinervaOrder.FunctorToTypesSigma.elimination_beta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesSigma.elimination_beta

/-- info: 'MinervaOrder.FunctorToTypesSigma.elimination_eta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesSigma.elimination_eta

/-- info: 'MinervaOrder.FunctorToTypesSigma.eliminate_substitution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesSigma.eliminate_substitution
