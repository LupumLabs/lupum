import MinervaOrder.FutureEvidenceAlgebraTelescope

/-!
# Native algebra substitution through a lifted context map

Factor the element lift through actual total contexts. The native comparison
is invertible without injectivity or predecessor lifting.
-/

namespace MinervaOrder.FutureEvidence

open CategoryTheory FunctorToTypesSlice RestrictedEvidence

universe u

variable {C : Type u} [Category.{u} C] {D E : C ⥤ Type u}
  (θ : D ⟶ E) {A : E.Elements ⥤ Type u} {B : D.Elements ⥤ Type u}
  (α : B ⟶ RestrictedEvidence.reindex θ A)

theorem elementsLift_factorization :
    elementsLift (CategoryOfElements.map θ) α =
      flattenElements B ⋙ CategoryOfElements.map (totalNatTrans α ≫ extensionMap θ A) ⋙
        unflattenElements A := rfl

noncomputable def liftedContextIso (X : A.Elements ⥤ Type u) :
    elementsLift (CategoryOfElements.map θ) α ⋙ diagram X ≅
      diagram (elementsLift (CategoryOfElements.map θ) α ⋙ X) :=
  Functor.isoWhiskerLeft
      (flattenElements B ⋙ CategoryOfElements.map (totalNatTrans α ≫ extensionMap θ A))
      (unflattenContextIso A X) ≪≫
    Functor.isoWhiskerLeft (flattenElements B)
      (contextIso (totalNatTrans α ≫ extensionMap θ A) (unflattenElements A ⋙ X)) ≪≫
    flattenContextIso B
      (CategoryOfElements.map (totalNatTrans α ≫ extensionMap θ A) ⋙ unflattenElements A ⋙ X)

theorem liftedContextIso_hom (X : A.Elements ⥤ Type u) :
    (liftedContextIso θ α X).hom = comparison (elementsLift (CategoryOfElements.map θ) α) X := rfl

theorem liftedContextIso_identityBase {X : D.Elements ⥤ Type u}
    (β : B ⟶ X) (Y : X.Elements ⥤ Type u) :
    liftedContextIso (𝟙 D) β Y = contextIso β Y := by
  apply Iso.ext
  rfl

namespace Algebra

noncomputable def liftReindex : Algebra A.Elements ⥤ Algebra B.Elements :=
  flatten A ⋙ reindex (totalNatTrans α ≫ extensionMap θ A) ⋙ unflatten B

theorem liftReindex_carrier (P : Algebra A.Elements) :
    ((liftReindex θ α).obj P).A = elementsLift (CategoryOfElements.map θ) α ⋙ P.A := rfl

theorem liftReindex_action (P : Algebra A.Elements) (c : B.Elements)
    (R : Behavior (elementsLift (CategoryOfElements.map θ) α ⋙ P.A) c) :
    ((liftReindex θ α).obj P).a.app c R =
      P.a.app ((elementsLift (CategoryOfElements.map θ) α).obj c)
        ((liftedContextIso θ α P.A).inv.app c R) := rfl

theorem liftReindex_map {P Q : Algebra A.Elements} (h : P ⟶ Q) :
    ((liftReindex θ α).map h).f =
      Functor.whiskerLeft (elementsLift (CategoryOfElements.map θ) α) h.f := rfl

noncomputable def liftReindexIdentity (X : D.Elements ⥤ Type u) :
    liftReindex (𝟙 D) (𝟙 X) ≅ 𝟭 (Algebra X.Elements) :=
  Functor.isoWhiskerLeft (flatten X)
    (Functor.isoWhiskerRight (reindexIdentity (D := totalFunctor X)) (unflatten X))

noncomputable def liftReindexComposition {G : C ⥤ Type u} (ρ : E ⟶ G)
    {X : G.Elements ⥤ Type u} (β : A ⟶ RestrictedEvidence.reindex ρ X) :
    liftReindex (θ ≫ ρ) (α ≫ Functor.whiskerLeft (CategoryOfElements.map θ) β) ≅
      liftReindex ρ β ⋙ liftReindex θ α :=
  Functor.isoWhiskerLeft (flatten X)
    (Functor.isoWhiskerRight
      (reindexComposition (totalNatTrans α ≫ extensionMap θ A)
        (totalNatTrans β ≫ extensionMap ρ X)) (unflatten B))

theorem liftReindexIdentity_hom (X : D.Elements ⥤ Type u) (P : Algebra X.Elements) :
    ((liftReindexIdentity X).hom.app P).f = 𝟙 P.A := rfl

theorem liftReindexComposition_hom {G : C ⥤ Type u} (ρ : E ⟶ G)
    {X : G.Elements ⥤ Type u} (β : A ⟶ RestrictedEvidence.reindex ρ X)
    (P : Algebra X.Elements) :
    ((liftReindexComposition θ α ρ β).hom.app P).f =
      𝟙 (((liftReindex ρ β ⋙ liftReindex θ α).obj P).A) := rfl

theorem liftReindex_identity_left (P : Algebra A.Elements) :
    (liftReindexComposition (𝟙 D) (𝟙 B) θ α).hom.app P ≫
        (liftReindexIdentity B).hom.app ((liftReindex θ α).obj P) =
      𝟙 ((liftReindex θ α).obj P) := by
  apply Monad.Algebra.Hom.ext
  ext c v
  rfl

theorem liftReindex_identity_right (P : Algebra A.Elements) :
    (liftReindexComposition θ α (𝟙 E) (𝟙 A)).hom.app P ≫
        (liftReindex θ α).map ((liftReindexIdentity A).hom.app P) =
      𝟙 ((liftReindex θ α).obj P) := by
  apply Monad.Algebra.Hom.ext
  ext c v
  rfl

theorem liftReindex_associativity {G H : C ⥤ Type u} (ρ : E ⟶ G) (σ : G ⟶ H)
    {X : G.Elements ⥤ Type u} {Y : H.Elements ⥤ Type u}
    (β : A ⟶ RestrictedEvidence.reindex ρ X) (γ : X ⟶ RestrictedEvidence.reindex σ Y)
    (P : Algebra Y.Elements) :
    (liftReindexComposition θ α (ρ ≫ σ)
        (β ≫ Functor.whiskerLeft (CategoryOfElements.map ρ) γ)).hom.app P ≫
        (liftReindex θ α).map ((liftReindexComposition ρ β σ γ).hom.app P) =
      (liftReindexComposition (θ ≫ ρ)
        (α ≫ Functor.whiskerLeft (CategoryOfElements.map θ) β) σ γ).hom.app P ≫
        (liftReindexComposition θ α ρ β).hom.app ((liftReindex σ γ).obj P) := by
  apply Monad.Algebra.Hom.ext
  ext c v
  rfl

noncomputable def liftReindexIdentityBase {X : D.Elements ⥤ Type u} (β : B ⟶ X) :
    liftReindex (𝟙 D) β ≅ reindex β :=
  NatIso.ofComponents (fun P => Monad.Algebra.isoMk (Iso.refl _) (by
    change monad.map (𝟙 _) ≫ ((reindex β).obj P).a =
      ((liftReindex (𝟙 D) β).obj P).a ≫ 𝟙 _
    rw [monad.toFunctor.map_id, Category.id_comp, Category.comp_id]
    ext c R
    change Behavior (CategoryOfElements.map β ⋙ P.A) c at R
    change P.a.app ((CategoryOfElements.map β).obj c) (R.extendContext β) =
      P.a.app ((CategoryOfElements.map β).obj c)
        ((liftedContextIso (𝟙 D) β P.A).inv.app c R)
    rw [liftedContextIso_identityBase]
    rfl)) (by
      intro P Q h
      apply Monad.Algebra.Hom.ext
      ext c v
      rfl)

noncomputable def liftReindexPrecomposition {B' : D.Elements ⥤ Type u} (p : B' ⟶ B) :
    liftReindex θ (p ≫ α) ≅ liftReindex θ α ⋙ reindex p :=
  liftReindexComposition (𝟙 D) p θ α ≪≫
    Functor.isoWhiskerLeft (liftReindex θ α) (liftReindexIdentityBase p)

theorem liftReindexPrecomposition_hom {B' : D.Elements ⥤ Type u} (p : B' ⟶ B)
    (P : Algebra A.Elements) :
    ((liftReindexPrecomposition θ α p).hom.app P).f =
      𝟙 (((liftReindex θ α ⋙ reindex p).obj P).A) := rfl

noncomputable def liftReindexFactorization {G : C ⥤ Type u} (ρ : E ⟶ G)
    {X : G.Elements ⥤ Type u} (β : A ⟶ RestrictedEvidence.reindex ρ X)
    {B' : D.Elements ⥤ Type u} (p : B' ⟶ B)
    (γ : B' ⟶ RestrictedEvidence.reindex (θ ≫ ρ) X)
    (square : γ = p ≫ α ≫ Functor.whiskerLeft (CategoryOfElements.map θ) β) :
    liftReindex (θ ≫ ρ) γ ≅ liftReindex ρ β ⋙ liftReindex θ α ⋙ reindex p :=
  eqToIso (congrArg (fun f => liftReindex (θ ≫ ρ) f) square) ≪≫
    liftReindexComposition θ (p ≫ α) ρ β ≪≫
    Functor.isoWhiskerLeft (liftReindex ρ β) (liftReindexPrecomposition θ α p)

theorem liftReindexFactorization_hom {G : C ⥤ Type u} (ρ : E ⟶ G)
    {X : G.Elements ⥤ Type u} (β : A ⟶ RestrictedEvidence.reindex ρ X)
    {B' : D.Elements ⥤ Type u} (p : B' ⟶ B)
    (γ : B' ⟶ RestrictedEvidence.reindex (θ ≫ ρ) X)
    (square : γ = p ≫ α ≫ Functor.whiskerLeft (CategoryOfElements.map θ) β)
    (P : Algebra X.Elements) :
    ((liftReindexFactorization θ α ρ β p γ square).hom.app P).f =
      eqToHom (congrArg (fun f => elementsLift (CategoryOfElements.map (θ ≫ ρ)) f ⋙ P.A)
        square) := by
  subst γ
  rfl

noncomputable def liftReindexSquare {A' : E.Elements ⥤ Type u} {B' : D.Elements ⥤ Type u}
    (β : B' ⟶ RestrictedEvidence.reindex θ A') (p : B' ⟶ B) (q : A' ⟶ A)
    (square : p ≫ α = β ≫ Functor.whiskerLeft (CategoryOfElements.map θ) q) :
    liftReindex θ α ⋙ reindex p ≅ reindex q ⋙ liftReindex θ β :=
  (liftReindexPrecomposition θ α p).symm ≪≫
    eqToIso (congrArg (fun f => liftReindex θ f) square) ≪≫
    liftReindexComposition θ β (𝟙 E) q ≪≫
    Functor.isoWhiskerRight (liftReindexIdentityBase q) (liftReindex θ β)

private theorem functor_eqToHom_app_f {K L : Type u} [Category.{u} K] [Category.{u} L]
    {F G : Algebra K ⥤ Algebra L} (h : F = G) (P : Algebra K) :
    ((eqToHom h).app P).f = eqToHom (congrArg (fun H => (H.obj P).A) h) := by
  subst h
  rfl

theorem liftReindexSquare_hom {A' : E.Elements ⥤ Type u} {B' : D.Elements ⥤ Type u}
    (β : B' ⟶ RestrictedEvidence.reindex θ A') (p : B' ⟶ B) (q : A' ⟶ A)
    (square : p ≫ α = β ≫ Functor.whiskerLeft (CategoryOfElements.map θ) q)
    (P : Algebra A.Elements) :
    ((liftReindexSquare θ α β p q square).hom.app P).f =
      eqToHom (congrArg (fun f => elementsLift (CategoryOfElements.map θ) f ⋙ P.A) square) := by
  change ((eqToHom (congrArg (fun f => liftReindex θ f) square)).app P).f = _
  rw [functor_eqToHom_app_f]
  rfl

theorem liftReindexSquare_inv {A' : E.Elements ⥤ Type u} {B' : D.Elements ⥤ Type u}
    (β : B' ⟶ RestrictedEvidence.reindex θ A') (p : B' ⟶ B) (q : A' ⟶ A)
    (square : p ≫ α = β ≫ Functor.whiskerLeft (CategoryOfElements.map θ) q)
    (P : Algebra A.Elements) :
    ((liftReindexSquare θ α β p q square).inv.app P).f =
      eqToHom (congrArg (fun f => elementsLift (CategoryOfElements.map θ) f ⋙ P.A)
        square.symm) := by
  change ((eqToHom (congrArg (fun f => liftReindex θ f) square.symm)).app P).f = _
  rw [functor_eqToHom_app_f]
  rfl

noncomputable def liftReindexInterchange
    {A' : E.Elements ⥤ Type u} {B' B'' : D.Elements ⥤ Type u}
    (β : B' ⟶ RestrictedEvidence.reindex θ A') (p : B' ⟶ B'') (r : B'' ⟶ B) (q : A' ⟶ A)
    (square : β ≫ Functor.whiskerLeft (CategoryOfElements.map θ) q = p ≫ r ≫ α) :
    reindex q ⋙ liftReindex θ β ≅ liftReindex θ α ⋙ reindex r ⋙ reindex p :=
  (liftReindexSquare θ α β (p ≫ r) q square.symm).symm ≪≫
    Functor.isoWhiskerLeft (liftReindex θ α) (reindexComposition p r)

theorem liftReindexInterchange_hom
    {A' : E.Elements ⥤ Type u} {B' B'' : D.Elements ⥤ Type u}
    (β : B' ⟶ RestrictedEvidence.reindex θ A') (p : B' ⟶ B'') (r : B'' ⟶ B) (q : A' ⟶ A)
    (square : β ≫ Functor.whiskerLeft (CategoryOfElements.map θ) q = p ≫ r ≫ α)
    (P : Algebra A.Elements) :
    ((liftReindexInterchange θ α β p r q square).hom.app P).f =
      eqToHom (congrArg (fun f => elementsLift (CategoryOfElements.map θ) f ⋙ P.A) square) := by
  unfold liftReindexInterchange
  erw [Iso.trans_hom, NatTrans.comp_app, Monad.Algebra.comp_f]
  change _ ≫ 𝟙 _ = _
  rw [Category.comp_id]
  exact liftReindexSquare_inv θ α β (p ≫ r) q square.symm P

end Algebra

end MinervaOrder.FutureEvidence

/-- info: 'MinervaOrder.FutureEvidence.Algebra.liftReindexSquare_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.liftReindexSquare_inv

/-- info: 'MinervaOrder.FutureEvidence.Algebra.liftReindexInterchange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.liftReindexInterchange

/-- info: 'MinervaOrder.FutureEvidence.Algebra.liftReindexInterchange_hom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.liftReindexInterchange_hom

/-- info: 'MinervaOrder.FutureEvidence.elementsLift_factorization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.elementsLift_factorization

/-- info: 'MinervaOrder.FutureEvidence.liftedContextIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.liftedContextIso

/-- info: 'MinervaOrder.FutureEvidence.liftedContextIso_hom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.liftedContextIso_hom

/-- info: 'MinervaOrder.FutureEvidence.liftedContextIso_identityBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.liftedContextIso_identityBase

/-- info: 'MinervaOrder.FutureEvidence.Algebra.liftReindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.liftReindex

/-- info: 'MinervaOrder.FutureEvidence.Algebra.liftReindex_carrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.liftReindex_carrier

/-- info: 'MinervaOrder.FutureEvidence.Algebra.liftReindex_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.liftReindex_action

/-- info: 'MinervaOrder.FutureEvidence.Algebra.liftReindex_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.liftReindex_map

/-- info: 'MinervaOrder.FutureEvidence.Algebra.liftReindexIdentity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.liftReindexIdentity

/-- info: 'MinervaOrder.FutureEvidence.Algebra.liftReindexComposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.liftReindexComposition

/-- info: 'MinervaOrder.FutureEvidence.Algebra.liftReindexIdentity_hom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.liftReindexIdentity_hom

/-- info: 'MinervaOrder.FutureEvidence.Algebra.liftReindexComposition_hom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.liftReindexComposition_hom

/-- info: 'MinervaOrder.FutureEvidence.Algebra.liftReindex_identity_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.liftReindex_identity_left

/-- info: 'MinervaOrder.FutureEvidence.Algebra.liftReindex_identity_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.liftReindex_identity_right

/-- info: 'MinervaOrder.FutureEvidence.Algebra.liftReindex_associativity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.liftReindex_associativity

/-- info: 'MinervaOrder.FutureEvidence.Algebra.liftReindexIdentityBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.liftReindexIdentityBase

/-- info: 'MinervaOrder.FutureEvidence.Algebra.liftReindexSquare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.liftReindexSquare

/-- info: 'MinervaOrder.FutureEvidence.Algebra.liftReindexSquare_hom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.liftReindexSquare_hom

/-- info: 'MinervaOrder.FutureEvidence.Algebra.liftReindexPrecomposition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.liftReindexPrecomposition

/-- info: 'MinervaOrder.FutureEvidence.Algebra.liftReindexPrecomposition_hom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.liftReindexPrecomposition_hom

/-- info: 'MinervaOrder.FutureEvidence.Algebra.liftReindexFactorization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.liftReindexFactorization

/-- info: 'MinervaOrder.FutureEvidence.Algebra.liftReindexFactorization_hom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.liftReindexFactorization_hom
