import MinervaOrder.FunctorToTypesIso

namespace MinervaOrder.FunctorToTypesIdentity

open CategoryTheory FunctorToTypesSlice RestrictedEvidence

universe u

variable {C : Type u} [Category.{u} C] {Γ : C ⥤ Type u}
variable (A : Γ.Elements ⥤ Type u)

/-- Equality transports forward even when a world map identifies distinct values. -/
def identity : (totalFunctor (reindex (totalProjection A) A)).Elements ⥤ Type u where
  obj x := ULift (PLift (x.2.1.2 = x.2.2))
  map {x y} k := ↾fun p => ⟨⟨by
    rcases x with ⟨c, ⟨γ, a⟩, b⟩
    rcases y with ⟨d, ⟨δ, a'⟩, b'⟩
    rcases k with ⟨k, h⟩
    change c ⟶ d at k
    have hγ := congrArg (fun z => z.1.1) h
    change Γ.map k γ = δ at hγ
    subst δ
    have ha := eq_of_heq (Sigma.mk.inj (congrArg Sigma.fst h)).2
    change A.map (CategoryOfElements.homMk _ _ k rfl) a = a' at ha
    subst a'
    have hb := eq_of_heq (Sigma.mk.inj h).2
    change A.map (CategoryOfElements.homMk _ _ k rfl) b = b' at hb
    subst b'
    exact congrArg (A.map (CategoryOfElements.homMk ⟨c, γ⟩ ⟨d, Γ.map k γ⟩ k rfl))
      p.down.down⟩⟩
  map_id _ := by ext; apply Subsingleton.elim
  map_comp _ _ := by ext; apply Subsingleton.elim

theorem fiber_subsingleton (x : (totalFunctor (reindex (totalProjection A) A)).Elements) :
    Subsingleton ((identity A).obj x) := inferInstanceAs (Subsingleton (ULift (PLift _)))

def diagonal : totalFunctor A ⟶ totalFunctor (reindex (totalProjection A) A) where
  app _ := ↾fun x => ⟨x, x.2⟩
  naturality _ _ _ := rfl

/-- Reflexivity identifies the whole equality display with the original value context. -/
def reflexivityIso : totalFunctor A ≅ totalFunctor (identity A) :=
  NatIso.ofComponents (fun _ => Equiv.toIso {
    toFun := fun x => ⟨⟨x, x.2⟩, ⟨⟨rfl⟩⟩⟩
    invFun := fun x => x.1.1
    left_inv := fun _ => rfl
    right_inv := by
      rintro ⟨⟨⟨γ, a⟩, b⟩, ⟨⟨h⟩⟩⟩
      cases h
      rfl }) (by intro c d f; ext x; rfl)

theorem reflexivityIso_projection :
    (reflexivityIso A).hom ≫ totalProjection (identity A) = diagonal A := rfl

theorem identity_reindex {Δ : C ⥤ Type u} (θ : Δ ⟶ Γ) :
    reindex (extensionMap (extensionMap θ A) (reindex (totalProjection A) A)) (identity A) =
      identity (reindex θ A) := rfl

theorem reflexivityIso_substitution {Δ : C ⥤ Type u} (θ : Δ ⟶ Γ) :
    extensionMap θ A ≫ (reflexivityIso A).hom =
      (reflexivityIso (reindex θ A)).hom ≫
        extensionMap (extensionMap (extensionMap θ A) (reindex (totalProjection A) A))
          (identity A) := rfl

def termPair (s t : (Functor.const Γ.Elements).obj PUnit ⟶ A) :
    Γ ⟶ totalFunctor (reindex (totalProjection A) A) where
  app c := ↾fun γ => ⟨⟨γ, s.app ⟨c, γ⟩ PUnit.unit⟩, t.app ⟨c, γ⟩ PUnit.unit⟩
  naturality c d f := by
    ext γ
    have hs := s.naturality_apply
      (CategoryOfElements.homMk ⟨c, γ⟩ ⟨d, Γ.map f γ⟩ f rfl) PUnit.unit
    have ht := t.naturality_apply
      (CategoryOfElements.homMk ⟨c, γ⟩ ⟨d, Γ.map f γ⟩ f rfl) PUnit.unit
    exact congrArg₂
      (fun a b => (⟨⟨Γ.map f γ, a⟩, b⟩ : (totalFunctor (reindex (totalProjection A) A)).obj d))
      hs ht

theorem termPair_reindex {Δ : C ⥤ Type u} (θ : Δ ⟶ Γ)
    (s t : (Functor.const Γ.Elements).obj PUnit ⟶ A) :
    θ ≫ termPair A s t =
      termPair (reindex θ A) ((elementsPrecomp θ).map s) ((elementsPrecomp θ).map t) ≫
        extensionMap (extensionMap θ A) (reindex (totalProjection A) A) := rfl

def reflexivityTerm (s : (Functor.const Γ.Elements).obj PUnit ⟶ A) :
    (Functor.const Γ.Elements).obj PUnit ⟶ reindex (termPair A s s) (identity A) where
  app _ := ↾fun _ => ⟨⟨rfl⟩⟩
  naturality _ _ _ := by ext; exact (fiber_subsingleton A _).elim _ _

/-- Only a value section supplies equality at every context element. -/
theorem equality_reflection (s t : (Functor.const Γ.Elements).obj PUnit ⟶ A)
    (p : (Functor.const Γ.Elements).obj PUnit ⟶ reindex (termPair A s t) (identity A)) : s = t := by
  ext x a
  exact (p.app x PUnit.unit).down.down

theorem proof_unique (s t : (Functor.const Γ.Elements).obj PUnit ⟶ A)
    (p q : (Functor.const Γ.Elements).obj PUnit ⟶ reindex (termPair A s t) (identity A)) :
    p = q := by
  ext
  exact (fiber_subsingleton A _).elim _ _

noncomputable def elimination (P Q : (totalFunctor (identity A)).Elements ⥤ Type u) :
    (P ⟶ Q) ≃
      (reindex (reflexivityIso A).hom P ⟶ reindex (reflexivityIso A).hom Q) :=
  FunctorToTypesIso.homEquiv (reflexivityIso A) P Q

theorem elimination_beta {P Q : (totalFunctor (identity A)).Elements ⥤ Type u}
    (f : reindex (reflexivityIso A).hom P ⟶ reindex (reflexivityIso A).hom Q) :
    elimination A P Q ((elimination A P Q).symm f) = f :=
  (elimination A P Q).apply_symm_apply f

theorem elimination_eta {P Q : (totalFunctor (identity A)).Elements ⥤ Type u}
    (f : P ⟶ Q) : (elimination A P Q).symm (elimination A P Q f) = f :=
  (elimination A P Q).symm_apply_apply f

theorem eliminate_substitution {Δ : C ⥤ Type u} (θ : Δ ⟶ Γ)
    {P Q : (totalFunctor (identity A)).Elements ⥤ Type u}
    (f : reindex (reflexivityIso A).hom P ⟶ reindex (reflexivityIso A).hom Q) :
    let e := reflexivityIso (reindex θ A)
    let τ := extensionMap
      (extensionMap (extensionMap θ A) (reindex (totalProjection A) A)) (identity A)
    let σ := extensionMap θ A
    let comparison := FunctorToTypesIso.reindexSquareIso
      (reflexivityIso A) e τ σ (reflexivityIso_substitution A θ)
    (elementsPrecomp τ).map ((elimination A P Q).symm f) =
      (FunctorToTypesIso.homEquiv e (reindex τ P) (reindex τ Q)).symm
        (comparison.hom.app P ≫ (elementsPrecomp σ).map f ≫ comparison.inv.app Q) :=
  FunctorToTypesIso.eliminate_reindex (reflexivityIso A) (reflexivityIso (reindex θ A))
    (extensionMap (extensionMap (extensionMap θ A) (reindex (totalProjection A) A)) (identity A))
    (extensionMap θ A) (reflexivityIso_substitution A θ) f

end MinervaOrder.FunctorToTypesIdentity

/-- info: 'MinervaOrder.FunctorToTypesIdentity.identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesIdentity.identity

/-- info: 'MinervaOrder.FunctorToTypesIdentity.fiber_subsingleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesIdentity.fiber_subsingleton

/-- info: 'MinervaOrder.FunctorToTypesIdentity.diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesIdentity.diagonal

/-- info: 'MinervaOrder.FunctorToTypesIdentity.reflexivityIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesIdentity.reflexivityIso

/-- info: 'MinervaOrder.FunctorToTypesIdentity.reflexivityIso_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesIdentity.reflexivityIso_projection

/-- info: 'MinervaOrder.FunctorToTypesIdentity.identity_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesIdentity.identity_reindex

/-- info: 'MinervaOrder.FunctorToTypesIdentity.reflexivityIso_substitution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesIdentity.reflexivityIso_substitution

/-- info: 'MinervaOrder.FunctorToTypesIdentity.termPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesIdentity.termPair

/-- info: 'MinervaOrder.FunctorToTypesIdentity.termPair_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesIdentity.termPair_reindex

/-- info: 'MinervaOrder.FunctorToTypesIdentity.reflexivityTerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesIdentity.reflexivityTerm

/-- info: 'MinervaOrder.FunctorToTypesIdentity.equality_reflection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesIdentity.equality_reflection

/-- info: 'MinervaOrder.FunctorToTypesIdentity.proof_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesIdentity.proof_unique

/-- info: 'MinervaOrder.FunctorToTypesIdentity.elimination' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesIdentity.elimination

/-- info: 'MinervaOrder.FunctorToTypesIdentity.elimination_beta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesIdentity.elimination_beta

/-- info: 'MinervaOrder.FunctorToTypesIdentity.elimination_eta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesIdentity.elimination_eta

/-- info: 'MinervaOrder.FunctorToTypesIdentity.eliminate_substitution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesIdentity.eliminate_substitution
