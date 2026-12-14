import MinervaOrder.FunctorToTypesFuturePullback
import MinervaOrder.RestrictedEvidence

namespace MinervaOrder.FunctorToTypesComprehension

open CategoryTheory CategoryTheory.Limits FunctorToTypesSlice RestrictedEvidence

universe u

variable {C : Type u} [Category.{u} C] {Γ Δ : C ⥤ Type u}
variable (A : Γ.Elements ⥤ Type u)

def generic : (Functor.const (totalFunctor A).Elements).obj PUnit ⟶
    reindex (totalProjection A) A where
  app x := ↾fun _ => x.2.2
  naturality x y k := by
    rcases x with ⟨c, γ, a⟩
    rcases y with ⟨d, δ, b⟩
    rcases k with ⟨k, h⟩
    change c ⟶ d at k
    have hγ := congrArg Sigma.fst h
    change Γ.map k γ = δ at hγ
    subst δ
    have ha := eq_of_heq (Sigma.mk.inj h).2
    ext
    exact ha.symm

/-- The base map is ordinary; a readable term needs no predecessor-lifting certificate. -/
def pair (θ : Δ ⟶ Γ) (s : (Functor.const Δ.Elements).obj PUnit ⟶ reindex θ A) :
    Δ ⟶ totalFunctor A :=
  (ReadOnlyValue.graph (B := reindex θ A) {
    app x := s.app x PUnit.unit
    natural f := (s.naturality_apply f PUnit.unit).symm }) ≫ extensionMap θ A

theorem pair_projection (θ : Δ ⟶ Γ)
    (s : (Functor.const Δ.Elements).obj PUnit ⟶ reindex θ A) :
    pair A θ s ≫ totalProjection A = θ := rfl

def termOfMap (θ : Δ ⟶ Γ) (h : Δ ⟶ totalFunctor A) (comm : h ≫ totalProjection A = θ) :
    (Functor.const Δ.Elements).obj PUnit ⟶ reindex θ A :=
  Functor.whiskerLeft (CategoryOfElements.map h) (generic A) ≫
    eqToHom (congrArg (fun f => reindex f A) comm)

theorem termOfMap_pair (θ : Δ ⟶ Γ)
    (s : (Functor.const Δ.Elements).obj PUnit ⟶ reindex θ A) :
    termOfMap A θ (pair A θ s) (pair_projection A θ s) = s := rfl

theorem pair_termOfMap (θ : Δ ⟶ Γ) (h : Δ ⟶ totalFunctor A)
    (comm : h ≫ totalProjection A = θ) : pair A θ (termOfMap A θ h comm) = h := by
  subst θ
  rfl

/-- Terms represent maps over the specified substitution, including empty and merging fibers. -/
def representation (θ : Δ ⟶ Γ) :
    ((Functor.const Δ.Elements).obj PUnit ⟶ reindex θ A) ≃
      { h : Δ ⟶ totalFunctor A // h ≫ totalProjection A = θ } where
  toFun s := ⟨pair A θ s, pair_projection A θ s⟩
  invFun h := termOfMap A θ h.1 h.2
  left_inv := termOfMap_pair A θ
  right_inv h := Subtype.ext (pair_termOfMap A θ h.1 h.2)

theorem pair_generic : pair A (totalProjection A) (generic A) = 𝟙 (totalFunctor A) := rfl

theorem pair_substitution {Ξ : C ⥤ Type u} (θ : Δ ⟶ Γ) (ρ : Ξ ⟶ Δ)
    (s : (Functor.const Δ.Elements).obj PUnit ⟶ reindex θ A) :
    pair A (ρ ≫ θ) ((elementsPrecomp ρ).map s) = ρ ≫ pair A θ s := rfl

theorem termOfMap_substitution {Ξ : C ⥤ Type u} (θ : Δ ⟶ Γ) (ρ : Ξ ⟶ Δ)
    (h : Δ ⟶ totalFunctor A) (comm : h ≫ totalProjection A = θ) :
    termOfMap A (ρ ≫ θ) (ρ ≫ h) (by rw [Category.assoc, comm]) =
      (elementsPrecomp ρ).map (termOfMap A θ h comm) := by
  apply (representation A (ρ ≫ θ)).injective
  apply Subtype.ext
  change pair A (ρ ≫ θ) _ = pair A (ρ ≫ θ) _
  rw [pair_termOfMap, pair_substitution, pair_termOfMap]

theorem pair_natural {B : Γ.Elements ⥤ Type u} (f : A ⟶ B) (θ : Δ ⟶ Γ)
    (s : (Functor.const Δ.Elements).obj PUnit ⟶ reindex θ A) :
    pair B θ (s ≫ (elementsPrecomp θ).map f) = pair A θ s ≫ totalNatTrans f := rfl

theorem generic_substitution (θ : Δ ⟶ Γ) :
    (elementsPrecomp (extensionMap θ A)).map (generic A) = generic (reindex θ A) := rfl

def displayFullyFaithful : (fromElements Γ).FullyFaithful :=
  (equivalence Γ).fullyFaithfulInverse

theorem comprehension_isPullback (θ : Δ ⟶ Γ) :
    IsPullback (totalProjection (reindex θ A)) (extensionMap θ A) θ (totalProjection A) := by
  apply FunctorToTypesFuturePullback.of_pointwise
    (q := totalProjection (reindex θ A)) (τ := extensionMap θ A)
    (θ := θ) (p := totalProjection A) rfl
  intro t
  apply (Types.isPullback_iff _ _ _ _).mpr
  refine ⟨rfl, ?_, ?_⟩
  · rintro ⟨d, a⟩ ⟨d', a'⟩ ⟨hd, ha⟩
    exact Sigma.ext hd (Sigma.mk.inj ha).2
  · rintro d ⟨e, a⟩ h
    change θ.app t d = e at h
    subst e
    exact ⟨⟨d, a⟩, rfl, rfl⟩

end MinervaOrder.FunctorToTypesComprehension

/-- info: 'MinervaOrder.FunctorToTypesComprehension.generic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesComprehension.generic

/-- info: 'MinervaOrder.FunctorToTypesComprehension.pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesComprehension.pair

/-- info: 'MinervaOrder.FunctorToTypesComprehension.pair_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesComprehension.pair_projection

/-- info: 'MinervaOrder.FunctorToTypesComprehension.termOfMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesComprehension.termOfMap

/-- info: 'MinervaOrder.FunctorToTypesComprehension.termOfMap_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesComprehension.termOfMap_pair

/-- info: 'MinervaOrder.FunctorToTypesComprehension.pair_termOfMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesComprehension.pair_termOfMap

/-- info: 'MinervaOrder.FunctorToTypesComprehension.representation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesComprehension.representation

/-- info: 'MinervaOrder.FunctorToTypesComprehension.pair_generic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesComprehension.pair_generic

/-- info: 'MinervaOrder.FunctorToTypesComprehension.pair_substitution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesComprehension.pair_substitution

/-- info: 'MinervaOrder.FunctorToTypesComprehension.termOfMap_substitution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesComprehension.termOfMap_substitution

/-- info: 'MinervaOrder.FunctorToTypesComprehension.pair_natural' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesComprehension.pair_natural

/-- info: 'MinervaOrder.FunctorToTypesComprehension.generic_substitution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesComprehension.generic_substitution

/-- info: 'MinervaOrder.FunctorToTypesComprehension.displayFullyFaithful' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesComprehension.displayFullyFaithful

/-- info: 'MinervaOrder.FunctorToTypesComprehension.comprehension_isPullback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesComprehension.comprehension_isPullback
