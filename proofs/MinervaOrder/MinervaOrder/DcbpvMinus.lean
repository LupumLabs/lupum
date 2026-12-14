import MinervaOrder.CoherentIndexedIso
import MinervaOrder.CoherentFiniteProducts
import MinervaOrder.CoherentStrongUnit
import MinervaOrder.CoherentStrongSum
import MinervaOrder.CoherentExtensionalIdentity
import MinervaOrder.CoherentCoproducts

/-!
# A dCBPV-minus model contract

This records the obligations in Vákár, *An Effectful Treatment of Dependent
Types*, Definitions 1 and 2. Substitution is a pseudofunctor with named
comparison isomorphisms and their coherence laws; strong display equations
are specified isomorphisms. No strictification or source-language soundness
theorem is asserted by this record.

All computations and stacks use the computation fibre's own morphisms. The
adjunction and the terminal value comparisons identify computation terms with
sections of forgotten computations, compatibly with ordinary substitution.
The contract contains neither unrestricted dependent Kleisli extension nor
general dependent aggregates in the computation fibres.
-/

namespace MinervaOrder

open CategoryTheory

universe b v u w u' w'

structure DcbpvMinus (B : Type b) [Category.{v} B] where
  values : CoherentIndexedCategory.{b, v, u, w} B
  computations : CoherentIndexedCategory.{b, v, u', w'} B
  comprehension : CoherentComprehension values
  adjunction : CoherentIndexedAdjunction values computations
  dependentProducts : CoherentDependentProducts comprehension computations
  finiteProducts : CoherentFiniteProducts computations
  unit : CoherentStrongUnit comprehension
  sigma : CoherentStrongSum comprehension
  identity : CoherentExtensionalIdentity comprehension
  coproducts : CoherentCoproducts comprehension computations

namespace DcbpvMinus

variable {B : Type b} [Category.{v} B]
  (M : DcbpvMinus.{b, v, u, w, u', w'} B) {Γ Δ : B}

abbrev ValueTerm (A : M.values.Fiber Γ) := M.comprehension.one Γ ⟶ A

abbrev ComputationTerm (X : M.computations.Fiber Γ) :=
  (M.adjunction.left.app Γ).obj (M.comprehension.one Γ) ⟶ X

def termHomEquiv (X : M.computations.Fiber Γ) :
    M.ComputationTerm X ≃ M.ValueTerm ((M.adjunction.right.app Γ).obj X) :=
  (M.adjunction.adjunction Γ).homEquiv _ _

def reindexValueTerm (σ : Δ ⟶ Γ) {A : M.values.Fiber Γ} (t : M.ValueTerm A) :
    M.ValueTerm ((M.values.reindex σ).obj A) :=
  (M.comprehension.oneComparison σ).inv ≫ (M.values.reindex σ).map t

theorem reindexValueTerm_identity {A : M.values.Fiber Γ} (t : M.ValueTerm A) :
    M.reindexValueTerm (𝟙 Γ) t ≫ (M.values.identity Γ).hom.app A = t := by
  unfold reindexValueTerm
  erw [Category.assoc, (M.values.identity Γ).hom.naturality t,
    ← M.comprehension.one_identity, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem reindexValueTerm_composition {Ξ : B} (σ : Δ ⟶ Γ) (τ : Γ ⟶ Ξ)
    {A : M.values.Fiber Ξ} (t : M.ValueTerm A) :
    M.reindexValueTerm (σ ≫ τ) t ≫ (M.values.composition σ τ).hom.app A =
      M.reindexValueTerm σ (M.reindexValueTerm τ t) := by
  have hi : M.comprehension.oneComparison (σ ≫ τ) =
      (M.values.composition σ τ).app (M.comprehension.one Ξ) ≪≫
        (M.values.reindex σ).mapIso (M.comprehension.oneComparison τ) ≪≫
        M.comprehension.oneComparison σ :=
    Iso.ext (M.comprehension.one_composition σ τ).symm
  unfold reindexValueTerm
  rw [Category.assoc, (M.values.composition σ τ).hom.naturality t, hi]
  simp only [Iso.trans_inv, Functor.mapIso_inv, Functor.comp_map,
    Functor.map_comp, Category.assoc]
  change _ ≫ _ ≫ (M.values.composition σ τ).inv.app _ ≫
    (M.values.composition σ τ).hom.app _ ≫ _ = _
  erw [← Category.assoc ((M.values.composition σ τ).inv.app _),
    Iso.inv_hom_id_app, Category.id_comp]

def reindexComputationTerm (σ : Δ ⟶ Γ) {X : M.computations.Fiber Γ}
    (t : M.ComputationTerm X) : M.ComputationTerm ((M.computations.reindex σ).obj X) :=
  (M.adjunction.left.app Δ).map (M.comprehension.oneComparison σ).inv ≫
    (M.adjunction.left.comparison σ).inv.app (M.comprehension.one Γ) ≫
    (M.computations.reindex σ).map t

set_option backward.isDefEq.respectTransparency false in
theorem termHomEquiv_reindex (σ : Δ ⟶ Γ) {X : M.computations.Fiber Γ}
    (t : M.ComputationTerm X) :
    M.termHomEquiv _ (M.reindexComputationTerm σ t) =
      M.reindexValueTerm σ (M.termHomEquiv X t) ≫ (M.adjunction.right.comparison σ).hom.app X := by
  unfold termHomEquiv reindexComputationTerm reindexValueTerm
  rw [Adjunction.homEquiv_naturality_left, M.adjunction.transpose_reindex]
  exact (Category.assoc _ _ _).symm

/-- Free terminal values use both the indexed free and stable terminal comparisons. -/
def freeUnitComparison (σ : Δ ⟶ Γ) :
    (M.computations.reindex σ).obj ((M.adjunction.left.app Γ).obj (M.comprehension.one Γ)) ≅
      (M.adjunction.left.app Δ).obj (M.comprehension.one Δ) :=
  (M.adjunction.left.comparison σ).app (M.comprehension.one Γ) ≪≫
    (M.adjunction.left.app Δ).mapIso (M.comprehension.oneComparison σ)

/-- Strong-display elimination for computation terms, in the free-unit presentation. -/
def computationTermIso (e : Δ ≅ Γ) (X : M.computations.Fiber Γ) :
    M.ComputationTerm X ≃ M.ComputationTerm ((M.computations.reindex e.hom).obj X) :=
  (M.computations.isoHomEquiv e _ X).trans
    (Iso.homCongr (M.freeUnitComparison e.hom) (Iso.refl _))

set_option backward.isDefEq.respectTransparency false in
theorem computationTermIso_apply (e : Δ ≅ Γ) {X : M.computations.Fiber Γ}
    (t : M.ComputationTerm X) :
    M.computationTermIso e X t = M.reindexComputationTerm e.hom t := by
  simp [computationTermIso, freeUnitComparison, Iso.homCongr,
    CoherentIndexedCategory.isoHomEquiv_apply, reindexComputationTerm, Category.assoc]

theorem computationEliminate_beta (e : Δ ≅ Γ) {X : M.computations.Fiber Γ}
    (t : M.ComputationTerm ((M.computations.reindex e.hom).obj X)) :
    M.reindexComputationTerm e.hom ((M.computationTermIso e X).symm t) = t := by
  rw [← M.computationTermIso_apply, Equiv.apply_symm_apply]

theorem computationEliminate_eta (e : Δ ≅ Γ) {X : M.computations.Fiber Γ}
    (t : M.ComputationTerm X) :
    (M.computationTermIso e X).symm (M.reindexComputationTerm e.hom t) = t := by
  rw [← M.computationTermIso_apply, Equiv.symm_apply_apply]

end DcbpvMinus

end MinervaOrder

/-- info: 'MinervaOrder.DcbpvMinus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DcbpvMinus

/-- info: 'MinervaOrder.DcbpvMinus.ValueTerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DcbpvMinus.ValueTerm

/-- info: 'MinervaOrder.DcbpvMinus.ComputationTerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DcbpvMinus.ComputationTerm

/-- info: 'MinervaOrder.DcbpvMinus.termHomEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DcbpvMinus.termHomEquiv

/-- info: 'MinervaOrder.DcbpvMinus.reindexValueTerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DcbpvMinus.reindexValueTerm

/-- info: 'MinervaOrder.DcbpvMinus.reindexComputationTerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DcbpvMinus.reindexComputationTerm

/-- info: 'MinervaOrder.DcbpvMinus.termHomEquiv_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DcbpvMinus.termHomEquiv_reindex

/-- info: 'MinervaOrder.DcbpvMinus.reindexValueTerm_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DcbpvMinus.reindexValueTerm_identity

/-- info: 'MinervaOrder.DcbpvMinus.reindexValueTerm_composition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DcbpvMinus.reindexValueTerm_composition

/-- info: 'MinervaOrder.DcbpvMinus.freeUnitComparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DcbpvMinus.freeUnitComparison

/-- info: 'MinervaOrder.DcbpvMinus.computationTermIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DcbpvMinus.computationTermIso

/-- info: 'MinervaOrder.DcbpvMinus.computationTermIso_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DcbpvMinus.computationTermIso_apply

/-- info: 'MinervaOrder.DcbpvMinus.computationEliminate_beta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DcbpvMinus.computationEliminate_beta

/-- info: 'MinervaOrder.DcbpvMinus.computationEliminate_eta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DcbpvMinus.computationEliminate_eta
