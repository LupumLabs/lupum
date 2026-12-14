import Minerva.Experiments.FutureEvidence.ProfileBirthSections
import MinervaOrder.FutureEvidenceDelayedBirth

/-!
# Birth admission at a merge by an overlap basis

An overlap of two births `f₁ : c ⟶ d₁` and `f₂ : c ⟶ d₂` is a pair of continuations
`k₁ : d₁ ⟶ e`, `k₂ : d₂ ⟶ e` with `f₁ ≫ k₁ = f₂ ≫ k₂`. A family of overlaps is a basis when
every overlap factors through one member (`covers`). It is weakly initial: the overlap category
need not have an initial object, and the factorization need not be unique.

G2 (`R:402-417`): two values agree on every common future (`BirthsAgree`) exactly when
their transports agree at every basis overlap (`birthsAgree_iff_of_overlapBasis`). The family
form (`birthsCompatible_iff_of_overlapBasis`) asks for a basis for every pair, self-pairs
included, and reduces `BirthsCompatible` to the basis equations. A finite basis thus gives a
finite admission check. In a join semilattice the join of the two targets is a basis with one
member (`OverlapBasis.ofSup`).

The world-level law is an admission invariant: an adapter admits a seed tuple only when the
tuple is `BirthsCompatible`. This module reduces that invariant to finite checks. It is not a
new gluing theorem: gluing is `birthEquiv` of `ProfileBirthSections`, and the thin union is
`unionDelayed_sub_iff`.

Boundary: no kernel descent. K1 (edge kernels form a functor iff every defining
relation holds as full products, `R:469-485`) is independent of G2 (`R:487-493`) and is not in
this module. No construction of a basis from a category presentation is stated (Q59).
-/

namespace Minerva.Experiments.FutureEvidence.ProfileMergeSections

open CategoryTheory
open MinervaOrder.FutureEvidence
open ProfileBirthSections

universe u w t

variable {C : Type u} [Category.{u} C] {B : C ⥤ Type u} {c : C}

/-- G2 for one pair: on a basis of overlaps, agreement at the basis members is agreement on every
common future. -/
theorem birthsAgree_iff_of_overlapBasis {d₁ d₂ : C} (f₁ : c ⟶ d₁) (f₂ : c ⟶ d₂)
    {O : Type t} (e : O → C) (k₁ : ∀ o, d₁ ⟶ e o) (k₂ : ∀ o, d₂ ⟶ e o)
    (comm : ∀ o, f₁ ≫ k₁ o = f₂ ≫ k₂ o)
    (covers : ∀ (z : C) (l₁ : d₁ ⟶ z) (l₂ : d₂ ⟶ z), f₁ ≫ l₁ = f₂ ≫ l₂ →
      ∃ o, ∃ h : e o ⟶ z, k₁ o ≫ h = l₁ ∧ k₂ o ≫ h = l₂)
    (v₁ : B.obj d₁) (v₂ : B.obj d₂) :
    BirthsAgree f₁ f₂ v₁ v₂ ↔ ∀ o, B.map (k₁ o) v₁ = B.map (k₂ o) v₂ := by
  constructor
  · intro agree o
    exact agree _ _ _ (comm o)
  · intro basis z l₁ l₂ same
    obtain ⟨o, h, rfl, rfl⟩ := covers z l₁ l₂ same
    rw [B.map_comp_apply, B.map_comp_apply, basis o]

/-- A weakly initial family of overlaps of two births. -/
structure OverlapBasis {d₁ d₂ : C} (f₁ : c ⟶ d₁) (f₂ : c ⟶ d₂) where
  /-- The index of the basis members. -/
  index : Type t
  /-- The common future of each member. -/
  obj : index → C
  /-- The continuation of the first birth. -/
  left : ∀ o, d₁ ⟶ obj o
  /-- The continuation of the second birth. -/
  right : ∀ o, d₂ ⟶ obj o
  /-- Each member is an overlap. -/
  comm : ∀ o, f₁ ≫ left o = f₂ ≫ right o
  /-- Every overlap factors through some member. -/
  covers : ∀ (z : C) (l₁ : d₁ ⟶ z) (l₂ : d₂ ⟶ z), f₁ ≫ l₁ = f₂ ≫ l₂ →
    ∃ o, ∃ h : obj o ⟶ z, left o ≫ h = l₁ ∧ right o ≫ h = l₂

/-- G2 for one pair, stated on a packaged basis. -/
theorem OverlapBasis.birthsAgree_iff {d₁ d₂ : C} {f₁ : c ⟶ d₁} {f₂ : c ⟶ d₂}
    (basis : OverlapBasis.{u, t} f₁ f₂) (v₁ : B.obj d₁) (v₂ : B.obj d₂) :
    BirthsAgree f₁ f₂ v₁ v₂ ↔ ∀ o, B.map (basis.left o) v₁ = B.map (basis.right o) v₂ :=
  birthsAgree_iff_of_overlapBasis f₁ f₂ basis.obj basis.left basis.right basis.comm
    basis.covers v₁ v₂

/-- G2, family form: with a basis for every pair, self-pairs included, a tuple is compatible
exactly when its transports agree at every basis member. -/
theorem birthsCompatible_iff_of_overlapBasis {I : Type w} {d : I → C} (f : ∀ i, c ⟶ d i)
    (basis : ∀ i j, OverlapBasis.{u, t} (f i) (f j)) (v : ∀ i, B.obj (d i)) :
    BirthsCompatible f v ↔ ∀ i j (o : (basis i j).index),
      B.map ((basis i j).left o) (v i) = B.map ((basis i j).right o) (v j) :=
  forall_congr' fun i => forall_congr' fun j => (basis i j).birthsAgree_iff (v i) (v j)

/-- In a join semilattice, the join of the two targets is a basis with one member. -/
def OverlapBasis.ofSup {α : Type u} [SemilatticeSup α] {c d₁ d₂ : α} (f₁ : c ⟶ d₁)
    (f₂ : c ⟶ d₂) : OverlapBasis.{u, 0} f₁ f₂ where
  index := PUnit
  obj _ := d₁ ⊔ d₂
  left _ := homOfLE le_sup_left
  right _ := homOfLE le_sup_right
  comm _ := Subsingleton.elim _ _
  covers _ l₁ l₂ _ := ⟨PUnit.unit, homOfLE (sup_le (leOfHom l₁) (leOfHom l₂)),
    Subsingleton.elim _ _, Subsingleton.elim _ _⟩

end Minerva.Experiments.FutureEvidence.ProfileMergeSections

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileMergeSections.birthsAgree_iff_of_overlapBasis' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileMergeSections.birthsAgree_iff_of_overlapBasis

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileMergeSections.OverlapBasis' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileMergeSections.OverlapBasis

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileMergeSections.OverlapBasis.birthsAgree_iff' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileMergeSections.OverlapBasis.birthsAgree_iff

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileMergeSections.birthsCompatible_iff_of_overlapBasis' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileMergeSections.birthsCompatible_iff_of_overlapBasis

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileMergeSections.OverlapBasis.ofSup' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileMergeSections.OverlapBasis.ofSup
