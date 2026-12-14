import MinervaOrder.FutureEvidenceWorldRestriction
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Prod

/-!
# Finite factorization and interpolation certificates

A finite family of dominating factorizations bounds each hull fibre.
Interpolation proves transport stability independently of that finite family.
The witnesses need not be unique or chosen coherently: the hull itself is
canonical. Neither condition is presented as a necessary certificate.
-/

namespace MinervaOrder.FutureEvidence.WorldLift

open CategoryTheory

universe u

variable {C D : Type u} [Category.{u} C] [Category.{u} D] (J : D ⥤ C)

structure Factorization {d : D} {c : C} (f : J.obj d ⟶ c) where
  obj : D
  left : d ⟶ obj
  right : J.obj obj ⟶ c
  fac : J.map left ≫ right = f

namespace Factorization

variable {J} {d e : D} {c : C} {f : J.obj d ⟶ c}

/-- Persistence moves every contribution of the first factorization into the second. -/
def DominatedBy (p q : Factorization J f) : Prop :=
  ∃ t : p.obj ⟶ q.obj, p.left ≫ t = q.left ∧ J.map t ≫ q.right = p.right

def precompose {f : J.obj e ⟶ c} (p : Factorization J f) (a : d ⟶ e) :
    Factorization J (J.map a ≫ f) where
  obj := p.obj
  left := a ≫ p.left
  right := p.right
  fac := by rw [J.map_comp, Category.assoc, p.fac]

theorem contribution_mono {B : C ⥤ Type u} (R : Behavior (J ⋙ B) d)
    {p q : Factorization J f} (dom : p.DominatedBy q)
    {x : B.obj (J.obj p.obj)} (member : x ∈ R.app p.left) :
    ∃ y ∈ R.app q.left, B.map q.right y = B.map p.right x := by
  obtain ⟨t, left, right⟩ := dom
  refine ⟨B.map (J.map t) x, ?_, ?_⟩
  · have moved := R.transport p.left t member
    rwa [left] at moved
  · rw [← B.map_comp_apply, right]

end Factorization

def FiniteCover : Prop :=
  ∀ (d : D) (c : C) (f : J.obj d ⟶ c),
    ∃ s : Finset (Factorization J f), ∀ p : Factorization J f,
      ∃ q ∈ s, p.DominatedBy q

instance factorization_finite [Finite D] [∀ d e : D, Finite (d ⟶ e)]
    [∀ c e : C, Finite (c ⟶ e)] {d : D} {c : C} (f : J.obj d ⟶ c) :
    Finite (Factorization J f) :=
  Finite.of_injective (fun p => (⟨p.obj, p.left, p.right⟩ : Σ e : D, (d ⟶ e) × (J.obj e ⟶ c))) (by
    rintro ⟨e, h, g, fac⟩ ⟨e', h', g', fac'⟩ same
    cases same
    rfl)

theorem finiteCover_of_finite [Finite D] [∀ d e : D, Finite (d ⟶ e)]
    [∀ c e : C, Finite (c ⟶ e)] : FiniteCover J := by
  classical
  intro d c f
  letI := Fintype.ofFinite (Factorization J f)
  refine ⟨Finset.univ, fun p => ⟨p, Finset.mem_univ _, 𝟙 p.obj, Category.comp_id _, ?_⟩⟩
  rw [J.map_id, Category.id_comp]

def Interpolation : Prop :=
  ∀ (d e : D) (a : d ⟶ e) (c : C) (f : J.obj e ⟶ c)
    (p : Factorization J (J.map a ≫ f)),
    ∃ q : Factorization J f, p.DominatedBy (q.precompose a)

theorem hullFinite_of_finiteCover (cover : FiniteCover J) : HullFinite J := by
  classical
  intro B d R c f
  obtain ⟨s, dominates⟩ := cover d c f
  let bound := s.biUnion fun q => (R.app q.left).image (B.map q.right)
  apply bound.finite_toSet.subset
  rintro y ⟨e, h, g, fac, x, member, rfl⟩
  let p : Factorization J f := ⟨e, h, g, fac⟩
  obtain ⟨q, hq, dom⟩ := dominates p
  have contribution := Factorization.contribution_mono R dom member
  obtain ⟨z, hz, same⟩ := contribution
  exact Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_image.mpr ⟨z, hz, same⟩⟩

set_option backward.isDefEq.respectTransparency false in
theorem hullStable_of_interpolation (interpolate : Interpolation J) : HullStable J := by
  intro B d e R a c f
  apply Set.Subset.antisymm (hull_restrict_subset J R a f)
  rintro y ⟨k, h, g, factor, x, member, rfl⟩
  let p : Factorization J (J.map a ≫ f) := ⟨k, h, g, factor⟩
  obtain ⟨q, t, left, right⟩ := interpolate d e a c f p
  refine ⟨q.obj, q.left, q.right, q.fac, B.map (J.map t) x, ?_, ?_⟩
  · have moved := R.transport h t member
    change h ≫ t = a ≫ q.left at left
    change B.map (J.map t) x ∈ R.app (h ≫ t) at moved
    rwa [left] at moved
  · change J.map t ≫ q.right = g at right
    exact (B.map_comp_apply (J.map t) q.right x).symm.trans
      (congrArg (fun g => B.map g x) right)

theorem exact_of_certificates (cover : FiniteCover J) (interpolate : Interpolation J) : Exact J :=
  ⟨hullFinite_of_finiteCover J cover, hullStable_of_interpolation J interpolate⟩

section GroupoidSource

variable {G : Type u} [Groupoid.{u} G] (U : G ⥤ C)

/-- Invertibility in the source moves every contribution back to the identity factorization. -/
theorem groupoid_finiteCover : FiniteCover U := by
  classical
  intro d c f
  let root : Factorization U f := ⟨d, 𝟙 d, f, by rw [U.map_id, Category.id_comp]⟩
  refine ⟨{root}, fun p => ⟨root, Finset.mem_singleton_self _, inv p.left, ?_, ?_⟩⟩
  · exact IsIso.hom_inv_id p.left
  · change U.map (inv p.left) ≫ f = p.right
    have cancelled := congrArg (fun g => U.map (inv p.left) ≫ g) p.fac
    rw [← Category.assoc, ← U.map_comp, IsIso.inv_hom_id, U.map_id, Category.id_comp] at cancelled
    exact cancelled.symm

theorem groupoid_interpolation : Interpolation U := by
  intro d e a c f p
  let root : Factorization U f := ⟨e, 𝟙 e, f, by rw [U.map_id, Category.id_comp]⟩
  refine ⟨root, inv p.left ≫ a, ?_, ?_⟩
  · change p.left ≫ inv p.left ≫ a = a ≫ 𝟙 e
    rw [← Category.assoc, IsIso.hom_inv_id, Category.id_comp, Category.comp_id]
  · change U.map (inv p.left ≫ a) ≫ f = p.right
    rw [U.map_comp, Category.assoc]
    have cancelled := congrArg (fun g => U.map (inv p.left) ≫ g) p.fac
    rw [← Category.assoc, ← U.map_comp, IsIso.inv_hom_id, U.map_id, Category.id_comp] at cancelled
    exact cancelled.symm

theorem groupoid_exact : Exact U :=
  exact_of_certificates U (groupoid_finiteCover U) (groupoid_interpolation U)

end GroupoidSource

end MinervaOrder.FutureEvidence.WorldLift

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.Factorization' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.Factorization

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.Factorization.DominatedBy' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.Factorization.DominatedBy

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.Factorization.precompose' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.Factorization.precompose

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.Factorization.contribution_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.Factorization.contribution_mono

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.FiniteCover' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.FiniteCover

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.factorization_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.factorization_finite

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.finiteCover_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.finiteCover_of_finite

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.Interpolation' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.Interpolation

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.hullFinite_of_finiteCover' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.hullFinite_of_finiteCover

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.hullStable_of_interpolation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.hullStable_of_interpolation

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.exact_of_certificates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.exact_of_certificates

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.groupoid_finiteCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.groupoid_finiteCover

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.groupoid_interpolation' depends on axioms: [Classical.choice] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.groupoid_interpolation

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.groupoid_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.groupoid_exact
