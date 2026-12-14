import Minerva.Experiments.FutureEvidence.ProfileExtension
import Minerva.Experiments.FutureEvidence.FutureEvidencePrincipal

/-!
Principals require finite factorization images, not finite outgoing-arrow types.
This leaf reuses `Behavior` and the existing `FutureSquare`; the landed finite
principal constructor is unchanged. All finiteness below is mathematical.
-/

namespace Minerva.Experiments.FutureEvidence.ProfileAdmissible

open CategoryTheory
open MinervaOrder.FutureEvidence
open ProfileExtension

universe u

variable {C : Type u} [Category.{u} C] {X : C ⥤ Type u}
variable {c d e b : C}

/-- Every actual factorization contributes before equal endpoint values merge. -/
def trace (f : c ⟶ d) (a : X.obj d) (h : c ⟶ e) : Set (X.obj e) :=
  { y | ∃ g : d ⟶ e, f ≫ g = h ∧ X.map g a = y }

/-- Exactly the values whose principal has a finite component at every arrow. -/
def Admissible (f : c ⟶ d) (a : X.obj d) : Prop :=
  ∀ ⦃e : C⦄ (h : c ⟶ e), (trace f a h).Finite

abbrev Atom (X : C ⥤ Type u) {c d : C} (f : c ⟶ d) :=
  { a : X.obj d // Admissible f a }

theorem occurrence_admissible (R : Behavior X c) (f : c ⟶ d) {a : X.obj d}
    (member : a ∈ R.app f) : Admissible f a := by
  intro e h
  apply (R.app h).finite_toSet.subset
  rintro y ⟨g, rfl, rfl⟩
  exact R.transport f g member

noncomputable def principal (f : c ⟶ d) (a : X.obj d) (ha : Admissible f a) : Behavior X c := by
  classical
  refine ⟨fun {e} h => (ha h).toFinset, ?_⟩
  intro e z h k y member
  rw [Set.Finite.mem_toFinset] at member ⊢
  obtain ⟨g, hg, rfl⟩ := member
  refine ⟨g ≫ k, ?_, ?_⟩
  · rw [← Category.assoc, hg]
  · exact X.map_comp_apply g k a

@[simp]
theorem mem_principal (f : c ⟶ d) (a : X.obj d) (ha : Admissible f a)
    (h : c ⟶ e) (y : X.obj e) :
    y ∈ (principal f a ha).app h ↔ ∃ g : d ⟶ e, f ≫ g = h ∧ X.map g a = y := by
  classical
  simp only [principal, Set.Finite.mem_toFinset, trace, Set.mem_setOf_eq]

theorem principal_contains (f : c ⟶ d) (a : X.obj d) (ha : Admissible f a) :
    a ∈ (principal f a ha).app f :=
  (mem_principal f a ha f a).mpr ⟨𝟙 d, Category.comp_id _, X.map_id_apply d a⟩

theorem principal_subset (R : Behavior X c) (f : c ⟶ d) {a : X.obj d}
    (member : a ∈ R.app f) (ha : Admissible f a) (h : c ⟶ e) :
    (principal f a ha).app h ⊆ R.app h := by
  intro y hy
  obtain ⟨g, rfl, rfl⟩ := (mem_principal f a ha h y).mp hy
  exact R.transport f g member

theorem principal_minimal (R : Behavior X c) (f : c ⟶ d) (a : X.obj d)
    (ha : Admissible f a) :
    (∀ e (h : c ⟶ e), (principal f a ha).app h ⊆ R.app h) ↔ a ∈ R.app f :=
  ⟨fun below => below d f (principal_contains f a ha), fun member _ h => principal_subset R f member ha h⟩

theorem principal_upperBound_iff (J : Joins X) (f : c ⟶ d) (a : X.obj d)
    (ha : Admissible f a) (y : X.obj c) :
    J.ordered.UpperBound (principal f a ha) y ↔ J.le a (X.map f y) := by
  constructor
  · intro bound
    exact bound d f a (principal_contains f a ha)
  · intro below e h z member
    obtain ⟨g, factor, rfl⟩ := (mem_principal f a ha h z).mp member
    have moved := J.map_mono g below
    rwa [← X.map_comp_apply f g y, factor] at moved

theorem transport_admissible {f : c ⟶ d} {a : X.obj d} (ha : Admissible f a) (g : d ⟶ e) :
    Admissible (f ≫ g) (X.map g a) := by
  intro z h
  apply (ha h).subset
  rintro y ⟨k, factor, value⟩
  refine ⟨g ≫ k, ?_, (X.map_comp_apply g k a).trans value⟩
  rwa [← Category.assoc]

theorem square_admissible {f : c ⟶ d} {h : c ⟶ b} {a : X.obj d}
    (ha : Admissible f a) (s : FutureSquare f h) :
    Admissible s.bottom (X.map s.right a) := by
  intro z k
  apply (ha (h ≫ k)).subset
  rintro y ⟨t, factor, value⟩
  refine ⟨s.right ≫ t, ?_, (X.map_comp_apply s.right t a).trans value⟩
  rw [← Category.assoc, s.commutes, Category.assoc, factor]

/-- This membership equality states the unrestricted square decomposition without
forming an arbitrary union of profiles as a new carrier operation. -/
theorem mem_restrict_principal_iff (f : c ⟶ d) (h : c ⟶ b) (a : X.obj d)
    (ha : Admissible f a) (k : b ⟶ e) (y : X.obj e) :
    y ∈ ((principal f a ha).restrict h).app k ↔
      ∃ s : FutureSquare f h,
        y ∈ (principal s.bottom (X.map s.right a) (square_admissible ha s)).app k := by
  change y ∈ (principal f a ha).app (h ≫ k) ↔ _
  rw [mem_principal]
  constructor
  · rintro ⟨g, factor, value⟩
    let s : FutureSquare f h := ⟨e, g, k, factor⟩
    exact ⟨s, (mem_principal _ _ _ _ _).mpr
      ⟨𝟙 e, Category.comp_id k, (X.map_id_apply e (X.map g a)).trans value⟩⟩
  · rintro ⟨s, member⟩
    obtain ⟨g, factor, value⟩ := (mem_principal _ _ _ _ _).mp member
    refine ⟨s.right ≫ g, ?_, (X.map_comp_apply s.right g a).trans value⟩
    rw [← Category.assoc, s.commutes, Category.assoc, factor]

/-- The selected square range is an actual finite restricted-principal component. -/
noncomputable def squareValues (f : c ⟶ d) (h : c ⟶ b) (a : X.obj d)
    (ha : Admissible f a) (k : b ⟶ e) : Finset (X.obj e) :=
  (principal f a ha).app (h ≫ k)

@[simp]
theorem mem_squareValues (f : c ⟶ d) (h : c ⟶ b) (a : X.obj d)
    (ha : Admissible f a) (k : b ⟶ e) (z : X.obj e) :
    z ∈ squareValues f h a ha k ↔ ∃ g : d ⟶ e, f ≫ g = h ≫ k ∧ X.map g a = z :=
  mem_principal f a ha (h ≫ k) z

theorem square_value_admissible {f : c ⟶ d} {h : c ⟶ b} {a : X.obj d}
    (ha : Admissible f a) {k : b ⟶ e} {z : X.obj e}
    (member : z ∈ squareValues f h a ha k) : Admissible k z :=
  occurrence_admissible ((principal f a ha).restrict h) k member

theorem identity_admissible (a : X.obj c) : Admissible (𝟙 c) a :=
  occurrence_admissible (Behavior.pure a) (𝟙 c) (Behavior.mem_pure_current a)

theorem principal_id (a : X.obj c) (ha : Admissible (𝟙 c) a) :
    principal (𝟙 c) a ha = Behavior.pure a := by
  apply Behavior.ext_mem
  intro e h y
  rw [mem_principal, Behavior.pure_app_mem]
  constructor
  · rintro ⟨g, factor, value⟩
    simp only [Category.id_comp] at factor
    subst g
    exact value.symm
  · intro value
    exact ⟨h, Category.id_comp _, value.symm⟩

end Minerva.Experiments.FutureEvidence.ProfileAdmissible

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileAdmissible.trace' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileAdmissible.trace

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileAdmissible.Admissible' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileAdmissible.Admissible

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileAdmissible.Atom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileAdmissible.Atom

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileAdmissible.occurrence_admissible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileAdmissible.occurrence_admissible

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileAdmissible.principal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileAdmissible.principal

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileAdmissible.mem_principal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileAdmissible.mem_principal

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileAdmissible.principal_contains' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileAdmissible.principal_contains

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileAdmissible.principal_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileAdmissible.principal_subset

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileAdmissible.principal_minimal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileAdmissible.principal_minimal

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileAdmissible.principal_upperBound_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileAdmissible.principal_upperBound_iff

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileAdmissible.transport_admissible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileAdmissible.transport_admissible

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileAdmissible.square_admissible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileAdmissible.square_admissible

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileAdmissible.mem_restrict_principal_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileAdmissible.mem_restrict_principal_iff

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileAdmissible.squareValues' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileAdmissible.squareValues

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileAdmissible.mem_squareValues' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileAdmissible.mem_squareValues

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileAdmissible.square_value_admissible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileAdmissible.square_value_admissible

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileAdmissible.identity_admissible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileAdmissible.identity_admissible

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileAdmissible.principal_id' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileAdmissible.principal_id
