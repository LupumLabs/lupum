import MinervaOrder.FutureEvidenceHullCertificate
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-!
# Two independent obstructions to restricting algebras

Collapsing two parallel arrows to one arrow merges their distinct obligations.
Restriction along only one source arrow then loses the other obligation. All
factorization types are finite, so that obstruction is stability alone.
Collapsing the natural-number chain instead makes one hull fibre infinite.
-/

namespace MinervaOrder.FutureEvidence.WorldLift.ParallelCollapse

open CategoryTheory CategoryTheory.Limits
open WalkingParallelPair WalkingParallelPairHom

instance source_finite : Finite WalkingParallelPair :=
  Finite.of_injective (fun d => match d with | zero => false | one => true) (by
    intro d e same
    cases d <;> cases e <;> simp_all)

instance source_hom_finite (d e : WalkingParallelPair) : Finite (d ⟶ e) :=
  Finite.of_injective (fun f : d ⟶ e => match f with
    | .left => (0 : Fin 3) | .right => 1 | .id _ => 2) (by
      intro f g same
      cases f <;> cases g <;> simp_all)

def step : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)

def changeWorld : WalkingParallelPair ⥤ Fin 2 := parallelPair step step

def values : Fin 2 ⥤ Type := (Functor.const _).obj Bool

def profile : Behavior (changeWorld ⋙ values) zero where
  app f := match f with
    | .left => {false}
    | .right => {true}
    | .id _ => ∅
  transport := by
    intro d e f g x member
    cases f <;> cases g
    all_goals first | exact member | exact False.elim (Finset.notMem_empty x member)

theorem finite_hulls : HullFinite changeWorld :=
  hullFinite_of_finiteCover _ (finiteCover_of_finite _)

theorem right_mem_hull : true ∈ hull changeWorld profile step :=
  ⟨one, right, 𝟙 1, Category.comp_id step, true, Finset.mem_singleton_self true, rfl⟩

theorem right_not_mem_restricted_hull :
    true ∉ hull changeWorld (profile.restrict left) (𝟙 (1 : Fin 2)) := by
  rintro ⟨e, h, g, _, x, member, same⟩
  cases h
  change x ∈ ({false} : Finset Bool) at member
  have hx := Finset.mem_singleton.mp member
  subst x
  change false = true at same
  cases same

theorem not_stable : ¬ HullStable changeWorld := by
  intro stable
  have same := stable values zero one profile left 1 (𝟙 1)
  change hull changeWorld (profile.restrict left) (𝟙 (1 : Fin 2)) =
    hull changeWorld profile (step ≫ 𝟙 1) at same
  rw [Category.comp_id] at same
  apply right_not_mem_restricted_hull
  rw [same]
  exact right_mem_hull

theorem no_orderCompatible_restriction : ¬ OrderCompatible changeWorld :=
  fun lifts => not_stable (hullStable_of_orderCompatible _ lifts)

end MinervaOrder.FutureEvidence.WorldLift.ParallelCollapse

namespace MinervaOrder.FutureEvidence.WorldLift.ChainCollapse

open CategoryTheory

def changeWorld : ℕ ⥤ Discrete PUnit := (Functor.const _).obj ⟨PUnit.unit⟩

def values : Discrete PUnit ⥤ Type := (Functor.const _).obj ℕ

/-- Every fibre is finite, but their increasing union contains every natural number. -/
def profile : Behavior (changeWorld ⋙ values) 0 where
  app {d} _ := Finset.range (d + 1)
  transport := by
    intro d e f g x member
    exact Finset.mem_range.mpr
      (Nat.lt_of_lt_of_le (Finset.mem_range.mp member) (Nat.succ_le_succ (leOfHom g)))

theorem hull_univ : hull changeWorld profile (𝟙 (Discrete.mk PUnit.unit)) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro n
  exact ⟨n, homOfLE (Nat.zero_le n), 𝟙 _, Category.id_comp _, n,
    Finset.mem_range.mpr (Nat.lt_succ_self n), rfl⟩

theorem not_finite : ¬ HullFinite changeWorld := by
  intro finite
  have all := finite values 0 profile _ (𝟙 (Discrete.mk PUnit.unit))
  rw [hull_univ] at all
  change (Set.univ : Set ℕ).Finite at all
  exact Set.infinite_univ all

theorem no_orderCompatible_restriction : ¬ OrderCompatible changeWorld :=
  fun lifts => not_finite (hullFinite_of_orderCompatible _ lifts)

end MinervaOrder.FutureEvidence.WorldLift.ChainCollapse

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.ParallelCollapse.source_finite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.ParallelCollapse.source_finite

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.ParallelCollapse.source_hom_finite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.ParallelCollapse.source_hom_finite

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.ParallelCollapse.step' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.ParallelCollapse.step

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.ParallelCollapse.changeWorld' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.ParallelCollapse.changeWorld

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.ParallelCollapse.values' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.ParallelCollapse.values

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.ParallelCollapse.profile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.ParallelCollapse.profile

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.ParallelCollapse.finite_hulls' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.ParallelCollapse.finite_hulls

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.ParallelCollapse.right_mem_hull' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.ParallelCollapse.right_mem_hull

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.ParallelCollapse.right_not_mem_restricted_hull' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.ParallelCollapse.right_not_mem_restricted_hull

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.ParallelCollapse.not_stable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.ParallelCollapse.not_stable

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.ParallelCollapse.no_orderCompatible_restriction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.ParallelCollapse.no_orderCompatible_restriction

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.ChainCollapse.changeWorld' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.ChainCollapse.changeWorld

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.ChainCollapse.values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.ChainCollapse.values

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.ChainCollapse.profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.ChainCollapse.profile

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.ChainCollapse.hull_univ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.ChainCollapse.hull_univ

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.ChainCollapse.not_finite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.ChainCollapse.not_finite

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.ChainCollapse.no_orderCompatible_restriction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.ChainCollapse.no_orderCompatible_restriction
