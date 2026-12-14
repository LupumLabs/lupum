import Minerva.Experiments.FutureEvidence.FutureEvidencePrincipal
import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Algebra.GroupWithZero.WithZero
import Mathlib.Data.Fintype.Option

/-!
# Principal-profile controls

Parallel arrows separate births with identical endpoint values. An idempotent
cycle forces both the original and collapsed value into one future component.
-/

namespace MinervaOrder.FutureEvidence.PrincipalExamples

open CategoryTheory CategoryTheory.Limits

open WalkingParallelPair WalkingParallelPairHom

instance : FiniteFutures WalkingParallelPair := FiniteFutures.ofFinite _

abbrev parallelValues : WalkingParallelPair ⥤ Type :=
  (Functor.const WalkingParallelPair).obj Unit

theorem parallel_birth_components :
    (Behavior.principal (B := parallelValues) left ()).app left = ({()} : Finset Unit) ∧
    (Behavior.principal (B := parallelValues) left ()).app right = ∅ := by
  constructor
  · apply Finset.Subset.antisymm
    · intro x _
      exact Finset.mem_singleton.mpr (@Subsingleton.elim Unit _ _ _)
    · intro x _
      exact (Behavior.mem_principal _ _ _ _).mpr
        ⟨𝟙 one, Category.comp_id _, @Subsingleton.elim Unit _ _ _⟩
  · apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨g, hg, _⟩ := (Behavior.mem_principal _ _ _ _).mp hx
    cases g
    cases hg

theorem parallel_births_distinct :
    Behavior.principal (B := parallelValues) left () ≠ Behavior.principal right () := by
  intro equal
  have right_member : () ∈ (Behavior.principal (B := parallelValues) right ()).app right :=
    (Behavior.mem_principal _ _ _ _).mpr ⟨𝟙 one, Category.comp_id _, rfl⟩
  rw [← equal, parallel_birth_components.2] at right_member
  exact Finset.notMem_empty _ right_member

abbrev Cycle := SingleObj (WithZero Unit)

instance : FiniteFutures Cycle := by
  letI (c d : Cycle) : Finite (c ⟶ d) := inferInstanceAs (Finite (Option Unit))
  exact FiniteFutures.ofFinite _

def cycleAction : WithZero Unit → Bool → Bool
  | none, _ => false
  | some _, x => x

def cycleValues : Cycle ⥤ Type where
  obj _ := Bool
  map g := ↾cycleAction g
  map_id _ := rfl
  map_comp f g := by cases f <;> cases g <;> rfl

abbrev cycleRoot : Cycle := SingleObj.star _

abbrev zeroLoop : cycleRoot ⟶ cycleRoot := (0 : WithZero Unit)

theorem cycle_transport_collapses :
    cycleValues.map zeroLoop true = cycleValues.map zeroLoop false := rfl

theorem cycle_birth_components :
    (Behavior.principal (B := cycleValues) zeroLoop true).app zeroLoop =
      ({false, true} : Finset Bool) ∧
    (Behavior.principal (B := cycleValues) zeroLoop true).app (𝟙 cycleRoot) =
      ∅ := by
  constructor
  · apply Finset.Subset.antisymm
    · intro y _
      exact (show ∀ b : Bool, b ∈ ({false, true} : Finset Bool) by decide) y
    · intro y _
      apply (Behavior.mem_principal _ _ _ _).mpr
      cases y
      · exact ⟨zeroLoop, rfl, rfl⟩
      · exact ⟨𝟙 cycleRoot, rfl, rfl⟩
  · apply Finset.eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨g, hg, _⟩ := (Behavior.mem_principal _ _ _ _).mp hy
    cases g <;> cases hg

end MinervaOrder.FutureEvidence.PrincipalExamples

/-- info: 'MinervaOrder.FutureEvidence.PrincipalExamples.parallel_birth_components' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.PrincipalExamples.parallel_birth_components

/-- info: 'MinervaOrder.FutureEvidence.PrincipalExamples.parallel_births_distinct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.PrincipalExamples.parallel_births_distinct

/-- info: 'MinervaOrder.FutureEvidence.PrincipalExamples.cycleValues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.PrincipalExamples.cycleValues

/-- info: 'MinervaOrder.FutureEvidence.PrincipalExamples.cycle_transport_collapses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.PrincipalExamples.cycle_transport_collapses

/-- info: 'MinervaOrder.FutureEvidence.PrincipalExamples.cycle_birth_components' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.PrincipalExamples.cycle_birth_components
