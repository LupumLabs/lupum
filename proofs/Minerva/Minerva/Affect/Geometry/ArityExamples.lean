import MinervaOrder.FutureEvidence
import Mathlib.Data.Finset.Range

/-! Per-arrow finite evidence need not factor through a fixed finite alphabet.
This is a support obstruction, not a formal filtered-colimit preservation theorem. -/

namespace Minerva.Affect.Geometry.ArityExamples

open CategoryTheory MinervaOrder.FutureEvidence

abbrev Values : ℕ ⥤ Type := (Functor.const ℕ).obj ℕ
abbrev Stage (k : ℕ) : ℕ ⥤ Type := (Functor.const ℕ).obj (Fin (k + 1))

def inclusion (k : ℕ) : Stage k ⟶ Values where
  app _ := ↾Fin.val
  naturality _ _ _ := rfl

def relabel {A : Type} (label : A → ℕ) : (Functor.const ℕ).obj A ⟶ Values where
  app _ := ↾label
  naturality _ _ _ := rfl

/-- Each future has finite evidence, while the total set of labels is unbounded. -/
def growing : Behavior Values 0 where
  app {d} _ := Finset.range (d + 1)
  transport := by
    intro d e f g b member
    exact Finset.mem_range.mpr
      (Nat.lt_of_lt_of_le (Finset.mem_range.mp member) (Nat.add_le_add_right (leOfHom g) 1))

theorem endpoint_member (n : ℕ) :
    n ∈ growing.app (homOfLE (Nat.zero_le n)) :=
  Finset.mem_range.mpr (Nat.lt_succ_self n)

theorem no_finite_total_support (S : Finset ℕ) :
    ¬ (∀ (d : ℕ) (f : 0 ⟶ d), growing.app f ⊆ S) := by
  intro bounded
  have all : (Set.univ : Set ℕ) ⊆ (S : Set ℕ) := by
    intro n _
    exact bounded n (homOfLE (Nat.zero_le n)) (endpoint_member n)
  exact Set.infinite_univ (S.finite_toSet.subset all)

theorem not_from_finite {A : Type} [Finite A] (label : A → ℕ)
    (R : Behavior ((Functor.const ℕ).obj A) 0) : R.map (relabel label) ≠ growing := by
  classical
  letI : Fintype A := Fintype.ofFinite A
  letI : DecidableEq ℕ := Classical.decEq _
  intro same
  apply no_finite_total_support (Finset.univ.image label)
  intro d f b member
  rw [← same] at member
  obtain ⟨a, _, equal⟩ := Finset.mem_image.mp member
  exact Finset.mem_image.mpr ⟨a, Finset.mem_univ (α := A) a, equal⟩

theorem not_from_stage (k : ℕ) (R : Behavior (Stage k) 0) :
    R.map (inclusion k) ≠ growing :=
  not_from_finite Fin.val R

end Minerva.Affect.Geometry.ArityExamples

/-- info: 'Minerva.Affect.Geometry.ArityExamples.Values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.ArityExamples.Values

/-- info: 'Minerva.Affect.Geometry.ArityExamples.Stage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.ArityExamples.Stage

/-- info: 'Minerva.Affect.Geometry.ArityExamples.inclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.ArityExamples.inclusion

/-- info: 'Minerva.Affect.Geometry.ArityExamples.growing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.ArityExamples.growing

/-- info: 'Minerva.Affect.Geometry.ArityExamples.endpoint_member' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.ArityExamples.endpoint_member

/-- info: 'Minerva.Affect.Geometry.ArityExamples.no_finite_total_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.ArityExamples.no_finite_total_support

/-- info: 'Minerva.Affect.Geometry.ArityExamples.not_from_stage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.ArityExamples.not_from_stage

/-- info: 'Minerva.Affect.Geometry.ArityExamples.relabel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.ArityExamples.relabel

/-- info: 'Minerva.Affect.Geometry.ArityExamples.not_from_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.ArityExamples.not_from_finite
