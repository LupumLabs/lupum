import MinervaOrder.FiniteRelation
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Defs

/-! Positive natural coefficients preserve existential composition; cancellation does not. -/

namespace MinervaOrder.FiniteRelation

variable {A B D : Type}

def positive (r : Matrix A B Nat) : Table A B := fun a b => decide (0 < r a b)

theorem positive_mul [Fintype B] (r : Matrix A B Nat) (s : Matrix B D Nat) :
    positive (r * s) = comp (positive r) (positive s) := by
  funext a d
  apply Bool.eq_iff_iff.mpr
  simp [positive, comp_true, Matrix.mul_apply, Finset.sum_pos_iff]

theorem positive_add (r s : Matrix A B Nat) :
    positive (r + s) = choice (positive r) (positive s) := by
  funext a b
  apply Bool.eq_iff_iff.mpr
  simp [positive, choice]

def counts (r : Table A B) : Matrix A B Nat := fun a b => if r a b then 1 else 0

theorem positive_counts (r : Table A B) : positive (counts r) = r := by
  funext a b
  cases same : r a b <;> simp [positive, counts, same]

theorem two_paths :
    let first : Table Unit Bool := fun _ _ => true
    let second : Table Bool Unit := fun _ _ => true
    (counts first * counts second) () () = 2 ∧ comp first second () () = true := by
  decide

def nonzero {R : Type} [Zero R] [DecidableEq R] (r : Matrix A B R) : Table A B :=
  fun a b => decide (r a b ≠ 0)

theorem cancellation :
    let first : Matrix Unit Bool Rat := fun _ _ => 1
    let second : Matrix Bool Unit Rat := fun b _ => if b then -1 else 1
    nonzero (first * second) () () = false ∧
      comp (nonzero first) (nonzero second) () () = true := by
  simp [nonzero, Matrix.mul_apply, comp]

end MinervaOrder.FiniteRelation

/-- info: 'MinervaOrder.FiniteRelation.positive' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FiniteRelation.positive

/-- info: 'MinervaOrder.FiniteRelation.positive_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiniteRelation.positive_mul

/-- info: 'MinervaOrder.FiniteRelation.positive_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiniteRelation.positive_add

/-- info: 'MinervaOrder.FiniteRelation.counts' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FiniteRelation.counts

/-- info: 'MinervaOrder.FiniteRelation.positive_counts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiniteRelation.positive_counts

/-- info: 'MinervaOrder.FiniteRelation.two_paths' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiniteRelation.two_paths

/-- info: 'MinervaOrder.FiniteRelation.nonzero' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FiniteRelation.nonzero

/-- info: 'MinervaOrder.FiniteRelation.cancellation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiniteRelation.cancellation
