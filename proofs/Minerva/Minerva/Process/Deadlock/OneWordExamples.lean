import Minerva.Process.Deadlock.OneWord
import Minerva.Process.Deadlock.ReductionExamples
import Minerva.Process.Deadlock.SupersequenceExamples

/-!
# One-word exhibits

Pins for `Deadlock.OneWord` over the two letters of `Bool`, on the instances of
`SupersequenceExamples`. One string and two letters give three scripts and one word of
44 operations over 10 locks. For the string `false true` with one phase of each
letter, three copies of the word reach a stuck state. For `false false`, five copies
are deadlock free: more copies than scripts do not create a deadlock.

On the graphs of `ReductionExamples` with k = 2: the word of the path has 56
operations over 9 locks, and two copies reach a stuck state (the independent pair
v₀, v₂). The word of the triangle has 64 operations, and three copies are deadlock
free. These are semantic witnesses, not claims about a Rust source program.
-/

namespace Minerva.Process.Deadlock.OneWordExamples

open MinervaOrder.Spine
open Minerva.Process.Deadlock.Locks
open Minerva.Process.Deadlock.Supersequence
open Minerva.Process.Deadlock.SupersequenceExamples
open Minerva.Process.Deadlock.OneWord

/-- The follower block first, then the pacers. -/
abbrev order3 : List (Fin 1 ⊕ Bool) := [.inl 0, .inr false, .inr true]

theorem order3_nodup : order3.Nodup := by decide

theorem order3_all : ∀ t, t ∈ order3 := by
  rintro (i | b)
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    simp
  · cases b <;> simp

theorem ft_size :
    (oneWord ring3 order3 (fun _ => [false, true]) fun _ => 1).length = 44 ∧
      Fintype.card (Lock 1 Bool ⊕ (Fin 1 ⊕ Bool)) = 10 := by
  refine ⟨by decide, ?_⟩
  rw [OneWord.card_lock]
  simp

/-- `false true` with one phase of each letter: three copies of the one word are
stuck. -/
theorem ft_stuck :
    system.closure (Stuck system Final)
      (root fun _ : Fin 3 => oneWord ring3 order3 (fun _ => [false, true]) fun _ => 1) :=
  (stuck_oneWord_iff ring3_fix ring3_cyc order3_nodup order3_all (by simp) _ _).mpr
    ⟨[false, true], by decide, fun _ => List.Sublist.refl _⟩

/-- `false false` with one phase of each letter: five copies of the one word are
deadlock free. -/
theorem ff_deadlockFree :
    DeadlockFree system Final
      (root fun _ : Fin 5 => oneWord ring3 order3 (fun _ => [false, false]) fun _ => 1) := by
  rw [deadlockFree_iff_not_closure_stuck,
    stuck_oneWord_iff ring3_fix ring3_cyc order3_nodup order3_all (by simp)]
  rintro ⟨y, hcount, hsub⟩
  have h := (hsub 0).count_le false
  rw [hcount false] at h
  simp at h

/-! ## Independent sets -/

open Minerva.Process.Deadlock.ReductionExamples in
theorem graph_size :
    (graphWord path 2).length = 56 ∧ (graphWord triangle 2).length = 64 ∧
      Fintype.card (Reduction.Lock 3 2 2 ⊕ Fin 2) = 9 :=
  ⟨graphWord_length (by unfold Reduction.Graph.Loopless; decide),
    graphWord_length (by unfold Reduction.Graph.Loopless; decide), card_graphLock 3 2 2⟩

open Minerva.Process.Deadlock.ReductionExamples in
/-- The path has an independent pair: two copies of its word are stuck. -/
theorem path_stuck :
    system.closure (Stuck system Final) (root fun _ : Fin 2 => graphWord path 2) :=
  (stuck_graphWord_iff le_rfl (by simp)).mpr (by decide)

open Minerva.Process.Deadlock.ReductionExamples in
/-- The triangle has no independent pair: three copies of its word are deadlock free. -/
theorem triangle_deadlockFree :
    DeadlockFree system Final (root fun _ : Fin 3 => graphWord triangle 2) := by
  rw [deadlockFree_iff_not_closure_stuck, stuck_graphWord_iff le_rfl (by simp)]
  decide

end Minerva.Process.Deadlock.OneWordExamples

/-- info: 'Minerva.Process.Deadlock.OneWordExamples.order3_nodup' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.OneWordExamples.order3_nodup

/-- info: 'Minerva.Process.Deadlock.OneWordExamples.order3_all' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.OneWordExamples.order3_all

/-- info: 'Minerva.Process.Deadlock.OneWordExamples.ft_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.OneWordExamples.ft_size

/-- info: 'Minerva.Process.Deadlock.OneWordExamples.ft_stuck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.OneWordExamples.ft_stuck

/-- info: 'Minerva.Process.Deadlock.OneWordExamples.ff_deadlockFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.OneWordExamples.ff_deadlockFree

/-- info: 'Minerva.Process.Deadlock.OneWordExamples.graph_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.OneWordExamples.graph_size

/-- info: 'Minerva.Process.Deadlock.OneWordExamples.path_stuck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.OneWordExamples.path_stuck

/-- info: 'Minerva.Process.Deadlock.OneWordExamples.triangle_deadlockFree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.OneWordExamples.triangle_deadlockFree
