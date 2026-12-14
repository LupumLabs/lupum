import Minerva.Process.Deadlock.IllFormed

/-!
# Pins for programs that are not well formed

* `lone_release_stuck`: the one thread `-A` reaches a stuck state. Its word is
  `Balanced` in the set semantics and not `WF`.
* `lone_pair_free`: the one thread `+A -A` is deadlock free, by the lock order law.
* `copies_of_release_stuck`: two copies of the guarded word of `-A` reach a stuck
  state, by `IllFormed.stuck_copies_iff_of_card_le`, which has no `WF` premise.
* `used_needs_wf`: the projection cutoff by used locks needs `WF`. The thread `-A`
  reaches a stuck state and acquires no lock, so only the empty projection is within
  the bound.

The pins fix the degenerate case that answers register Q415.
-/

namespace Minerva.Process.Deadlock.IllFormedExamples

open MinervaOrder.Spine
open Minerva.Process.Deadlock.Locks

/-- One lock. -/
abbrev A : Unit := ()

/-- The word `-A`. -/
def rel : Unit → List (Op Unit) := fun _ => [.release A]

/-- The word `+A -A`. -/
def pair : Unit → List (Op Unit) := fun _ => [.acquire A, .release A]

theorem rel_balanced : Balanced rel := by
  rintro ⟨⟩
  decide

theorem rel_not_wf : ¬WF rel := fun wf => by
  have := wf () [] A [] rfl
  simp [held] at this

theorem lone_release_stuck : system.closure (Stuck system Final) (root rel) :=
  IllFormed.stuck_of_not_wf rel_not_wf

theorem lone_pair_free : DeadlockFree system Final (root pair) := by
  refine deadlockFree_of_ordered (fun _ _ : Unit => False) ?_ ?_ ?_
  · rw [wf_iff]
    rintro ⟨⟩
    decide
  · rintro ⟨⟩
    decide
  · rw [ordered_iff]
    rintro ⟨⟩
    decide

theorem copies_of_release_stuck :
    system.closure (Stuck system Final) (root (Guarded.copies (Fin 2) rel [()])) :=
  (IllFormed.stuck_copies_iff_of_card_le rel_balanced (by simp) (by simp) (by simp)).mpr
    lone_release_stuck

/-- The cutoff by used locks needs `WF`: `-A` reaches a stuck state and acquires no lock,
so only the empty projection is within the bound, and it does not reach a stuck state. -/
theorem used_needs_wf :
    Balanced rel ∧ system.closure (Stuck system Final) (root rel) ∧
      ¬∃ S : Finset Unit, S.card ≤ (Finset.univ.biUnion fun i => alph (rel i)).card ∧
        system.closure (Stuck system Final) (root (restrict rel S)) := by
  refine ⟨rel_balanced, lone_release_stuck, ?_⟩
  rintro ⟨S, hS, hstuck⟩
  have hS0 : S = ∅ := by
    have h0 : (Finset.univ.biUnion fun i => alph (rel i)).card = 0 := by decide
    rw [h0] at hS
    exact Finset.card_eq_zero.mp (Nat.le_zero.mp hS)
  subst hS0
  have hnil : restrict rel ∅ = fun _ => ([] : List (Op Unit)) := by
    funext j
    simp [restrict]
  rw [hnil] at hstuck
  exact IllFormed.not_stuck_nil hstuck

end Minerva.Process.Deadlock.IllFormedExamples

/-- info: 'Minerva.Process.Deadlock.IllFormedExamples.rel_balanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.IllFormedExamples.rel_balanced

/-- info: 'Minerva.Process.Deadlock.IllFormedExamples.rel_not_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.IllFormedExamples.rel_not_wf

/-- info: 'Minerva.Process.Deadlock.IllFormedExamples.lone_release_stuck' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.IllFormedExamples.lone_release_stuck

/-- info: 'Minerva.Process.Deadlock.IllFormedExamples.lone_pair_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.IllFormedExamples.lone_pair_free

/-- info: 'Minerva.Process.Deadlock.IllFormedExamples.copies_of_release_stuck' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.IllFormedExamples.copies_of_release_stuck

/-- info: 'Minerva.Process.Deadlock.IllFormedExamples.used_needs_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.IllFormedExamples.used_needs_wf
