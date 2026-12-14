import Minerva.Process.Deadlock.CloneOrdered
import Minerva.Process.Deadlock.ProjectionExamples

/-!
# Examples of ordered interval clones

Decided pins for `Minerva.Process.Deadlock.CloneOrdered`, over three threads indexed by
`Fin 3`. `three` is three copies of `+a -a`; `c01`, `c02`, `c12` are the shared clones of
its three holding intervals.

* `three_free`: `three` is deadlock free.
* `pairwise_stuck`: the pairwise blocks of packet, with no private clones and the
  cyclic order `c01 c02`, `c12 c01`, `c02 c12`, reach a stuck state: each thread holds its
  first clone and waits for its second.
* `order_needed`: the same cyclic order with the private clones. The blocks list the
  bundles, as `Layout` asks, but no rank increases along all three, and the expanded
  program reaches a stuck state. The order premise of `stuck_expandWith_iff` is needed.
* `expand_three`: the canonical expansion as explicit words. Each thread takes its private
  clone, then its shared clones in the common order `c01`, `c02`, `c12`.
* `expand_free`: the canonical expansion of `three` is deadlock free, by the ordered clone
  equivalence.

The verdict on `three` is decided: `decide +kernel` checks a breadth-first schedule family
(`ProjectionExamples.explore`, 20 schedules) by `Covers`. The stuck states are reached by
explicit schedules. The verdict on the canonical expansion is read from
`CloneOrdered.stuck_expand_iff`; it is not explored. These are semantic witnesses, not
claims about a Rust source program.
-/

namespace Minerva.Process.Deadlock.CloneOrderedExamples

open MinervaOrder.Spine
open Minerva.Process.Deadlock.Locks
open Minerva.Process.Deadlock.Grid
open Minerva.Process.Deadlock.CloneOrdered
open Minerva.Process.Deadlock.Clone (Opens)

private theorem not_stuck_of_free {L Θ : Type*} [DecidableEq L] [DecidableEq Θ]
    {P : Θ → List (Op L)} (h : DeadlockFree system Final (root P)) :
    ¬system.closure (Stuck system Final) (root P) :=
  fun ⟨_, hs, hterm, hnf⟩ => hnf (h hs hterm)

/-- Three copies of `+a -a`. -/
def three : Fin 3 → List (Op (Fin 1)) := fun _ => [.acquire 0, .release 0]

theorem three_noReacquire : Reduction.NoReacquire three :=
  (noReacquire_iff three).mpr (by decide)

/-- `three` is deadlock free. -/
theorem three_free : ¬system.closure (Stuck system Final) (root three) :=
  not_stuck_of_free
    (deadlockFree_of_covers (W := ProjectionExamples.explore three 7) (by decide +kernel)
      (by decide +kernel))

/-- The shared clone of the intervals of the threads `0` and `1`. -/
abbrev c01 : CL (Fin 1) (Fin 3) := sh 0 (0, 0) (1, 0)

/-- The shared clone of the intervals of the threads `0` and `2`. -/
abbrev c02 : CL (Fin 1) (Fin 3) := sh 0 (0, 0) (2, 0)

/-- The shared clone of the intervals of the threads `1` and `2`. -/
abbrev c12 : CL (Fin 1) (Fin 3) := sh 0 (1, 0) (2, 0)

/-! ## The pairwise blocks of the packet -/

/-- The pairwise blocks of `three`, with no private clones, in the cyclic order
`c01 c02`, `c12 c01`, `c02 c12`. -/
def pairwiseBlocks : Fin 3 → ℕ → List (CL (Fin 1) (Fin 3))
  | 0, _ => [c01, c02]
  | 1, _ => [c12, c01]
  | 2, _ => [c02, c12]

/-- The pairwise blocks never acquire a held clone, are `WF` and `Balanced`, and reach a
stuck state by the schedule `0 1 2`; `three` does not. -/
theorem pairwise_stuck :
    Reduction.NoReacquire (expandWith three pairwiseBlocks pairwiseBlocks) ∧
      WF (expandWith three pairwiseBlocks pairwiseBlocks) ∧
      Balanced (expandWith three pairwiseBlocks pairwiseBlocks) ∧
      system.closure (Stuck system Final) (root (expandWith three pairwiseBlocks pairwiseBlocks)) ∧
      ¬system.closure (Stuck system Final) (root three) := by
  refine ⟨(noReacquire_iff _).mpr (by decide), (wf_iff _).mpr (by decide),
    by unfold Balanced; decide, ⟨_, (run_path (w := [0, 1, 2]) rfl).reach, ?_, ?_⟩, three_free⟩
  · rw [terminal_iff]
    decide
  · unfold Final
    decide

/-! ## The order is needed -/

/-- The bundles of `three` in the cyclic order: the private clone, then the shared clones as
in `pairwiseBlocks`. -/
def cyclic : Fin 3 → ℕ → List (CL (Fin 1) (Fin 3))
  | 0, _ => [(0, (0, 0), none), c01, c02]
  | 1, _ => [(0, (1, 0), none), c12, c01]
  | 2, _ => [(0, (2, 0), none), c02, c12]

private theorem three_acquire {s : Fin 3} {m : ℕ} {a : Fin 1} :
    (three s)[m]? = some (.acquire a) ↔ m = 0 := by
  obtain rfl : a = 0 := Subsingleton.elim _ _
  rcases m with _ | _ | m <;> simp [three]

private theorem cyclic_eq (t : Fin 3) (j : ℕ) : cyclic t j = cyclic t 0 := by
  fin_cases t <;> rfl

private theorem mem_cyclic (t : Fin 3) (j : ℕ) (c : CL (Fin 1) (Fin 3)) :
    c ∈ cyclic t j ↔ InB three t 0 0 c := by
  obtain ⟨b, ⟨s, m⟩, _ | ⟨s', m'⟩⟩ := c <;> obtain rfl : b = 0 := Subsingleton.elim _ _
  · fin_cases t <;> fin_cases s <;> simp [cyclic, InB, sh]
  · fin_cases t <;> fin_cases s <;> fin_cases s' <;>
      simp [cyclic, InB, sh, three_acquire] <;> omega

/-- The cyclic blocks list the bundles with no repetition, for acquires and releases alike,
but no rank increases along all three acquire blocks. The expanded program reaches a stuck
state by the schedule `0 0 1 1 2 2`; `three` does not. -/
theorem order_needed :
    (∀ t n a, (three t)[n]? = some (.acquire a) →
      (cyclic t n).Nodup ∧ ∀ c, c ∈ cyclic t n ↔ InB three t a n c) ∧
    (∀ t m a j, (three t)[m]? = some (.release a) → Opens (three t) j m a →
      (cyclic t m).Nodup ∧ ∀ c, c ∈ cyclic t m ↔ InB three t a j c) ∧
    (¬∃ r : CL (Fin 1) (Fin 3) → ℕ, ∀ t, (cyclic t 0).Pairwise fun c d => r c < r d) ∧
    system.closure (Stuck system Final) (root (expandWith three cyclic cyclic)) ∧
    ¬system.closure (Stuck system Final) (root three) := by
  refine ⟨fun t n a hn => ?_, fun t m a j _ hopen => ?_, ?_,
    ⟨_, (run_path (w := [0, 0, 1, 1, 2, 2]) rfl).reach, ?_, ?_⟩, three_free⟩
  · obtain rfl : a = 0 := Subsingleton.elim _ _
    obtain rfl := three_acquire.mp hn
    exact ⟨by fin_cases t <;> decide, mem_cyclic t 0⟩
  · obtain rfl : a = 0 := Subsingleton.elim _ _
    obtain rfl := three_acquire.mp hopen.2.1
    exact ⟨by rw [cyclic_eq]; fin_cases t <;> decide, mem_cyclic t m⟩
  · rintro ⟨r, hr⟩
    have h0 := hr 0
    have h1 := hr 1
    have h2 := hr 2
    simp only [cyclic, List.pairwise_cons, List.mem_cons, forall_eq_or_imp,
      List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      List.Pairwise.nil, and_true] at h0 h1 h2
    omega
  · rw [terminal_iff]
    decide
  · unfold Final
    decide

/-! ## The canonical expansion -/

/-- The canonical expansion of `three`: each thread takes its private clone, then its shared
clones in the common order `c01`, `c02`, `c12`, and releases them in the same order. -/
theorem expand_three :
    expand three 0 = [.acquire (0, (0, 0), none), .acquire c01, .acquire c02,
      .release (0, (0, 0), none), .release c01, .release c02] ∧
    expand three 1 = [.acquire (0, (1, 0), none), .acquire c01, .acquire c12,
      .release (0, (1, 0), none), .release c01, .release c12] ∧
    expand three 2 = [.acquire (0, (2, 0), none), .acquire c02, .acquire c12,
      .release (0, (2, 0), none), .release c02, .release c12] := by
  decide +kernel

/-- The canonical expansion of `three` is deadlock free, by the ordered clone
equivalence. -/
theorem expand_free : ¬system.closure (Stuck system Final) (root (expand three)) :=
  fun h => three_free ((stuck_expand_iff three_noReacquire).mp h)

end Minerva.Process.Deadlock.CloneOrderedExamples

/-- info: 'Minerva.Process.Deadlock.CloneOrderedExamples.three_noReacquire' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.CloneOrderedExamples.three_noReacquire

/-- info: 'Minerva.Process.Deadlock.CloneOrderedExamples.three_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.CloneOrderedExamples.three_free

/-- info: 'Minerva.Process.Deadlock.CloneOrderedExamples.pairwise_stuck' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.CloneOrderedExamples.pairwise_stuck

/-- info: 'Minerva.Process.Deadlock.CloneOrderedExamples.order_needed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.CloneOrderedExamples.order_needed

/-- info: 'Minerva.Process.Deadlock.CloneOrderedExamples.expand_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.CloneOrderedExamples.expand_three

/-- info: 'Minerva.Process.Deadlock.CloneOrderedExamples.expand_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.CloneOrderedExamples.expand_free
