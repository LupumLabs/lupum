import Minerva.Process.Deadlock.Projection
import Minerva.Process.Deadlock.Bound

/-!
# Projection and copy exhibits

Pins for `Deadlock.Projection`. Locks and threads are `Fin` indices.

* `balanced_needed`: two copies of `+a` meet the copy hypothesis for `S = {0}`. They
  are `WF` and not `Balanced`. The pair reaches a stuck state, its projection to
  `{0}` does not. The copy theorem therefore needs `Balanced`.
* `wf_needed`: one thread `[-a]` and `S = ∅` meet the copy hypothesis. The program
  is `Balanced` and not `WF`. It is stuck at the root, while its projection is final
  at the root and deadlock free. The copy theorem therefore needs `WF`.
* `W m` is notation in this header; only `w2` and `w3` are defined. `W m` is the word
  with the blocks `+aᵢ +aᵢ₊₁ -aᵢ₊₁ -aᵢ` for i = 0 to m - 1, indices
  modulo m. `alph (W m)` has m locks. For m = 2 and m = 3, m - 1 copies are deadlock
  free and m copies reach a stuck state by the descending schedule
  (`w2_sharp`, `w3_sharp`). The per-word cap `(alph w).card` of the copy theorem is
  therefore sharp for these words: two of three copies of `W 3` fail the hypothesis,
  and the verdict changes (`w3_two_of_three`). Four copies of `W 2` reduce to two
  (`w2_four_to_two`).
* `reacquire_kept_once`: a re-acquire word, two copies, one kept. No pre-scan.

The deadlock-free verdicts are decided: `decide +kernel` checks a breadth-first
schedule family (`explore`) by `Covers`, and `deadlockFree_of_covers` reads it. The family has 9 schedules for
one copy of `W 2` and 124 for two copies of `W 3`. The soundness of a verdict reads
`Covers` only, not the fuel of `explore`. These are semantic witnesses,
not claims about a Rust program or the shipped explorer.
-/

namespace Minerva.Process.Deadlock.ProjectionExamples

open MinervaOrder.Spine
open Minerva.Process.Deadlock.Locks

variable {L : Type*} [DecidableEq L]

/-- One breadth-first round: extend each frontier schedule by each thread, and keep a
new end state only if its remaining vector is new. -/
def exploreStep {n : ℕ} (seen frontier : List (List (Fin n) × State L (Fin n))) :
    List (List (Fin n) × State L (Fin n)) :=
  frontier.foldl (fun acc ws => (List.finRange n).foldl (fun acc i =>
    match fire ws.2 i with
    | none => acc
    | some t =>
      if (seen ++ acc).any (fun p => decide (remaining p.2 = remaining t)) then acc
      else acc ++ [(ws.1 ++ [i], t)]) acc) []

/-- Breadth-first rounds from a seen list and a frontier. -/
def exploreAux {n : ℕ} : ℕ → List (List (Fin n) × State L (Fin n)) →
    List (List (Fin n) × State L (Fin n)) → List (List (Fin n) × State L (Fin n))
  | 0, seen, _ => seen
  | fuel + 1, seen, frontier =>
    let next := exploreStep seen frontier
    exploreAux fuel (seen ++ next) next

/-- One schedule for each reachable remaining vector, after `fuel` rounds. -/
def explore {n : ℕ} (P : Fin n → List (Op L)) (fuel : ℕ) : List (List (Fin n)) :=
  (exploreAux fuel [([], root P)] [([], root P)]).map Prod.fst

/-! ## `Balanced` is needed -/

/-- Two copies of `+a`. -/
abbrev leakPair : Fin 2 → List (Op (Fin 1)) := fun _ => [.acquire 0]

theorem balanced_needed :
    WF leakPair ∧ ¬Balanced leakPair ∧
      (∀ i ∉ ({0} : Finset (Fin 2)),
        (alph (leakPair i)).card ≤ (({0} : Finset (Fin 2)).filter (leakPair · = leakPair i)).card) ∧
      system.closure (Stuck system Final) (root leakPair) ∧
      ¬system.closure (Stuck system Final) (root (restrict leakPair {0})) := by
  refine ⟨(wf_iff leakPair).mpr (by decide), by unfold Balanced; decide, by decide,
    ⟨_, (run_path (w := [0]) rfl).reach, ?_, ?_⟩, ?_⟩
  · rw [terminal_iff]
    decide
  · unfold Final
    decide
  · rw [← deadlockFree_iff_not_closure_stuck]
    exact deadlockFree_of_covers (W := [[], [0]]) (by decide) (by decide)

/-! ## `WF` is needed -/

/-- One unowned release. -/
abbrev unownedOne : Fin 1 → List (Op (Fin 1)) := fun _ => [.release 0]

theorem wf_needed :
    ¬WF unownedOne ∧ Balanced unownedOne ∧
      (∀ i ∉ (∅ : Finset (Fin 1)),
        (alph (unownedOne i)).card ≤ ((∅ : Finset (Fin 1)).filter (unownedOne · = unownedOne i)).card) ∧
      Stuck system Final (root unownedOne) ∧ Final (root (restrict unownedOne ∅)) ∧
      ¬system.closure (Stuck system Final) (root (restrict unownedOne ∅)) := by
  refine ⟨fun h => absurd ((wf_iff unownedOne).mp h 0) (by decide), by unfold Balanced; decide,
    by decide, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [terminal_iff]
    decide
  · unfold Final
    decide
  · unfold Final
    decide
  · rw [← deadlockFree_iff_not_closure_stuck]
    exact deadlockFree_of_covers (W := [[]]) (by decide) (by decide)

/-! ## The word `W m` -/

/-- The block `+aᵢ +aᵢ₊₁ -aᵢ₊₁ -aᵢ`. -/
def block {m : ℕ} (i j : Fin m) : List (Op (Fin m)) :=
  [.acquire i, .acquire j, .release j, .release i]

/-- `W 2`. -/
abbrev w2 : List (Op (Fin 2)) := block 0 1 ++ block 1 0

/-- `W 3`. -/
abbrev w3 : List (Op (Fin 3)) := block 0 1 ++ block 1 2 ++ block 2 0

/-- `c` copies of a word. -/
abbrev copies (w : List (Op L)) (c : ℕ) : Fin c → List (Op L) := fun _ => w

/-- One copy of `W 2` is deadlock free; two copies reach a stuck state. -/
theorem w2_sharp :
    (alph w2).card = 2 ∧ WF (copies w2 2) ∧ Balanced (copies w2 2) ∧
      DeadlockFree system Final (root (copies w2 1)) ∧
      system.closure (Stuck system Final) (root (copies w2 2)) := by
  refine ⟨by decide, (wf_iff _).mpr (by decide), by unfold Balanced; decide,
    deadlockFree_of_covers (W := explore (copies w2 1) 9) (by decide +kernel)
      (by decide +kernel),
    ⟨_, (run_path (w := [0, 0, 0, 0, 0, 1]) rfl).reach, ?_, ?_⟩⟩
  · rw [terminal_iff]
    decide
  · unfold Final
    decide

/-- Two copies of `W 3` are deadlock free; three copies reach a stuck state by the
descending schedule. -/
theorem w3_sharp :
    (alph w3).card = 3 ∧ WF (copies w3 3) ∧ Balanced (copies w3 3) ∧
      DeadlockFree system Final (root (copies w3 2)) ∧
      system.closure (Stuck system Final) (root (copies w3 3)) := by
  refine ⟨by decide, (wf_iff _).mpr (by decide), by unfold Balanced; decide,
    deadlockFree_of_covers (W := explore (copies w3 2) 25) (by decide +kernel)
      (by decide +kernel),
    ⟨_, (run_path (w := List.replicate 9 0 ++ List.replicate 5 1 ++ [2]) rfl).reach, ?_, ?_⟩⟩
  · rw [terminal_iff]
    decide
  · unfold Final
    decide

/-- Two of three copies of `W 3` fail the copy hypothesis, and the verdict changes:
three copies reach a stuck state, the projection to two copies does not. -/
theorem w3_two_of_three :
    ¬(∀ i ∉ ({0, 1} : Finset (Fin 3)), (alph (copies w3 3 i)).card ≤
        (({0, 1} : Finset (Fin 3)).filter (copies w3 3 · = copies w3 3 i)).card) ∧
      system.closure (Stuck system Final) (root (copies w3 3)) ∧
      ¬system.closure (Stuck system Final) (root (restrict (copies w3 3) {0, 1})) := by
  refine ⟨by decide, w3_sharp.2.2.2.2, ?_⟩
  rw [← deadlockFree_iff_not_closure_stuck]
  exact deadlockFree_of_covers (W := explore (restrict (copies w3 3) {0, 1}) 25)
    (by decide +kernel) (by decide +kernel)

/-- Four copies of `W 2` meet the copy hypothesis with two kept copies. -/
theorem w2_four_to_two :
    (∀ i ∉ ({0, 1} : Finset (Fin 4)), (alph (copies w2 4 i)).card ≤
        (({0, 1} : Finset (Fin 4)).filter (copies w2 4 · = copies w2 4 i)).card) ∧
      system.closure (Stuck system Final) (root (restrict (copies w2 4) {0, 1})) ∧
      system.closure (Stuck system Final) (root (copies w2 4)) := by
  have hS : ∀ i ∉ ({0, 1} : Finset (Fin 4)), (alph (copies w2 4 i)).card ≤
      (({0, 1} : Finset (Fin 4)).filter (copies w2 4 · = copies w2 4 i)).card := by decide
  have hr : system.closure (Stuck system Final) (root (restrict (copies w2 4) {0, 1})) := by
    refine ⟨_, (run_path (w := [0, 0, 0, 0, 0, 1]) rfl).reach, ?_, ?_⟩
    · rw [terminal_iff]
      decide
    · unfold Final
      decide
  exact ⟨hS, hr, (stuck_reachable_iff_restrict_of_copies ((wf_iff _).mpr (by decide))
    (by unfold Balanced; decide) _ hS).mpr hr⟩

/-- A re-acquire word, two copies, one kept: the kept copy is stuck on its own
wait-for cycle of length one. -/
abbrev reacquirePair : Fin 2 → List (Op (Fin 1)) :=
  fun _ => [.acquire 0, .acquire 0, .release 0]

theorem reacquire_kept_once :
    (∀ i ∉ ({0} : Finset (Fin 2)), (alph (reacquirePair i)).card ≤
        (({0} : Finset (Fin 2)).filter (reacquirePair · = reacquirePair i)).card) ∧
      system.closure (Stuck system Final) (root (restrict reacquirePair {0})) ∧
      system.closure (Stuck system Final) (root reacquirePair) := by
  have hS : ∀ i ∉ ({0} : Finset (Fin 2)), (alph (reacquirePair i)).card ≤
      (({0} : Finset (Fin 2)).filter (reacquirePair · = reacquirePair i)).card := by decide
  have hr : system.closure (Stuck system Final) (root (restrict reacquirePair {0})) := by
    refine ⟨_, (run_path (w := [0]) rfl).reach, ?_, ?_⟩
    · rw [terminal_iff]
      decide
    · unfold Final
      decide
  exact ⟨hS, hr, (stuck_reachable_iff_restrict_of_copies ((wf_iff _).mpr (by decide))
    (by unfold Balanced; decide) _ hS).mpr hr⟩

end Minerva.Process.Deadlock.ProjectionExamples

/-- info: 'Minerva.Process.Deadlock.ProjectionExamples.balanced_needed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ProjectionExamples.balanced_needed

/-- info: 'Minerva.Process.Deadlock.ProjectionExamples.w2_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ProjectionExamples.w2_sharp

/-- info: 'Minerva.Process.Deadlock.ProjectionExamples.w3_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ProjectionExamples.w3_sharp

/-- info: 'Minerva.Process.Deadlock.ProjectionExamples.w3_two_of_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ProjectionExamples.w3_two_of_three

/-- info: 'Minerva.Process.Deadlock.ProjectionExamples.w2_four_to_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ProjectionExamples.w2_four_to_two

/-- info: 'Minerva.Process.Deadlock.ProjectionExamples.reacquire_kept_once' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ProjectionExamples.reacquire_kept_once

/-- info: 'Minerva.Process.Deadlock.ProjectionExamples.wf_needed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ProjectionExamples.wf_needed
