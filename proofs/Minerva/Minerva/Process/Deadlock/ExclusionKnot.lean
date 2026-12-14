import Minerva.Process.Deadlock.Exclusion

/-!
# The knot: a blocked vector that every pair of threads allows

## The question

A reachable dead end of three threads projects, pair by pair, to vectors that the pair
restrictions reach (`Exclusion.cReach_proj`). Is the converse true up to existence: if some
blocked vector has all three projections reachable, does the maze reach a dead end? If so,
deadlock for three threads would reduce to reachability for two.

No. The knot is a maze without a reachable dead end in which the blocked vector `knotAt` has
every pair projection reachable.

## What the module owns

* `knotSteps`, `knotCells`, `knot`, `knotAt`: three threads of eight steps. Thread 0 steps
  against 2 then 1, thread 1 against 0 then 2, thread 2 against 1 then 0, four rounds each.
  Eleven value pairs are excluded: (1, 3), (2, 1), (3, 3) between 0 and 1; (1, 2), (2, 2),
  (3, 3) between 1 and 2; (1, 1), (1, 2), (2, 1), (2, 2), (3, 3) between 0 and 2, the value
  of the smaller thread first. `knotAt` is the vector at which every thread has taken five
  steps.
* `knot_free`: the knot reaches no dead end.
* `knot_blocked`: at `knotAt` every thread is unfinished and none can step.
* `knot_pairs`: every pair restriction reaches its projection of `knotAt`.
* `knot_unreachable`: the knot does not reach `knotAt`.

## Proof

The three pairs (3, 3) block `knotAt`. On a run to `knotAt` the other cells force thread 0's
second step against 1 after thread 1's second step against 0, thread 1's first step against 2
after thread 2's third step against 1, and thread 2's first step against 0 after thread 0's
third step against 2. With the word orders this is a cycle, so no run reaches `knotAt`. A
thread that misses its window runs on, so nothing waits forever.

`knot_free` rests on an invariant on the box of the words: no pair of threads stands at an
excluded pair, and the vector is none of the four legal vectors that the knot does not reach,
(5, 3, 5), (5, 4, 5), (5, 5, 5) and (7, 7, 7). Every enabled step keeps the invariant and no
vector of it is a dead end, by `decide` over the box. `knot_blocked` is `decide`,
`knot_pairs` follows explicit runs of the pair restrictions, and `knot_unreachable` combines
`knot_free` and `knot_blocked`.

## Non-claims

The module states nothing about complexity. It is one instance only: whether such devices
compose, so that pairwise reachability fails to decide deadlock in a family of mazes, is open
(Q449). These are model theorems over the coarse semantics of `Exclusion`. They make no claim
about a Rust source program or the shipped explorer.

The `Process.lean` root does not import this module. The `Minerva.Process.*` glob builds it.

## Citations

None. Register item Q449, 14 November 2026. The knot was found by the exact explorer
`docs/miscellany/2026-11-14-q449-pairwise-criterion.lean` (masks 268, 274, 283), which
reports 416 reachable vectors, none of them a dead end.
-/

namespace Minerva.Process.Deadlock.Exclusion

/-! ## The knot -/

/-- Three threads of four rounds: thread 0 steps against 2 then 1, thread 1 against 0 then 2,
thread 2 against 1 then 0. -/
def knotSteps : Fin 3 → List (Fin 3) :=
  ![[2, 1, 2, 1, 2, 1, 2, 1], [0, 2, 0, 2, 0, 2, 0, 2], [1, 0, 1, 0, 1, 0, 1, 0]]

/-- The excluded value pairs of the pair `i < j`, the value of `i` first. -/
def knotCells (i j : Fin 3) : List (ℕ × ℕ) :=
  if i = 0 ∧ j = 1 then [(1, 3), (2, 1), (3, 3)]
  else if i = 1 ∧ j = 2 then [(1, 2), (2, 2), (3, 3)]
  else if i = 0 ∧ j = 2 then [(1, 1), (1, 2), (2, 1), (2, 2), (3, 3)]
  else []

/-- Every excluded value lies strictly between zero and the last value four. -/
private theorem knotCells_range {i j : Fin 3} {p q : ℕ} (h : (p, q) ∈ knotCells i j) :
    1 ≤ p ∧ p ≤ 3 ∧ 1 ≤ q ∧ q ≤ 3 := by
  fin_cases i <;> fin_cases j <;> simp [knotCells] at h <;> omega

/-- A thread steps four times against each other thread and never against itself. -/
private theorem count_knotSteps (i j : Fin 3) :
    (knotSteps i).count j = 0 ∨ (knotSteps i).count j = 4 := by
  revert i j
  decide

/-- The knot: eleven excluded value pairs. -/
def knot : Maze (Fin 3) where
  steps := knotSteps
  bad i j p q := (p, q) ∈ knotCells i j ∨ (q, p) ∈ knotCells j i
  decBad _ _ _ _ := inferInstance
  irrefl := by decide
  symm _ _ _ _ := Or.comm
  zero_free _ _ _ h := by
    rcases h with h | h <;> have := knotCells_range h <;> omega
  last_free i j _ h := by
    have := count_knotSteps i j
    rcases h with h | h <;> have := knotCells_range h <;> omega

/-- The vector at which every thread has taken five steps. -/
def knotAt : Fin 3 → ℕ := ![5, 5, 5]

/-! ## Deciding steps -/

/-- Enabledness in a maze of three threads is decidable. -/
private instance (M : Maze (Fin 3)) (k : Fin 3 → ℕ) (i : Fin 3) : Decidable (CEnabled M k i) :=
  inferInstanceAs (Decidable (∃ j, (M.steps i)[k i]? = some j ∧
    ¬M.bad i j (val M i j (k i) + 1) (val M j i (k j))))

/-- The threads of `l` run in order from `k`, each enabled in turn, and end at `k'`. -/
private def Runs (M : Maze (Fin 3)) (k : Fin 3 → ℕ) : List (Fin 3) → (Fin 3 → ℕ) → Prop
  | [], k' => k' = k
  | i :: l, k' => CEnabled M k i ∧ Runs M (Function.update k i (k i + 1)) l k'

/-- A run of explicit threads is decidable. -/
private instance decRuns (M : Maze (Fin 3)) : ∀ k l k', Decidable (Runs M k l k')
  | k, [], k' => inferInstanceAs (Decidable (k' = k))
  | k, i :: l, k' =>
    haveI := decRuns M (Function.update k i (k i + 1)) l k'
    inferInstanceAs (Decidable (CEnabled M k i ∧ Runs M _ l k'))

/-- A run is a path of steps. -/
private theorem rtg_of_runs {M : Maze (Fin 3)} {a k : Fin 3 → ℕ} {l : List (Fin 3)}
    (h : Runs M a l k) : Relation.ReflTransGen (CStep M) a k := by
  induction l generalizing a with
  | nil => exact h ▸ .refl
  | cons i l ih => exact .head ⟨i, h.1, rfl⟩ (ih h.2)

/-- A run from the origin reaches its end. -/
private theorem cReach_of_runs {M : Maze (Fin 3)} {k : Fin 3 → ℕ} {l : List (Fin 3)}
    (h : Runs M (fun _ => 0) l k) : CReach M k :=
  rtg_of_runs h

/-! ## The invariant -/

/-- No pair of threads stands at an excluded pair of values. -/
private def KnotLegal (k : Fin 3 → ℕ) : Prop :=
  ∀ i j : Fin 3, ¬knot.bad i j (val knot i j (k i)) (val knot j i (k j))

/-- The legal vectors of the box that the knot does not reach. -/
private def knotGaps : List (ℕ × ℕ × ℕ) := [(5, 3, 5), (5, 4, 5), (5, 5, 5), (7, 7, 7)]

/-- The invariant: inside the box of the words, legal, and not a gap. -/
private def KnotInv (k : Fin 3 → ℕ) : Prop :=
  k 0 < 9 ∧ k 1 < 9 ∧ k 2 < 9 ∧ KnotLegal k ∧ (k 0, k 1, k 2) ∉ knotGaps

/-- The check at one vector: if it satisfies the invariant, every enabled step keeps the
invariant and the vector is not a dead end. -/
private def BoxOk (k : Fin 3 → ℕ) : Prop :=
  KnotInv k → (∀ i, CEnabled knot k i → KnotInv (Function.update k i (k i + 1))) ∧
    ¬DeadEnd knot k

/-- Legality is decidable. -/
private instance (k : Fin 3 → ℕ) : Decidable (KnotLegal k) :=
  inferInstanceAs
    (Decidable (∀ i j : Fin 3, ¬knot.bad i j (val knot i j (k i)) (val knot j i (k j))))

/-- The invariant is decidable. -/
private instance (k : Fin 3 → ℕ) : Decidable (KnotInv k) :=
  inferInstanceAs (Decidable (k 0 < 9 ∧ k 1 < 9 ∧ k 2 < 9 ∧ KnotLegal k ∧
    (k 0, k 1, k 2) ∉ knotGaps))

/-- Being a dead end is decidable for three threads. -/
private instance (M : Maze (Fin 3)) (k : Fin 3 → ℕ) : Decidable (DeadEnd M k) :=
  inferInstanceAs (Decidable ((∃ i, k i < (M.steps i).length) ∧ ∀ i, ¬CEnabled M k i))

/-- The check at one vector is decidable. -/
private instance (k : Fin 3 → ℕ) : Decidable (BoxOk k) :=
  inferInstanceAs (Decidable (KnotInv k →
    (∀ i, CEnabled knot k i → KnotInv (Function.update k i (k i + 1))) ∧ ¬DeadEnd knot k))

/-- The check holds on the whole box of the words. -/
private theorem knot_box : ∀ a < 9, ∀ b < 9, ∀ c < 9, BoxOk ![a, b, c] := by
  decide +kernel

/-- A vector of three threads is the vector of its three entries. -/
private theorem eq_vec (k : Fin 3 → ℕ) : k = ![k 0, k 1, k 2] := by
  funext m
  fin_cases m <;> rfl

/-- The check holds at every vector of the invariant. -/
private theorem boxOk_of_inv {k : Fin 3 → ℕ} (h : KnotInv k) : BoxOk k := by
  rw [eq_vec k] at h ⊢
  exact knot_box _ h.1 _ h.2.1 _ h.2.2.1

/-- Every reachable vector satisfies the invariant. -/
private theorem knotInv_of_cReach {k : Fin 3 → ℕ} (hk : CReach knot k) : KnotInv k := by
  induction hk with
  | refl => decide
  | tail _ hs ih =>
    obtain ⟨i, hi, rfl⟩ := hs
    exact (boxOk_of_inv ih ih).1 i hi

/-! ## Results -/

/-- The knot reaches no dead end. -/
theorem knot_free : ¬∃ k, CReach knot k ∧ DeadEnd knot k := by
  rintro ⟨k, hk, hd⟩
  have ih := knotInv_of_cReach hk
  exact (boxOk_of_inv ih ih).2 hd

/-- At `knotAt` every thread is unfinished and none can step. -/
theorem knot_blocked :
    (∀ i, knotAt i < (knot.steps i).length) ∧ ∀ i, ¬CEnabled knot knotAt i := by
  decide

/-- Every pair of threads reaches its projection of `knotAt` in its own restriction. -/
theorem knot_pairs (i j : Fin 3) (h : i ≠ j) :
    CReach (knot.restrict fun t => t = i ∨ t = j) (knot.proj (fun t => t = i ∨ t = j) knotAt) := by
  fin_cases i <;> fin_cases j
  · exact absurd rfl h
  · exact cReach_of_runs (l := [0, 1, 1, 0, 1]) (by decide)
  · exact cReach_of_runs (l := [0, 0, 0, 2, 2]) (by decide)
  · exact cReach_of_runs (l := [0, 1, 1, 0, 1]) (by decide)
  · exact absurd rfl h
  · exact cReach_of_runs (l := [2, 2, 2, 1, 1]) (by decide)
  · exact cReach_of_runs (l := [0, 0, 0, 2, 2]) (by decide)
  · exact cReach_of_runs (l := [2, 2, 2, 1, 1]) (by decide)
  · exact absurd rfl h

/-- The knot does not reach `knotAt`. -/
theorem knot_unreachable : ¬CReach knot knotAt :=
  fun h => knot_free ⟨knotAt, h, ⟨0, knot_blocked.1 0⟩, knot_blocked.2⟩

end Minerva.Process.Deadlock.Exclusion

/-- info: 'Minerva.Process.Deadlock.Exclusion.knot_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Exclusion.knot_free

/-- info: 'Minerva.Process.Deadlock.Exclusion.knot_blocked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Exclusion.knot_blocked

/-- info: 'Minerva.Process.Deadlock.Exclusion.knot_pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Exclusion.knot_pairs

/-- info: 'Minerva.Process.Deadlock.Exclusion.knot_unreachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Exclusion.knot_unreachable
