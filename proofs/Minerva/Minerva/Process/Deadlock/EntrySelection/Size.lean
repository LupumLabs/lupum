import Minerva.Process.Deadlock.EntrySelection.Table
import Mathlib.Tactic.Ring

/-!
# Entry selection: the size of the lock program

## The question

`stuck_iff_reaches` (in `Main`) is a reduction only if the three lock words `realize (table n es)`
are small. How long are they, and how many locks do they name?

Polynomially many in the number `n` of nodes and the number `L = es.length` of edges, for
`1 ≤ n`: each word has at most `(64 n (L + 1))²` operations (`length_realize_le_poly`), and the
program names at most `3 (32 n (L + 1))²` locks (`card_locks_le_poly`).

## What the module owns

* `rounds_le`: for `1 ≤ n` every thread has at most `24 n L + 12 n + 18` rounds. Thread 0 has
  the most, `18 + L (24 n - 12) + 12 n`, so the bound is exact for it when `L = 0`.
* `length_realize_le`, `length_realize_le_poly`: the word of thread `i` has at most
  `4 rounds_i (rounds_0 + 1)` operations, hence at most `(64 n (L + 1))²`.
* `lockOf`, `locks`: the lock of an operation, and the locks that a program names.
* `card_locks_le`, `card_locks_le_poly`: the program names at most
  `rounds_0 rounds_1 + rounds_1 rounds_2 + rounds_0 rounds_2` locks, hence at most
  `3 (32 n (L + 1))²`.

## Proof

A word has one block per step and `2 rounds_i` steps, two partners per round (`length_word`,
`count_word`, in `Table`). A block acquires the partner values that the new counter value
excludes and releases those of the old one; each list filters the `rounds_j + 1` values of the
partner (`length_word_le`, in `Exclusion`), and thread 0 has the most rounds. Every lock is
`key i j p q` of an excluded pair (`mem_word`, in `Exclusion`); read from the smaller thread it
is `(i, j, p, q)` with `(i, j)` one of the planes `01`, `12`, `02`, `p < rounds_i` and
`q < rounds_j`. The polynomial forms use `rounds_i + 1 ≤ 32 n (L + 1)`.

Duplicate: `lockOf` repeats `DepthTwoBlocks.lockOf` of the tracked `Depth2Blocks`. It is kept
here so that the module imports `Table` only; one shared definition would need an edit of a
tracked file (`Locks` is the natural home).

## Non-claims

This bounds size; it does not formalize that `table n es` is computable in logarithmic space.
Lengths count operations, and an operation names its lock as one symbol, a tuple of two threads
and two naturals below `32 n (L + 1)`: a binary encoding costs `O(log (n (L + 1)))` bits per
operation. The bounds are polynomial in `n` and `L`, hence in the size of an input that lists the
nodes; with `n` written in binary and few edges they are not. No lower bound is proved: on ten
edge lists checked by `#eval` (two to five nodes, up to eight edges) the longest word has 13 to
36 percent of `(64 n (L + 1))²`, and the locks are exactly the excluded pairs.
-/

namespace Minerva.Process.Deadlock.EntrySelection

open Minerva.Process.Deadlock.Locks
open Exclusion

variable (n : ℕ) (es : List (ℕ × ℕ))

/-! ## Rounds -/

/-- Thread 0 has the most rounds. -/
private theorem rounds_le_zero (i : Fin 3) : rounds n es i ≤ rounds n es 0 := by
  have := span_nonneg n
  fin_cases i <;> simp only [rounds] <;> omega

/-- The rounds of thread 0 as an integer. -/
private theorem rounds_zero_cast : (rounds n es 0 : ℤ) = horizon n es + span n + 12 := by
  have := horizon_ge n es
  have := span_nonneg n
  simp only [rounds]
  omega

/-- Every thread has at most `24 n L + 12 n + 18` rounds. -/
theorem rounds_le (hn : 1 ≤ n) (i : Fin 3) :
    rounds n es i ≤ 24 * n * es.length + 12 * n + 18 := by
  have h0 := rounds_le_zero n es i
  have hz := rounds_zero_cast n es
  have hh : horizon n es = 18 + (es.length : ℤ) * period n := rfl
  have hs := span_eq n hn
  have hp : (es.length : ℤ) * period n = 24 * ((n : ℤ) * es.length) - 12 * es.length := by
    rw [period_eq, hs]
    ring
  have hc : ((24 * n * es.length + 12 * n + 18 : ℕ) : ℤ) =
      24 * ((n : ℤ) * es.length) + 12 * n + 18 := by
    push_cast
    ring
  omega

/-- Rounds below a product. -/
private theorem rounds_succ_le (hn : 1 ≤ n) (i : Fin 3) :
    rounds n es i + 1 ≤ 32 * n * (es.length + 1) := by
  have h := rounds_le n es hn i
  have h1 : 32 * n * (es.length + 1) = 32 * (n * es.length) + 32 * n := by ring
  have h2 : 24 * n * es.length = 24 * (n * es.length) := by ring
  omega

/-! ## Words of the table -/

/-- A thread meets each partner at most `rounds_0` times. -/
private theorem count_steps (i j : Fin 3) :
    ((table n es).steps j).count i ≤ rounds n es 0 := by
  refine le_trans ?_ (rounds_le_zero n es j)
  change (word n es j).count i ≤ _
  rw [count_word]
  split_ifs <;> omega

/-- The word of thread `i` has at most `4 rounds_i (rounds_0 + 1)` operations. -/
theorem length_realize_le (i : Fin 3) :
    (realize (table n es) i).length ≤ 4 * rounds n es i * (rounds n es 0 + 1) := by
  have h := length_word_le (table n es) (i := i) (B := rounds n es 0) (count_steps n es i)
  rw [show (table n es).steps i = word n es i from rfl, length_word] at h
  calc (realize (table n es) i).length = (Exclusion.word (table n es) i).length := rfl
    _ ≤ _ := h
    _ = _ := by ring

/-- The word of thread `i` has at most `(64 n (L + 1))²` operations. -/
theorem length_realize_le_poly (hn : 1 ≤ n) (i : Fin 3) :
    (realize (table n es) i).length ≤ (64 * n * (es.length + 1)) ^ 2 := by
  have h1 := rounds_succ_le n es hn i
  have h2 := rounds_succ_le n es hn 0
  calc (realize (table n es) i).length ≤ 4 * rounds n es i * (rounds n es 0 + 1) :=
        length_realize_le n es i
    _ ≤ 4 * (32 * n * (es.length + 1)) * (32 * n * (es.length + 1)) := by gcongr; omega
    _ = _ := by ring

/-! ## Locks -/

/-- The lock of an operation (as `DepthTwoBlocks.lockOf`). -/
def lockOf {L : Type*} : Op L → L
  | .acquire l => l
  | .release l => l

/-- The locks that a program over a finite thread type names. -/
def locks {L Θ : Type*} [DecidableEq L] [Fintype Θ] (P : Θ → List (Op L)) : Finset L :=
  Finset.univ.biUnion fun i => ((P i).map lockOf).toFinset

/-- The pairs of the three planes with values below the rounds. -/
private def box : Finset (Fin 3 × Fin 3 × ℕ × ℕ) :=
  ((Finset.range (rounds n es 0) ×ˢ Finset.range (rounds n es 1)).image
      fun x => ((0 : Fin 3), (1 : Fin 3), x.1, x.2)) ∪
    ((Finset.range (rounds n es 1) ×ˢ Finset.range (rounds n es 2)).image
      fun x => ((1 : Fin 3), (2 : Fin 3), x.1, x.2)) ∪
    ((Finset.range (rounds n es 0) ×ˢ Finset.range (rounds n es 2)).image
      fun x => ((0 : Fin 3), (2 : Fin 3), x.1, x.2))

/-- The box has at most one pair per two values. -/
private theorem card_box : (box n es).card ≤
    rounds n es 0 * rounds n es 1 + rounds n es 1 * rounds n es 2 +
      rounds n es 0 * rounds n es 2 := by
  unfold box
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans
    (Nat.add_le_add ?_ ?_)) ?_) <;> exact Finset.card_image_le.trans (by simp)

/-- An excluded pair lies in the box. -/
private theorem mem_box {i j : Fin 3} {p q : ℕ} (h : excluded n es i j p q) :
    (i, j, p, q) ∈ box n es := by
  obtain ⟨-, hp, -, hq, h⟩ := h
  fin_cases i <;> fin_cases j <;> simp_all [box]

/-- The key of a pair that the table excludes lies in the box. -/
private theorem key_mem_box {i j : Fin 3} {p q : ℕ} (h : (table n es).bad i j p q) :
    key i j p q ∈ box n es := by
  change (if i < j then excluded n es i j p q else excluded n es j i q p) at h
  unfold key
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [if_pos hij] at h
    rw [if_pos hij.le]
    exact mem_box n es h
  · rw [if_neg (lt_irrefl i)] at h
    obtain ⟨-, -, -, -, h⟩ := h
    fin_cases i <;> exact h.elim
  · rw [if_neg (not_lt_of_gt hij)] at h
    rw [if_neg (not_le_of_gt hij)]
    exact mem_box n es h

/-- The lock program of the table names at most `r0 r1 + r1 r2 + r0 r2` locks. -/
theorem card_locks_le :
    (locks (realize (table n es))).card ≤
      rounds n es 0 * rounds n es 1 + rounds n es 1 * rounds n es 2 +
        rounds n es 0 * rounds n es 2 := by
  refine (Finset.card_le_card fun l hl => ?_).trans (card_box n es)
  simp only [locks, Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset,
    List.mem_map] at hl
  obtain ⟨i, o, ho, rfl⟩ := hl
  obtain ⟨j, p, q, hb, rfl | rfl⟩ := mem_word (table n es) ho
  · exact key_mem_box n es hb
  · exact key_mem_box n es hb

/-- The lock program of the table names at most `3 (32 n (L + 1))²` locks. -/
theorem card_locks_le_poly (hn : 1 ≤ n) :
    (locks (realize (table n es))).card ≤ 3 * (32 * n * (es.length + 1)) ^ 2 := by
  have h0 := rounds_succ_le n es hn 0
  have h1 := rounds_succ_le n es hn 1
  have h2 := rounds_succ_le n es hn 2
  calc (locks (realize (table n es))).card ≤ _ := card_locks_le n es
    _ ≤ (32 * n * (es.length + 1)) * (32 * n * (es.length + 1)) +
          (32 * n * (es.length + 1)) * (32 * n * (es.length + 1)) +
          (32 * n * (es.length + 1)) * (32 * n * (es.length + 1)) := by
        gcongr <;> omega
    _ = _ := by ring

end Minerva.Process.Deadlock.EntrySelection

/-- info: 'Minerva.Process.Deadlock.EntrySelection.rounds_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.rounds_le

/-- info: 'Minerva.Process.Deadlock.EntrySelection.length_realize_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.length_realize_le

/-- info: 'Minerva.Process.Deadlock.EntrySelection.length_realize_le_poly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.length_realize_le_poly

/-- info: 'Minerva.Process.Deadlock.EntrySelection.card_locks_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.card_locks_le

/-- info: 'Minerva.Process.Deadlock.EntrySelection.card_locks_le_poly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.card_locks_le_poly
