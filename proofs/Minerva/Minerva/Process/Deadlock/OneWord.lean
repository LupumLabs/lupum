import Minerva.Process.Deadlock.Guarded
import Minerva.Process.Deadlock.Supersequence

/-!
# Supersequence and independent-set instances as copies of one word

## The question

`Supersequence` turns k strings over an alphabet A with prescribed letter counts into
k + |A| distinct lock scripts, and `Reduction` turns a graph and a size k into k
distinct scripts. Is the number of distinct scripts needed? One word suffices, with
k + |A| copies and with k copies.

## What the module owns

* `oneWord succ order x L`: the guarded word (`Guarded.word`) of the supersequence
  scripts, with one more lock for each script.
* `stuck_oneWord_iff`: under a ring successor and an order that lists every script
  once, at least k + |A| threads that all run the one word reach a stuck state iff the
  strings have a common supersequence with the prescribed letter counts.
* `oneWord_length`: the word has 4 |xᵢ| + 8 operations for each string and
  2k + 4 L(a) + 8 for each letter. `card_lock`: there are 3k + 3|A| + 1 locks.
* `exists_one_word`: the packaging for k + |A| ≥ 2. One ring and one order serve every
  instance; the copies are `WF`, `Balanced` and free of re-acquires of a held lock.
* `graphWord G k`: the guarded word of the independent-set scripts of `Reduction`.
  `stuck_graphWord_iff`: for 2 ≤ k, at least k threads that all run it reach a stuck
  state iff the graph has an independent set of size k. `graphWord_length`: without
  loops the word has k (6n + 4m + 2) operations. `card_graphLock`: n + m + 2k locks.
  `graphWord_nested`: the word is `Nested`, so the family lies in the nested class.

## Non-claims

These are model equivalences and size equalities. No complexity class, reduction
time or hardness statement is formalized. The W[1]-hardness reading (, with the
 many-one source for prescribed counts) and the NP-hardness reading of
`stuck_graphWord_iff` are paper consequences outside Lean. The graph word has
n + m + 2k locks, so it gives no bound in the lock count. The supersequence word is
not nested. The thread counts are lower bounds; the theorem for fewer threads is
`Guarded.stuck_copies_iff`. No claim is made about a Rust source program.

The `Process.lean` root does not import this module. The `Minerva.Process.*` glob
builds it, and `module-guard-counts.tsv` enrols it.
-/

namespace Minerva.Process.Deadlock.OneWord

open MinervaOrder.Spine
open Minerva.Process.Deadlock.Locks
open Minerva.Process.Deadlock.Supersequence
open scoped List

variable {k : ℕ} {A : Type} {Θ : Type*}

/-- The one word of an instance: the supersequence scripts, each under its guard. -/
def oneWord (succ : Fin k ⊕ A → Fin k ⊕ A) (order : List (Fin k ⊕ A)) (x : Fin k → List A)
    (L : A → ℕ) : List (Op (Lock k A ⊕ (Fin k ⊕ A))) :=
  Guarded.word (scripts succ x L) order

/-- The lock count of the one word: the supersequence locks and one guard for each
script. -/
theorem card_lock [Fintype A] :
    Fintype.card (Lock k A ⊕ (Fin k ⊕ A)) = 3 * k + 3 * Fintype.card A + 1 := by
  rw [Fintype.card_sum, Supersequence.card_lock]
  simp
  omega

section Main

variable [DecidableEq A] [Fintype A] [Fintype Θ] [DecidableEq Θ]

/-- At least k + |A| copies of the one word reach a stuck state iff the strings have a
common supersequence with the prescribed letter counts. -/
theorem stuck_oneWord_iff [Nonempty (Fin k ⊕ A)] {succ : Fin k ⊕ A → Fin k ⊕ A}
    (hfix : ∀ t, succ t ≠ t) (hcyc : ∀ t t', ∃ n, succ^[n] t = t')
    {order : List (Fin k ⊕ A)} (hnd : order.Nodup) (hall : ∀ t, t ∈ order)
    (hΘ : k + Fintype.card A ≤ Fintype.card Θ) (x : Fin k → List A) (L : A → ℕ) :
    system.closure (Stuck system Final) (root fun _ : Θ => oneWord succ order x L) ↔
      ∃ y : List A, (∀ a, y.count a = L a) ∧ ∀ i, x i <+ y :=
  (Guarded.stuck_copies_iff_of_card_le (scripts_wf succ hfix x L)
    (scripts_balanced succ hfix x L) hnd hall (by simpa using hΘ)).trans
    (stuck_iff_supersequence hfix hcyc x L)

omit [DecidableEq A] in
/-- The length of the one word. -/
theorem oneWord_length (succ : Fin k ⊕ A → Fin k ⊕ A) (x : Fin k → List A) (L : A → ℕ) :
    (oneWord succ Finset.univ.toList x L).length =
      ∑ i, (4 * (x i).length + 8) + ∑ a, (2 * k + 4 * L a + 8) := by
  rw [oneWord, Guarded.word_length, Finset.sum_map_toList, Fintype.sum_sum_type]
  simp [scripts, follower_length, pacer_length]

/-- The reduction to one word, for at least two scripts. The copies are `WF`,
`Balanced` and free of re-acquires of a held lock, and at least k + |A| of them reach
a stuck state exactly when the strings have a common supersequence with the prescribed
letter counts. -/
theorem exists_one_word (h : 2 ≤ k + Fintype.card A) :
    ∃ W : (Fin k → List A) → (A → ℕ) → List (Op (Lock k A ⊕ (Fin k ⊕ A))),
      ∀ (x : Fin k → List A) (L : A → ℕ),
        (W x L).length = ∑ i, (4 * (x i).length + 8) + ∑ a, (2 * k + 4 * L a + 8) ∧
        WF (fun _ : Θ => W x L) ∧ Balanced (fun _ : Θ => W x L) ∧
        Reduction.NoReacquire (fun _ : Θ => W x L) ∧
        (k + Fintype.card A ≤ Fintype.card Θ →
          (system.closure (Stuck system Final) (root fun _ : Θ => W x L) ↔
            ∃ y : List A, (∀ a, y.count a = L a) ∧ ∀ i, x i <+ y)) := by
  obtain ⟨succ, hfix, hcyc⟩ := exists_ring (k := k) (A := A) h
  have hne : Nonempty (Fin k ⊕ A) := by
    rw [← Fintype.card_pos_iff]
    simp
    omega
  refine ⟨oneWord succ Finset.univ.toList, fun x L => ⟨oneWord_length succ x L,
    Guarded.wf_copies (scripts_wf succ hfix x L) (scripts_balanced succ hfix x L) _,
    Guarded.balanced_copies (scripts_balanced succ hfix x L) _,
    Guarded.noReacquire_copies (scripts_noReacquire succ hfix x L)
      (scripts_balanced succ hfix x L) _,
    fun hΘ => stuck_oneWord_iff hfix hcyc (Finset.nodup_toList _)
      (fun t => Finset.mem_toList.mpr (Finset.mem_univ t)) hΘ x L⟩⟩

end Main

/-! ## Independent sets -/

section Graph

variable {G : Reduction.Graph} {k : ℕ}

/-- The one word of a graph and a size: the independent-set scripts, each under its
guard. -/
def graphWord (G : Reduction.Graph) (k : ℕ) [NeZero k] :
    List (Op (Reduction.Lock G.n G.edges.length k ⊕ Fin k)) :=
  Guarded.word (Reduction.scripts G k) (List.finRange k)

/-- The lock count of the graph word: markers, edge locks, ring locks and guards. -/
theorem card_graphLock (n m k : ℕ) :
    Fintype.card (Reduction.Lock n m k ⊕ Fin k) = n + m + 2 * k := by
  rw [Fintype.card_sum, Reduction.locks_card]
  simp
  omega

/-- For 2 ≤ k, at least k copies of the graph word reach a stuck state iff the graph
has an independent set of size k. -/
theorem stuck_graphWord_iff [NeZero k] [Fintype Θ] [DecidableEq Θ] (hk : 2 ≤ k)
    (hΘ : k ≤ Fintype.card Θ) :
    system.closure (Stuck system Final) (root fun _ : Θ => graphWord G k) ↔
      G.HasIndependentSet k :=
  (Guarded.stuck_copies_iff_of_card_le (Reduction.scripts_wf hk) Reduction.scripts_balanced
    (List.nodup_finRange k) (fun i => List.mem_finRange i) (by simpa using hΘ)).trans
    (Reduction.stuck_reachable_iff_independentSet hk)

/-- The graph word releases its held locks in reverse order of acquisition. -/
theorem graphWord_nested [NeZero k] (hk : 2 ≤ k) :
    Reduction.Nested (fun _ : Θ => graphWord G k) :=
  Guarded.nested_copies Reduction.scripts_nested Reduction.scripts_balanced
    (Reduction.scripts_noReacquire hk) _

/-- Without loops, the graph word has k (6n + 4m + 2) operations. -/
theorem graphWord_length [NeZero k] (hG : G.Loopless) :
    (graphWord G k).length = k * (6 * G.n + 4 * G.edges.length + 2) := by
  rw [graphWord, Guarded.word_length, ← Fin.sum_univ_def, Finset.sum_add_distrib,
    Reduction.total_length hG]
  simp
  ring

end Graph

end Minerva.Process.Deadlock.OneWord

/-- info: 'Minerva.Process.Deadlock.OneWord.card_lock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.OneWord.card_lock

/-- info: 'Minerva.Process.Deadlock.OneWord.stuck_oneWord_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.OneWord.stuck_oneWord_iff

/-- info: 'Minerva.Process.Deadlock.OneWord.oneWord_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.OneWord.oneWord_length

/-- info: 'Minerva.Process.Deadlock.OneWord.exists_one_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.OneWord.exists_one_word

/-- info: 'Minerva.Process.Deadlock.OneWord.card_graphLock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.OneWord.card_graphLock

/-- info: 'Minerva.Process.Deadlock.OneWord.stuck_graphWord_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.OneWord.stuck_graphWord_iff

/-- info: 'Minerva.Process.Deadlock.OneWord.graphWord_nested' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.OneWord.graphWord_nested

/-- info: 'Minerva.Process.Deadlock.OneWord.graphWord_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.OneWord.graphWord_length
