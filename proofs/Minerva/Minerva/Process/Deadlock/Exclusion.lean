import Minerva.Process.Deadlock.Grid

/-!
# Exclusion mazes are lock programs

## The question

`Grid` reads a lock program on position vectors: a vector is legal iff the held sets are pairwise
disjoint, so the legal region is cut out by pairs of threads. Is every such pairwise region the
region of a lock program? If a design is stated as "these pairs of positions exclude each other",
do lock words exist whose stuck states are exactly its dead ends?

Yes, when each step changes the position of a thread against one partner only.

## What the module owns

* `Maze`: each thread has a word of partners. Step `s` of thread `i` advances the counter that `i`
  keeps against the partner `(steps i)[s]`. `bad i j p q` excludes the pair of values: thread `i`
  at value `p` against `j`, thread `j` at value `q` against `i`. Exclusion is symmetric, and a
  counter at zero or at its last value excludes nothing.
* `val`, `CEnabled`, `CStep`, `CReach`, `DeadEnd`: the coarse semantics. A step is enabled iff the
  one changed pair is not excluded. A dead end has an unfinished thread and no enabled thread.
* `realize`: one lock per excluded pair (`key`). The block of a step acquires the locks of the new
  value in increasing partner value, then releases the locks of the old value.
* `length_word_le`, `mem_word`: a word has at most two operations per step and partner value,
  and each operation acquires or releases the key of an excluded pair.
* `acqs`, `rels`, `blk`, `pre`, `blk_none`, `blk_of`, `pre_succ`: the block of a step as its
  acquires and its releases, empty past the end of the word, and the prefix of the first blocks.
* `wf_realize`, `balanced_realize`, `noReacquire_realize`, `key_mem_word`: the words are well
  formed, balanced, acquire no lock twice, and each lock names its two threads.
* `gate`, `Commit`, `cReach_commit_cap`, `le_of_commit_pre`, `gReach_pre`: commitment. The
  committed vector of a reached fine vector, capped at any `c` within which every thread stays,
  is reached; at the end of its first `t` blocks, inside the word, a thread has committed at
  least `t` blocks; a reached coarse vector is reached at block boundaries.
* `grid_stuck_iff_deadEnd`, `stuck_iff_deadEnd`: for a finite thread type, a stuck state of the
  lock program is reachable iff the maze reaches a dead end.
* `Maze.restrict`, `cReach_top`, `deadEnd_of_restrict`, `stuck_of_restrict`, `Maze.proj`,
  `cReach_proj`, `cReach_restrict_iff`: the restriction to a set `S` of threads keeps the steps
  between threads of `S`. Every maze reaches its final vector, and a reachable dead end of a
  restriction lifts to one in which every thread outside `S` has finished, so the lock program
  of the maze reaches a stuck state. The projection counts, for each thread of `S`, its steps
  against partners in `S`. It maps reachable vectors to reachable vectors of the restriction,
  and for a finite thread type onto them.

## Proof

A fine position commits the leading blocks whose acquires are complete (`Commit`). A thread at a
committed value holds every lock of that value, so a legal fine vector commits a coarse vector
with no excluded pair, and a fine step commits zero or more enabled coarse steps. The same holds
for the committed vector capped at `c` while each thread stays within its first `c i` blocks: at
the cap a thread stands at a block boundary and holds exactly the locks of that value. Beyond its
committed values a thread holds only leftovers of the previous value, which it is about to
release, or a prefix of the next value. Acquisition is sorted by the partner value, so a blocked
acquire of the next value is held by the partner at its committed value: the coarse step is
disabled. Conversely a coarse run is replayed block by block, and at a dead end each unfinished
thread advances to the acquire that its partner holds.

## Non-claims

A step that changes a thread against two partners at once is not covered: acquired plane by
plane, such a step can hold the locks of one plane while it waits in the other, and the partner
of the first plane then sees a position that the coarse maze has not reached. Finiteness of the
thread type cannot be dropped (see `grid_stuck_iff_deadEnd`). The only size bound is the length
of a word (`length_word_le`); no lock count is stated, but every lock is the key of an excluded
pair in range (`mem_word`). These are model theorems over the script semantics of `Locks`. They
make no claim about a Rust source program or the shipped explorer.

The `Process.lean` root does not import this module. The `Minerva.Process.*` glob builds it.

## Citations

None. The statement arose from Q449 (deadlock reachability for three lock words), 14 November
2026, as the converse of the grid reading; the finiteness premise was found by the proof agent.
-/

namespace Minerva.Process.Deadlock.Exclusion

open MinervaOrder.Spine
open Minerva.Process.Deadlock.Locks
open Minerva.Process.Deadlock

variable {Θ : Type*}

/-- An exclusion maze over a linearly ordered thread type. -/
structure Maze (Θ : Type*) [LinearOrder Θ] where
  /-- The partner of each step of each thread. -/
  steps : Θ → List Θ
  /-- Excluded pairs of counter values. -/
  bad : Θ → Θ → ℕ → ℕ → Prop
  decBad : ∀ i j p q, Decidable (bad i j p q)
  /-- No thread is its own partner. -/
  irrefl : ∀ i, i ∉ steps i
  /-- Exclusion is one relation on the pair. -/
  symm : ∀ i j p q, bad i j p q ↔ bad j i q p
  /-- A counter at zero excludes nothing. -/
  zero_free : ∀ i j q, ¬bad i j 0 q
  /-- A counter at its last value excludes nothing. -/
  last_free : ∀ i j q, ¬bad i j ((steps i).count j) q

attribute [instance] Maze.decBad

section Coarse

variable [LinearOrder Θ] (M : Maze Θ)

/-- The value of the counter of `i` against `j` after `n` steps of `i`. -/
def val (i j : Θ) (n : ℕ) : ℕ :=
  ((M.steps i).take n).count j

/-- Thread `i` can take its next step: the changed pair is not excluded. -/
def CEnabled (k : Θ → ℕ) (i : Θ) : Prop :=
  ∃ j, (M.steps i)[k i]? = some j ∧ ¬M.bad i j (val M i j (k i) + 1) (val M j i (k j))

/-- One enabled thread takes one step. -/
def CStep (k k' : Θ → ℕ) : Prop :=
  ∃ i, CEnabled M k i ∧ k' = Function.update k i (k i + 1)

/-- Reachability from the origin. -/
def CReach (k : Θ → ℕ) : Prop :=
  Relation.ReflTransGen (CStep M) (fun _ => 0) k

/-- An unfinished thread exists and no thread can step. -/
def DeadEnd (k : Θ → ℕ) : Prop :=
  (∃ i, k i < (M.steps i).length) ∧ ∀ i, ¬CEnabled M k i

/-- The lock of the pair `(i at p, j at q)`, named from the smaller thread. -/
def key (i j : Θ) (p q : ℕ) : Θ × Θ × ℕ × ℕ :=
  if i ≤ j then (i, j, p, q) else (j, i, q, p)

/-- The partner values excluded by value `p` of `i` against `j`, in increasing order. -/
def badList (i j : Θ) (p : ℕ) : List ℕ :=
  (List.range ((M.steps j).count i + 1)).filter fun q => M.bad i j p q

/-- The operations of step `s` of thread `i`, whose partner is `j`: acquire the locks of the new
value in increasing partner value, then release the locks of the old value. -/
def block (i j : Θ) (s : ℕ) : List (Op (Θ × Θ × ℕ × ℕ)) :=
  ((badList M i j (val M i j s + 1)).map fun q => Op.acquire (key i j (val M i j s + 1) q)) ++
    (badList M i j (val M i j s)).map fun q => Op.release (key i j (val M i j s) q)

/-- The lock word of thread `i`. -/
def word (i : Θ) : List (Op (Θ × Θ × ℕ × ℕ)) :=
  ((M.steps i).zipIdx.map fun js => block M i js.1 js.2).flatten

/-- The lock program of the maze. -/
def realize : Θ → List (Op (Θ × Θ × ℕ × ℕ)) :=
  fun i => word M i

end Coarse

/-! ## Sizes -/

section Size

variable [LinearOrder Θ] (M : Maze Θ)

/-- A value excludes at most every value of the partner. -/
private theorem length_badList_le (i j : Θ) (p : ℕ) :
    (badList M i j p).length ≤ (M.steps j).count i + 1 :=
  (List.length_filter_le _ _).trans (List.length_range (n := _)).le

/-- A block acquires and releases at most every value of the partner. -/
private theorem length_block_le (i j : Θ) (s : ℕ) :
    (block M i j s).length ≤ 2 * ((M.steps j).count i + 1) := by
  unfold block
  rw [List.length_append, List.length_map, List.length_map]
  have h1 := length_badList_le M i j (val M i j s + 1)
  have h2 := length_badList_le M i j (val M i j s)
  omega

/-- A word has one block per step, of at most two operations per value of the partner. -/
theorem length_word_le {i : Θ} {B : ℕ} (hB : ∀ j, (M.steps j).count i ≤ B) :
    (word M i).length ≤ (M.steps i).length * (2 * (B + 1)) := by
  unfold word
  rw [List.length_flatten, List.map_map]
  have h := List.sum_le_card_nsmul
    ((M.steps i).zipIdx.map (List.length ∘ fun js => block M i js.1 js.2)) (2 * (B + 1)) ?_
  · simpa using h
  · intro x hx
    obtain ⟨js, -, rfl⟩ := List.mem_map.1 hx
    have := hB js.1
    exact (length_block_le M i js.1 js.2).trans (by omega)

/-- Every operation of a word acquires or releases the key of an excluded pair. -/
theorem mem_word {i : Θ} {o : Op (Θ × Θ × ℕ × ℕ)} (h : o ∈ word M i) :
    ∃ j p q, M.bad i j p q ∧ (o = .acquire (key i j p q) ∨ o = .release (key i j p q)) := by
  unfold word at h
  obtain ⟨b, hb, ho⟩ := List.mem_flatten.1 h
  obtain ⟨js, -, rfl⟩ := List.mem_map.1 hb
  unfold block at ho
  rcases List.mem_append.1 ho with ho | ho <;> obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ho <;>
    have hq' := (List.mem_filter.1 hq).2 <;> simp only [decide_eq_true_eq] at hq'
  · exact ⟨js.1, _, q, hq', Or.inl rfl⟩
  · exact ⟨js.1, _, q, hq', Or.inr rfl⟩

end Size

/-! ## Keys -/

section Keys

variable [LinearOrder Θ]

/-- `key i` is injective in the partner and the two values. -/
private theorem key_inj {i j j' : Θ} {a b a' b' : ℕ} (h : key i j a b = key i j' a' b') :
    j = j' ∧ a = a' ∧ b = b' := by
  unfold key at h
  split_ifs at h with h1 h2 h2 <;> simp only [Prod.mk.injEq] at h <;>
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  · exact ⟨h₂, h₃, h₄⟩
  · exact absurd (le_of_eq h₁) h2
  · exact absurd (le_of_eq h₁.symm) h1
  · exact ⟨h₁, h₄, h₃⟩

/-- The two names of a key. -/
private theorem key_swap {i j : Θ} (a b : ℕ) (hij : i ≠ j) : key i j a b = key j i b a := by
  unfold key
  split_ifs with h1 h2 h2
  · exact absurd (le_antisymm h1 h2) hij
  · rfl
  · rfl
  · exact absurd (le_total i j) (by simp [h1, h2])

/-- A key of `m` that is a key of another thread `i` names `i` as the partner of `m`. -/
private theorem key_cross {m i j j' : Θ} {a b c d : ℕ} (h : key m j' a b = key i j c d)
    (hm : m ≠ i) : m = j ∧ j' = i ∧ a = d ∧ b = c := by
  unfold key at h
  split_ifs at h with h1 h2 h2 <;> simp only [Prod.mk.injEq] at h <;>
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  · exact absurd h₁ hm
  · exact ⟨h₁, h₂, h₃, h₄⟩
  · exact ⟨h₂, h₁, h₄, h₃⟩
  · exact absurd h₂ hm

/-- A key names its thread. -/
private theorem key_names (i j : Θ) (a b : ℕ) :
    (key i j a b).1 = i ∨ (key i j a b).2.1 = i := by
  unfold key
  split_ifs <;> simp

end Keys

/-! ## Blocks and held sets -/

section Blocks

variable [LinearOrder Θ] (M : Maze Θ)

/-- The locks that step `s` of thread `i` acquires; none past the end of the word. -/
def acqs (i : Θ) (s : ℕ) : List (Θ × Θ × ℕ × ℕ) :=
  match (M.steps i)[s]? with
  | some j => (badList M i j (val M i j s + 1)).map (key i j (val M i j s + 1))
  | none => []

/-- The locks that step `s` of thread `i` releases; none past the end of the word. -/
def rels (i : Θ) (s : ℕ) : List (Θ × Θ × ℕ × ℕ) :=
  match (M.steps i)[s]? with
  | some j => (badList M i j (val M i j s)).map (key i j (val M i j s))
  | none => []

/-- Block `s` of thread `i`, empty past the end of the word. -/
def blk (i : Θ) (s : ℕ) : List (Op (Θ × Θ × ℕ × ℕ)) :=
  (acqs M i s).map Op.acquire ++ (rels M i s).map Op.release

/-- The first `s` blocks of thread `i`. -/
def pre (i : Θ) (s : ℕ) : List (Op (Θ × Θ × ℕ × ℕ)) :=
  ((List.range s).map (blk M i)).flatten

variable {M}

/-- The acquires of a step inside the word. -/
private theorem acqs_of {i j : Θ} {s : ℕ} (hj : (M.steps i)[s]? = some j) :
    acqs M i s = (badList M i j (val M i j s + 1)).map (key i j (val M i j s + 1)) := by
  simp [acqs, hj]

/-- The releases of a step inside the word. -/
private theorem rels_of {i j : Θ} {s : ℕ} (hj : (M.steps i)[s]? = some j) :
    rels M i s = (badList M i j (val M i j s)).map (key i j (val M i j s)) := by
  simp [rels, hj]

/-- Past the end of the word a block acquires nothing. -/
private theorem acqs_none {i : Θ} {s : ℕ} (h : (M.steps i).length ≤ s) : acqs M i s = [] := by
  simp [acqs, List.getElem?_eq_none h]

/-- Past the end of the word a block releases nothing. -/
private theorem rels_none {i : Θ} {s : ℕ} (h : (M.steps i).length ≤ s) : rels M i s = [] := by
  simp [rels, List.getElem?_eq_none h]

/-- Past the end of the word a block is empty. -/
theorem blk_none {i : Θ} {s : ℕ} (h : (M.steps i).length ≤ s) : blk M i s = [] := by
  simp [blk, acqs_none h, rels_none h]

/-- Inside the word, `blk` is the `block` of the step. -/
theorem blk_of {i j : Θ} {s : ℕ} (hj : (M.steps i)[s]? = some j) :
    blk M i s = block M i j s := by
  simp [blk, block, acqs_of hj, rels_of hj, List.map_map, Function.comp_def]

/-- A block is its acquires followed by its releases. -/
private theorem length_blk (i : Θ) (s : ℕ) :
    (blk M i s).length = (acqs M i s).length + (rels M i s).length := by
  simp [blk]

/-- The prefix of one more block. -/
theorem pre_succ (i : Θ) (s : ℕ) : pre M i (s + 1) = pre M i s ++ blk M i s := by
  simp [pre, List.range_succ]

/-- The word is the prefix of all its blocks. -/
private theorem word_eq (i : Θ) : word M i = pre M i (M.steps i).length := by
  unfold word pre
  congr 1
  refine List.ext_getElem (by simp) fun s h1 _ => ?_
  have hs : s < (M.steps i).length := by simpa using h1
  simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_range, zero_add]
  rw [blk_of (List.getElem?_eq_getElem hs)]

/-- A shorter prefix of blocks is a prefix of a longer one. -/
private theorem pre_prefix (i : Θ) {s t : ℕ} (h : s ≤ t) :
    ∃ u, pre M i t = pre M i s ++ u := by
  induction t, h using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ t _ ih =>
    obtain ⟨u, hu⟩ := ih
    exact ⟨u ++ blk M i t, by rw [pre_succ, hu, List.append_assoc]⟩

/-- Past the end of the word the prefix of blocks is the whole word. -/
private theorem pre_stable (i : Θ) {s : ℕ} (h : (M.steps i).length ≤ s) :
    pre M i s = word M i := by
  induction s, h using Nat.le_induction with
  | base => exact (word_eq i).symm
  | succ s hs ih => rw [pre_succ, ih, blk_none hs, List.append_nil]

/-- The word splits before and after every block. -/
private theorem word_split (i : Θ) (s : ℕ) : ∃ u, word M i = pre M i s ++ blk M i s ++ u := by
  obtain ⟨u, hu⟩ := pre_prefix (M := M) i (le_max_left (s + 1) (M.steps i).length)
  rw [pre_stable i (le_max_right _ _), pre_succ] at hu
  exact ⟨u, hu⟩

/-- A prefix of the word that ends inside block `s`. -/
private theorem take_word (i : Θ) {s r : ℕ} (hr : r ≤ (blk M i s).length) :
    (word M i).take ((pre M i s).length + r) = pre M i s ++ (blk M i s).take r := by
  obtain ⟨u, hu⟩ := word_split (M := M) i s
  rw [hu, List.append_assoc, List.take_append, List.take_of_length_le (by omega),
    List.take_append, Nat.add_sub_cancel_left, Nat.sub_eq_zero_of_le hr, List.take_zero,
    List.append_nil]

/-- The operation at offset `r` of block `s`. -/
private theorem getElem_word (i : Θ) {s r : ℕ} (hr : r < (blk M i s).length) :
    (realize M i)[(pre M i s).length + r]? = (blk M i s)[r]? := by
  obtain ⟨u, hu⟩ := word_split (M := M) i s
  rw [realize, hu, List.append_assoc, List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left, List.getElem?_append_left hr]

/-- A prefix of blocks is no longer than the word. -/
private theorem length_pre_le (i : Θ) (s : ℕ) : (pre M i s).length ≤ (realize M i).length := by
  obtain ⟨u, hu⟩ := word_split (M := M) i s
  rw [realize, hu]
  simp only [List.length_append]
  omega

/-- Recording acquires adds their locks. -/
private theorem foldl_acquire {L : Type*} [DecidableEq L] (H : Finset L) (xs : List L) :
    (xs.map Op.acquire).foldl record H = H ∪ xs.toFinset := by
  induction xs generalizing H with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.foldl_cons, ih, List.toFinset_cons, Finset.union_insert]
    exact Finset.insert_union _ _ _

/-- Recording releases removes their locks. -/
private theorem foldl_release {L : Type*} [DecidableEq L] (H : Finset L) (xs : List L) :
    (xs.map Op.release).foldl record H = H \ xs.toFinset := by
  induction xs generalizing H with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.foldl_cons, ih, List.toFinset_cons, Finset.sdiff_insert]
    exact Finset.erase_sdiff_comm _ _ _

/-- The held set after one more block: its acquires added, then its releases removed. -/
private theorem held_pre_succ (i : Θ) (s : ℕ) :
    held (pre M i (s + 1)) =
      (held (pre M i s) ∪ (acqs M i s).toFinset) \ (rels M i s).toFinset := by
  rw [pre_succ, held, List.foldl_append, blk, List.foldl_append, foldl_acquire, foldl_release]
  rfl

/-- The held set inside the acquire part of a block. -/
private theorem H_acq (i : Θ) {s r : ℕ} (hr : r ≤ (acqs M i s).length) :
    Grid.H (realize M) i ((pre M i s).length + r) =
      held (pre M i s) ∪ ((acqs M i s).take r).toFinset := by
  have hb : r ≤ (blk M i s).length := by rw [length_blk]; omega
  rw [Grid.H, realize, take_word i hb, held, List.foldl_append, blk, List.take_append,
    List.length_map, Nat.sub_eq_zero_of_le hr, List.take_zero, List.append_nil, ← List.map_take,
    foldl_acquire]
  rfl

/-- The held set inside the release part of a block. -/
private theorem H_rel (i : Θ) {s r : ℕ} (hr : r ≤ (rels M i s).length) :
    Grid.H (realize M) i ((pre M i s).length + (acqs M i s).length + r) =
      (held (pre M i s) ∪ (acqs M i s).toFinset) \ ((rels M i s).take r).toFinset := by
  have hb : (acqs M i s).length + r ≤ (blk M i s).length := by rw [length_blk]; omega
  rw [Nat.add_assoc, Grid.H, realize, take_word i hb, held, List.foldl_append, blk,
    List.take_append, List.length_map, List.take_of_length_le (by simp), Nat.add_sub_cancel_left,
    List.foldl_append, ← List.map_take, foldl_acquire, foldl_release]
  rfl

/-- The operation at offset `r` of the acquire part of block `s`. -/
private theorem get_acq (i : Θ) {s r : ℕ} (hr : r < (acqs M i s).length) :
    (realize M i)[(pre M i s).length + r]? = some (.acquire (acqs M i s)[r]) := by
  have hb : r < (blk M i s).length := by rw [length_blk]; omega
  rw [getElem_word i hb, blk, List.getElem?_append_left (by simpa using hr)]
  simp

/-- The operation at offset `r` of the release part of block `s`. -/
private theorem get_rel (i : Θ) {s r : ℕ} (hr : r < (rels M i s).length) :
    (realize M i)[(pre M i s).length + (acqs M i s).length + r]? =
      some (.release (rels M i s)[r]) := by
  have hb : (acqs M i s).length + r < (blk M i s).length := by rw [length_blk]; omega
  rw [Nat.add_assoc, getElem_word i hb, blk, List.getElem?_append_right (by simp)]
  simp

/-! ### Counter values and bad lists -/

/-- A step against `j` raises the counter against `j` by one. -/
private theorem val_succ_self {i j : Θ} {s : ℕ} (hj : (M.steps i)[s]? = some j) :
    val M i j (s + 1) = val M i j s + 1 := by
  simp [val, List.take_add_one, hj, List.count_append]

/-- A step against `j` leaves the counter against any other partner unchanged. -/
private theorem val_succ_ne {i j j' : Θ} {s : ℕ} (hj : (M.steps i)[s]? = some j)
    (hne : j' ≠ j) : val M i j' (s + 1) = val M i j' s := by
  simp [val, List.take_add_one, hj, List.count_append, Ne.symm hne]

/-- Past the end of the word no counter changes. -/
private theorem val_succ_none {i j : Θ} {s : ℕ} (h : (M.steps i)[s]? = none) :
    val M i j (s + 1) = val M i j s := by
  simp [val, List.take_add_one, h]

/-- Every counter starts at zero. -/
private theorem val_zero (i j : Θ) : val M i j 0 = 0 := by
  simp [val]

/-- A counter never exceeds its last value. -/
private theorem val_le (i j : Θ) (s : ℕ) : val M i j s ≤ (M.steps i).count j :=
  List.Sublist.count_le _ (List.take_sublist _ _)

/-- At the end of the word every counter is at its last value. -/
private theorem val_length (i j : Θ) : val M i j (M.steps i).length = (M.steps i).count j := by
  simp [val]

/-- The members of `badList`: excluded partner values up to the partner's last value. -/
private theorem mem_badList {i j : Θ} {p q : ℕ} :
    q ∈ badList M i j p ↔ q ≤ (M.steps j).count i ∧ M.bad i j p q := by
  simp [badList]

/-- `badList` is strictly increasing. -/
private theorem badList_sorted (i j : Θ) (p : ℕ) : (badList M i j p).Pairwise (· < ·) :=
  List.pairwise_lt_range.sublist List.filter_sublist

/-- `badList` has no repeated value. -/
private theorem badList_nodup (i j : Θ) (p : ℕ) : (badList M i j p).Nodup :=
  (badList_sorted i j p).imp ne_of_lt

/-- Value zero excludes nothing. -/
private theorem badList_zero (i j : Θ) : badList M i j 0 = [] :=
  List.filter_eq_nil_iff.mpr fun q _ => by simpa using M.zero_free i j q

/-- The last value excludes nothing. -/
private theorem badList_last (i j : Θ) : badList M i j ((M.steps i).count j) = [] :=
  List.filter_eq_nil_iff.mpr fun q _ => by simpa using M.last_free i j q

/-- The clean held set after `s` blocks: every lock of the current value against each partner. -/
private theorem mem_held_pre {i : Θ} {s : ℕ} {l : Θ × Θ × ℕ × ℕ} :
    l ∈ held (pre M i s) ↔
      ∃ j, ∃ q ∈ badList M i j (val M i j s), l = key i j (val M i j s) q := by
  induction s with
  | zero => simp [pre, held, val_zero, badList_zero]
  | succ s ih =>
    rw [held_pre_succ, Finset.mem_sdiff, Finset.mem_union, ih, List.mem_toFinset,
      List.mem_toFinset]
    cases hs : (M.steps i)[s]? with
    | none =>
      simp [acqs, rels, hs, val_succ_none hs]
    | some j₀ =>
      rw [acqs_of hs, rels_of hs]
      constructor
      · rintro ⟨⟨j, q, hq, rfl⟩ | hl, hn⟩
        · by_cases hj : j = j₀
          · subst hj
            exact absurd (List.mem_map.mpr ⟨q, hq, rfl⟩) hn
          · exact ⟨j, q, by rwa [val_succ_ne hs hj], by rw [val_succ_ne hs hj]⟩
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hl
          exact ⟨j₀, q, by rwa [val_succ_self hs], by rw [val_succ_self hs]⟩
      · rintro ⟨j, q, hq, rfl⟩
        by_cases hj : j = j₀
        · subst hj
          rw [val_succ_self hs] at hq ⊢
          refine ⟨Or.inr (List.mem_map.mpr ⟨q, hq, rfl⟩), fun hm => ?_⟩
          obtain ⟨q', -, h⟩ := List.mem_map.mp hm
          have := (key_inj h).2.1
          omega
        · rw [val_succ_ne hs hj] at hq ⊢
          refine ⟨Or.inl ⟨j, q, hq, rfl⟩, fun hm => ?_⟩
          obtain ⟨q', -, h⟩ := List.mem_map.mp hm
          exact hj (key_inj h).1.symm

/-- A block releases only locks held before it. -/
private theorem rels_sub_held (i : Θ) (s : ℕ) :
    ∀ x ∈ rels M i s, x ∈ held (pre M i s) := by
  intro x hx
  cases hs : (M.steps i)[s]? with
  | none => simp [rels, hs] at hx
  | some j =>
    rw [rels_of hs] at hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
    exact mem_held_pre.mpr ⟨j, q, hq, rfl⟩

/-- A block acquires no lock held before it. -/
private theorem acqs_disjoint_held (i : Θ) (s : ℕ) :
    ∀ x ∈ acqs M i s, x ∉ held (pre M i s) := by
  intro x hx hh
  cases hs : (M.steps i)[s]? with
  | none => simp [acqs, hs] at hx
  | some j =>
    rw [acqs_of hs] at hx
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j', q', -, h⟩ := mem_held_pre.mp hh
    obtain ⟨rfl, h1, -⟩ := key_inj h
    omega

/-- A block acquires each of its locks once. -/
private theorem acqs_nodup (i : Θ) (s : ℕ) : (acqs M i s).Nodup := by
  cases hs : (M.steps i)[s]? with
  | none => simp [acqs, hs]
  | some j =>
    rw [acqs_of hs]
    exact (badList_nodup i j _).map fun a b h => (key_inj h).2.2

/-- A block releases each of its locks once. -/
private theorem rels_nodup (i : Θ) (s : ℕ) : (rels M i s).Nodup := by
  cases hs : (M.steps i)[s]? with
  | none => simp [rels, hs]
  | some j =>
    rw [rels_of hs]
    exact (badList_nodup i j _).map fun a b h => (key_inj h).2.2

/-- Every lock in the word of `i` is a key of `i`. -/
private theorem names_word {i : Θ} {l : Θ × Θ × ℕ × ℕ}
    (h : Op.acquire l ∈ realize M i ∨ Op.release l ∈ realize M i) :
    ∃ j a b, l = key i j a b := by
  rcases h with h | h <;> obtain ⟨j, a, b, -, ho | ho⟩ := mem_word M h <;> cases ho <;>
    exact ⟨j, a, b, rfl⟩

/-- A held lock was acquired by the prefix. -/
private theorem mem_foldl_record {L : Type*} [DecidableEq L] {u : List (Op L)} {H : Finset L}
    {l : L} (h : l ∈ u.foldl record H) : l ∈ H ∨ Op.acquire l ∈ u := by
  induction u generalizing H with
  | nil => exact Or.inl h
  | cons op u ih =>
    rcases ih h with h | h
    · cases op with
      | acquire m =>
        rcases Finset.mem_insert.mp h with rfl | h
        · exact Or.inr List.mem_cons_self
        · exact Or.inl h
      | release m => exact Or.inl (Finset.mem_of_mem_erase h)
    · exact Or.inr (List.mem_cons_of_mem _ h)

/-- Every lock held by `i` is a key of `i`. -/
private theorem names_H {i : Θ} {x : ℕ} {l : Θ × Θ × ℕ × ℕ}
    (h : l ∈ Grid.H (realize M) i x) : ∃ j a b, l = key i j a b := by
  rcases mem_foldl_record h with h | h
  · simp at h
  · exact names_word (Or.inl (List.mem_of_mem_take h))

end Blocks

/-! ## Checks along a word -/

section Along

variable {L : Type*} [DecidableEq L]

/-- A check along a concatenation is a check along each part, the second from the held set
that the first leaves. -/
private theorem along_append (ok : Finset L → Op L → Prop) (H : Finset L) (u v : List (Op L)) :
    Along ok H (u ++ v) ↔ Along ok H u ∧ Along ok (u.foldl record H) v := by
  induction u generalizing H with
  | nil => simp [Along]
  | cons op u ih => simp only [List.cons_append, Along, ih, List.foldl_cons, and_assoc]

/-- Acquires pass the release check. -/
private theorem along_release_acq (H : Finset L) (xs : List L) :
    Along releaseOk H (xs.map Op.acquire) := by
  induction xs generalizing H with
  | nil => trivial
  | cons x xs ih => exact ⟨trivial, ih _⟩

/-- Releases of distinct held locks pass the release check. -/
private theorem along_release_rel {H : Finset L} {xs : List L} (hn : xs.Nodup)
    (hs : ∀ x ∈ xs, x ∈ H) : Along releaseOk H (xs.map Op.release) := by
  induction xs generalizing H with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨hx, hn⟩ := List.nodup_cons.mp hn
    refine ⟨hs x List.mem_cons_self, ih hn fun y hy => ?_⟩
    exact Finset.mem_erase.mpr ⟨fun h => hx (h ▸ hy), hs y (List.mem_cons_of_mem _ hy)⟩

/-- Acquires of distinct locks outside the held set pass the freshness check. -/
private theorem along_fresh_acq {H : Finset L} {xs : List L} (hn : xs.Nodup)
    (hs : ∀ x ∈ xs, x ∉ H) : Along Grid.freshOk H (xs.map Op.acquire) := by
  induction xs generalizing H with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨hx, hn⟩ := List.nodup_cons.mp hn
    refine ⟨hs x List.mem_cons_self, ih hn fun y hy hm => ?_⟩
    rcases Finset.mem_insert.mp hm with rfl | hm
    · exact hx hy
    · exact hs y (List.mem_cons_of_mem _ hy) hm

/-- Releases pass the freshness check. -/
private theorem along_fresh_rel (H : Finset L) (xs : List L) :
    Along Grid.freshOk H (xs.map Op.release) := by
  induction xs generalizing H with
  | nil => trivial
  | cons x xs ih => exact ⟨trivial, ih _⟩

end Along

section Targets

variable [LinearOrder Θ] (M : Maze Θ)

/-- The realization releases only held locks. -/
theorem wf_realize : WF (realize M) := by
  rw [wf_iff]
  intro i
  rw [realize, word_eq]
  suffices h : ∀ s, Along releaseOk ∅ (pre M i s) from h _
  intro s
  induction s with
  | zero => simp [pre, Along]
  | succ s ih =>
    rw [pre_succ, along_append, blk, along_append, foldl_acquire]
    exact ⟨ih, along_release_acq _ _, along_release_rel (rels_nodup i s) fun x hx =>
      Finset.mem_union_left _ (rels_sub_held i s x hx)⟩

/-- The realization ends with no lock held. -/
theorem balanced_realize : Balanced (realize M) := by
  intro i
  rw [realize, word_eq, Finset.eq_empty_iff_forall_notMem]
  intro l hl
  obtain ⟨j, q, hq, -⟩ := mem_held_pre.mp hl
  rw [val_length, badList_last] at hq
  simp at hq

/-- The realization never acquires a lock twice. -/
theorem noReacquire_realize : Reduction.NoReacquire (realize M) := by
  rw [Grid.noReacquire_iff]
  intro i
  rw [realize, word_eq]
  suffices h : ∀ s, Along Grid.freshOk ∅ (pre M i s) from h _
  intro s
  induction s with
  | zero => simp [pre, Along]
  | succ s ih =>
    rw [pre_succ, along_append, blk, along_append]
    exact ⟨ih, along_fresh_acq (acqs_nodup i s) (acqs_disjoint_held i s), along_fresh_rel _ _⟩

/-! ## The committed coarse vector -/

/-- The position after the acquires of block `t`. -/
def gate (i : Θ) (t : ℕ) : ℕ :=
  (pre M i t).length + (acqs M i t).length

/-- At position `x` of thread `i` the first `m` blocks are committed: their acquires are done,
and those of the next block are not. -/
def Commit (i : Θ) (x m : ℕ) : Prop :=
  m ≤ (M.steps i).length ∧ (∀ t < m, gate M i t ≤ x) ∧
    (m < (M.steps i).length → x < gate M i m)

variable {M}

/-- The prefix through block `t` ends after the gate of `t` and the releases of `t`. -/
private theorem length_pre_succ (i : Θ) (t : ℕ) :
    (pre M i (t + 1)).length = gate M i t + (rels M i t).length := by
  rw [pre_succ, List.length_append, length_blk, gate]
  omega

/-- Gates increase with the block. -/
private theorem gate_mono (i : Θ) {t t' : ℕ} (h : t ≤ t') : gate M i t ≤ gate M i t' := by
  induction t', h using Nat.le_induction with
  | base => exact le_rfl
  | succ t' _ ih =>
    have h1 := length_pre_succ (M := M) i t'
    have h2 : gate M i (t' + 1) = (pre M i (t' + 1)).length + (acqs M i (t' + 1)).length := rfl
    omega

/-- Every position commits some number of blocks. -/
private theorem commit_exists (i : Θ) (x : ℕ) : ∃ m, Commit M i x m := by
  classical
  have hex : ∃ m, (M.steps i).length ≤ m ∨ x < gate M i m := ⟨_, Or.inl le_rfl⟩
  refine ⟨Nat.find hex, Nat.find_min' hex (Or.inl le_rfl), fun t ht => ?_, fun h => ?_⟩
  · have := Nat.find_min hex ht
    exact not_lt.mp fun h => this (Or.inr h)
  · exact (Nat.find_spec hex).resolve_left (by omega)

/-- One more operation commits no fewer blocks. -/
private theorem commit_le {i : Θ} {x m m' : ℕ} (h : Commit M i x m)
    (h' : Commit M i (x + 1) m') : m ≤ m' := by
  refine le_of_not_gt fun hlt => ?_
  have h1 := h.2.1 m' hlt
  have h2 := h'.2.2 (by have := h.1; omega)
  omega

/-- A block that one more operation commits is inside the word and has its gate at the new
position. -/
private theorem commit_gate {i : Θ} {x m m' b : ℕ} (h : Commit M i x m)
    (h' : Commit M i (x + 1) m') (hb : m ≤ b) (hb' : b < m') :
    b < (M.steps i).length ∧ gate M i b = x + 1 := by
  have hn : b < (M.steps i).length := by have := h'.1; omega
  refine ⟨hn, le_antisymm (h'.2.1 b hb') ?_⟩
  have h1 := h.2.2 (by omega)
  have h2 := gate_mono (M := M) i hb
  omega

/-- At a block boundary the held set of the grid is the held set of the prefix. -/
private theorem H_pre (i : Θ) (s : ℕ) :
    Grid.H (realize M) i (pre M i s).length = held (pre M i s) := by
  simpa using H_acq (M := M) i (s := s) (Nat.zero_le _)

/-- The acquire at offset `r` of block `s`, named by the `r`-th excluded partner value. -/
private theorem get_acq_of {i j : Θ} {s r : ℕ} (hj : (M.steps i)[s]? = some j)
    (hr : r < (badList M i j (val M i j s + 1)).length) :
    (realize M i)[(pre M i s).length + r]? =
      some (.acquire (key i j (val M i j s + 1) (badList M i j (val M i j s + 1))[r])) := by
  have hr' : r < (acqs M i s).length := by rw [acqs_of hj, List.length_map]; exact hr
  rw [get_acq i hr']
  simp [acqs_of hj]

/-- The lock at offset `r` of the acquires of block `s`, named by the `r`-th excluded partner
value. -/
private theorem acqs_getElem {i j : Θ} {s r : ℕ} (hj : (M.steps i)[s]? = some j)
    (hr : r < (acqs M i s).length) :
    ∃ hr' : r < (badList M i j (val M i j s + 1)).length,
      (acqs M i s)[r] = key i j (val M i j s + 1) (badList M i j (val M i j s + 1))[r] := by
  have hr' : r < (badList M i j (val M i j s + 1)).length := by
    rw [acqs_of hj, List.length_map] at hr
    exact hr
  exact ⟨hr', by simp [acqs_of hj]⟩

/-- A thread at a release is enabled. -/
private theorem enabled_of_release {f : Θ → ℕ} {i : Θ} {l : Θ × Θ × ℕ × ℕ}
    (h : (realize M i)[f i]? = some (.release l)) : Grid.Enabled (realize M) f i := by
  simp only [Grid.Enabled, h]
  exact wf_realize M i _ l _ (by rw [← Grid.drop_of_getElem? h, List.take_append_drop])

/-- A thread at an acquire does not hold the lock. -/
private theorem not_mem_of_acquire {i : Θ} {x : ℕ} {l : Θ × Θ × ℕ × ℕ}
    (h : (realize M i)[x]? = some (.acquire l)) : l ∉ Grid.H (realize M) i x :=
  noReacquire_realize M i _ l _ (by rw [← Grid.drop_of_getElem? h, List.take_append_drop])

/-- No thread steps against itself. -/
private theorem ne_of_step {i j : Θ} {s : ℕ} (hj : (M.steps i)[s]? = some j) : i ≠ j :=
  fun h => M.irrefl i (by subst h; exact List.mem_of_getElem? hj)

/-- At a committed position, the thread holds every lock of its committed values. -/
private theorem held_sub_H {i : Θ} {x m : ℕ} (hc : Commit M i x m)
    (hx : x ≤ (realize M i).length) : held (pre M i m) ⊆ Grid.H (realize M) i x := by
  intro l hl
  by_cases hlt : x < (pre M i m).length
  · obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := by
      cases m with
      | zero => simp [pre] at hlt
      | succ t => exact ⟨t, rfl⟩
    have hg := hc.2.1 t (Nat.lt_succ_self t)
    rw [length_pre_succ] at hlt
    have hr : x - gate M i t ≤ (rels M i t).length := by omega
    have hx' : x = (pre M i t).length + (acqs M i t).length + (x - gate M i t) := by
      unfold gate at hg ⊢
      omega
    rw [held_pre_succ, Finset.mem_sdiff] at hl
    rw [hx', H_rel i hr, Finset.mem_sdiff]
    exact ⟨hl.1, fun h => hl.2 (List.mem_toFinset.mpr
      (List.mem_of_mem_take (List.mem_toFinset.mp h)))⟩
  · have hr : x - (pre M i m).length ≤ (acqs M i m).length := by
      by_cases hm : m < (M.steps i).length
      · have := hc.2.2 hm
        unfold gate at this
        omega
      · rw [pre_stable i (by omega)]
        rw [realize] at hx
        omega
    have hx' : x = (pre M i m).length + (x - (pre M i m).length) := by omega
    rw [hx', H_acq i hr]
    exact Finset.mem_union_left _ hl

/-- A thread that is not enabled sits in the acquire part of its first uncommitted block. -/
private theorem acq_pos {f : Θ → ℕ} {i : Θ} {m : ℕ} (hc : Commit M i (f i) m)
    (hx : f i ≤ (realize M i).length) (hne : ¬Grid.Enabled (realize M) f i) :
    ∃ r, f i = (pre M i m).length + r ∧ r ≤ (acqs M i m).length ∧
      (m < (M.steps i).length → r < (acqs M i m).length) := by
  by_cases hlt : f i < (pre M i m).length
  · exfalso
    obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := by
      cases m with
      | zero => simp [pre] at hlt
      | succ t => exact ⟨t, rfl⟩
    have hg := hc.2.1 t (Nat.lt_succ_self t)
    rw [length_pre_succ] at hlt
    have hr : f i - gate M i t < (rels M i t).length := by omega
    have hx' : f i = (pre M i t).length + (acqs M i t).length + (f i - gate M i t) := by
      unfold gate at hg ⊢
      omega
    have := get_rel i hr
    rw [← hx'] at this
    exact hne (enabled_of_release this)
  · refine ⟨f i - (pre M i m).length, by omega, ?_, fun hm => ?_⟩
    · by_cases hm : m < (M.steps i).length
      · have := hc.2.2 hm
        unfold gate at this
        omega
      · rw [pre_stable i (by omega)]
        rw [realize] at hx
        omega
    · have := hc.2.2 hm
      unfold gate at this
      omega

/-- A step whose changed pair is not excluded is a coarse step. -/
private theorem cStep_update {k : Θ → ℕ} {i j : Θ} {b : ℕ} (hj : (M.steps i)[b]? = some j)
    (hbad : ¬M.bad i j (val M i j b + 1) (val M j i (k j))) :
    CStep M (Function.update k i b) (Function.update k i (b + 1)) := by
  refine ⟨i, ⟨j, ?_, ?_⟩, ?_⟩
  · rwa [Function.update_self]
  · rwa [Function.update_self, Function.update_of_ne (ne_of_step hj).symm]
  · rw [Function.update_self, Function.update_idem]

/-- An enabled thread makes a grid step. -/
private theorem gStep_update {k : Θ → ℕ} {i : Θ} {x : ℕ}
    (h : Grid.Enabled (realize M) (Function.update k i x) i) :
    Grid.Step (realize M) (Function.update k i x) (Function.update k i (x + 1)) :=
  ⟨i, h, by rw [Function.update_self, Function.update_idem]⟩

/-- Advancing one coordinate step by step. -/
private theorem rtg_update {R : (Θ → ℕ) → (Θ → ℕ) → Prop} {a k : Θ → ℕ} {i : Θ}
    {c : ℕ} (hk : Relation.ReflTransGen R a k) (hc : k i ≤ c)
    (hstep : ∀ x, k i ≤ x → x < c →
      R (Function.update k i x) (Function.update k i (x + 1))) :
    Relation.ReflTransGen R a (Function.update k i c) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hc
  induction d with
  | zero => simpa using hk
  | succ d ih =>
    exact (ih (by omega) fun x h1 h2 => hstep x h1 (by omega)).tail
      (hstep _ (by omega) (by omega))

/-- A step whose block acquires nothing is enabled. -/
private theorem nil_bad {i j : Θ} {b c : ℕ} (hj : (M.steps i)[b]? = some j) (h : acqs M i b = [])
    (hc : c ≤ (M.steps j).count i) : ¬M.bad i j (val M i j b + 1) c := by
  intro hbad
  rw [acqs_of hj, List.map_eq_nil_iff] at h
  have := mem_badList.mpr ⟨hc, hbad⟩
  rw [h] at this
  simp at this

/-- Within its first `c` blocks, a thread holds every lock of its committed values capped at
`c`. -/
private theorem held_sub_H_cap {i : Θ} {x m c : ℕ} (hc : Commit M i x m)
    (hx : x ≤ (pre M i c).length) : held (pre M i (min m c)) ⊆ Grid.H (realize M) i x := by
  by_cases hmc : m ≤ c
  · rw [min_eq_left hmc]
    exact held_sub_H hc (hx.trans (length_pre_le i c))
  · have h1 := hc.2.1 c (by omega)
    have hx' : x = (pre M i c).length := by
      unfold gate at h1
      omega
    rw [min_eq_right (by omega), hx', H_pre]

/-- Fine to coarse, capped: while each thread stays within its first `c` blocks, the committed
vector capped at `c` is reached. -/
theorem cReach_commit_cap [Finite Θ] (c : Θ → ℕ) {f : Θ → ℕ}
    (hf : Grid.GReach (realize M) f) (hfc : ∀ i, f i ≤ (pre M i (c i)).length) :
    ∃ κ, CReach M κ ∧ ∀ i, ∃ m, Commit M i (f i) m ∧ κ i = min m (c i) := by
  induction hf with
  | refl =>
    choose κ hκ using fun i => commit_exists (M := M) i 0
    refine ⟨fun i => min (κ i) (c i), ?_, fun i => ⟨κ i, hκ i, rfl⟩⟩
    haveI := Fintype.ofFinite Θ
    suffices h : ∀ S : Finset Θ, CReach M fun m => if m ∈ S then min (κ m) (c m) else 0 by
      simpa using h Finset.univ
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have h0 :
          (fun m => if m ∈ (∅ : Finset Θ) then min (κ m) (c m) else 0) = fun _ => 0 := by
        funext m
        simp
      rw [h0]
      exact Relation.ReflTransGen.refl
    | insert a S ha ih =>
      have h := rtg_update (i := a) (c := min (κ a) (c a)) ih (by simp [ha]) fun b _ hb2 => by
        have hb2 : b < κ a := lt_of_lt_of_le hb2 (min_le_left _ _)
        have hb : b < (M.steps a).length := by have := (hκ a).1; omega
        obtain ⟨j, hj⟩ : ∃ j, (M.steps a)[b]? = some j := ⟨_, List.getElem?_eq_getElem hb⟩
        refine cStep_update hj (nil_bad hj ?_ (val_le j a _))
        have := (hκ a).2.1 b hb2
        unfold gate at this
        exact List.length_eq_zero_iff.mp (by omega)
      have h1 : (fun m => if m ∈ insert a S then min (κ m) (c m) else 0) =
          Function.update (fun m => if m ∈ S then min (κ m) (c m) else 0) a
            (min (κ a) (c a)) := by
        funext m
        by_cases hm : m = a
        · subst hm
          simp
        · simp [hm]
      rw [h1]
      exact h
  | @tail g g' hg hstep ih =>
    obtain ⟨i, he, rfl⟩ := hstep
    have hgc : ∀ n, g n ≤ (pre M n (c n)).length := fun n => by
      have := hfc n
      by_cases hn : n = i
      · subst hn
        rw [Function.update_self] at this
        omega
      · rwa [Function.update_of_ne hn] at this
    obtain ⟨κ, hκ, hc⟩ := ih hgc
    choose μ hμ hκμ using hc
    obtain ⟨m', hm'⟩ := commit_exists (M := M) i (g i + 1)
    have hL := Grid.legal_of_gReach (hg.tail ⟨i, he, rfl⟩)
    refine ⟨Function.update κ i (min m' (c i)), rtg_update hκ ?_ fun b hb1 hb2 => ?_,
      fun n => ?_⟩
    · rw [hκμ i]
      exact min_le_min_right _ (commit_le (hμ i) hm')
    · have hbc : b < c i := lt_of_lt_of_le hb2 (min_le_right _ _)
      have hb1' : μ i ≤ b := by
        rw [hκμ i] at hb1
        omega
      obtain ⟨hb, hgate⟩ := commit_gate (hμ i) hm' hb1' (lt_of_lt_of_le hb2 (min_le_left _ _))
      obtain ⟨j, hj⟩ : ∃ j, (M.steps i)[b]? = some j := ⟨_, List.getElem?_eq_getElem hb⟩
      refine cStep_update hj fun hbad => ?_
      have hij := ne_of_step hj
      have hcq : val M j i (κ j) ∈ badList M i j (val M i j b + 1) :=
        mem_badList.mpr ⟨val_le j i (κ j), hbad⟩
      have hpq : val M i j b + 1 ∈ badList M j i (val M j i (κ j)) :=
        mem_badList.mpr ⟨by rw [← val_succ_self hj]; exact val_le i j (b + 1),
          (M.symm _ _ _ _).mp hbad⟩
      have hi : key i j (val M i j b + 1) (val M j i (κ j)) ∈
          Grid.H (realize M) i (Function.update g i (g i + 1) i) := by
        rw [Function.update_self, ← hgate, gate, H_acq i le_rfl, List.take_length]
        exact Finset.mem_union_right _
          (List.mem_toFinset.mpr (by rw [acqs_of hj]; exact List.mem_map.mpr ⟨_, hcq, rfl⟩))
      have hj' : key i j (val M i j b + 1) (val M j i (κ j)) ∈
          Grid.H (realize M) j (Function.update g i (g i + 1) j) := by
        rw [Function.update_of_ne hij.symm, key_swap _ _ hij]
        refine held_sub_H_cap (hμ j) (hgc j) ?_
        rw [← hκμ j]
        exact mem_held_pre.mpr ⟨i, _, hpq, rfl⟩
      exact Finset.disjoint_left.mp (hL.2 i j hij) hi hj'
    · by_cases hn : n = i
      · subst hn
        exact ⟨m', by simpa using hm', by simp⟩
      · exact ⟨μ n, by simpa [Function.update_of_ne hn] using hμ n,
          by simpa [Function.update_of_ne hn] using hκμ n⟩

/-- Fine to coarse: the committed vector of a reached vector is reached (the cap at the ends of
the words). -/
private theorem cReach_commit [Finite Θ] {f : Θ → ℕ} (hf : Grid.GReach (realize M) f) :
    ∃ κ, CReach M κ ∧ ∀ i, Commit M i (f i) (κ i) := by
  obtain ⟨κ, hκ, hc⟩ := cReach_commit_cap (fun i => (M.steps i).length) hf fun i => by
    rw [pre_stable i le_rfl]
    exact (Grid.legal_of_gReach hf).1 i
  refine ⟨κ, hκ, fun i => ?_⟩
  obtain ⟨m, hm, he⟩ := hc i
  rwa [he.trans (min_eq_left hm.1)]

/-- At the end of its first `t` blocks, inside the word, a thread has committed at least `t`
blocks. -/
theorem le_of_commit_pre {i : Θ} {t m : ℕ} (ht : t ≤ (M.steps i).length)
    (hc : Commit M i (pre M i t).length m) : t ≤ m := by
  refine le_of_not_gt fun hlt => ?_
  have h1 := hc.2.2 (by omega)
  have h2 := length_pre_succ (M := M) i m
  obtain ⟨u, hu⟩ := pre_prefix (M := M) i (show m + 1 ≤ t by omega)
  have h3 := congrArg List.length hu
  rw [List.length_append] at h3
  omega

/-- In a strictly increasing list, an entry before position `r` is below the entry at `r`. -/
private theorem lt_of_mem_take {L : List ℕ} (hs : L.Pairwise (· < ·)) {b r : ℕ}
    (hb : b ∈ L.take r) (hr : r < L.length) : b < L[r] := by
  obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hb
  rw [List.getElem_take]
  have : t < r := by simp at ht; omega
  exact List.pairwise_iff_getElem.mp hs t r _ hr this

/-- Fine to coarse: at a reached vector with an unfinished thread and no enabled thread, the
committed vector is a dead end. -/
private theorem deadEnd_commit {f κ : Θ → ℕ} (hf : Grid.GReach (realize M) f)
    (hc : ∀ i, Commit M i (f i) (κ i)) (hu : ∃ i, f i < (realize M i).length)
    (hno : ∀ i, ¬Grid.Enabled (realize M) f i) : DeadEnd M κ := by
  have hL := Grid.legal_of_gReach hf
  have hpos := fun i => acq_pos (hc i) (hL.1 i) (hno i)
  -- A blocked acquire is held by another thread.
  have hblock : ∀ i j r, (M.steps i)[κ i]? = some j → f i = (pre M i (κ i)).length + r →
      (hr : r < (badList M i j (val M i j (κ i) + 1)).length) → ∃ m, m ≠ i ∧
        key i j (val M i j (κ i) + 1) (badList M i j (val M i j (κ i) + 1))[r] ∈
          Grid.H (realize M) m (f m) := by
    intro i j r hj hfr hr
    have hget := get_acq_of hj hr
    rw [← hfr] at hget
    have := hno i
    simp only [Grid.Enabled, hget, not_forall, not_not] at this
    obtain ⟨m, hm⟩ := this
    exact ⟨m, fun h => not_mem_of_acquire hget (h ▸ hm), hm⟩
  refine ⟨?_, fun i ⟨j, hj, hbad⟩ => ?_⟩
  · obtain ⟨i, hi⟩ := hu
    refine ⟨i, lt_of_not_ge fun hge => ?_⟩
    obtain ⟨r, hfr, hr, -⟩ := hpos i
    rw [acqs_none hge] at hr
    rw [pre_stable i hge] at hfr
    rw [realize] at hi
    simp at hr
    omega
  · have hi : κ i < (M.steps i).length := (List.getElem?_eq_some_iff.mp hj).1
    have hij := ne_of_step hj
    obtain ⟨r, hfr, hr1, hr⟩ := hpos i
    obtain ⟨hrL, -⟩ := acqs_getElem hj (hr hi)
    obtain ⟨m, hmi, hm⟩ := hblock i j r hj hfr hrL
    obtain ⟨j', a, b, hl⟩ := names_H hm
    obtain ⟨hmj, -, -, -⟩ := key_cross hl.symm hmi
    rw [hmj, key_swap _ _ hij] at hm
    -- Thread `j` holds `key j i L[r] (p + 1)`.
    obtain ⟨rj, hfj, hrj1, hrj⟩ := hpos j
    rw [hfj, H_acq j hrj1, Finset.mem_union, List.mem_toFinset] at hm
    rcases hm with hm | hm
    · obtain ⟨i', b', -, heq⟩ := mem_held_pre.mp hm
      obtain ⟨hii', h1, -⟩ := key_inj heq
      rw [← hii'] at h1
      have := (mem_badList.mp (List.getElem_mem hrL)).2
      rw [h1] at this
      exact hbad this
    · have hjn : κ j < (M.steps j).length := by
        refine lt_of_not_ge fun hge => ?_
        rw [acqs_none hge] at hm
        simp at hm
      obtain ⟨j'', hj''⟩ : ∃ j'', (M.steps j)[κ j]? = some j'' :=
        ⟨_, List.getElem?_eq_getElem hjn⟩
      rw [acqs_of hj'', ← List.map_take] at hm
      obtain ⟨b'', hb'', heq⟩ := List.mem_map.mp hm
      obtain ⟨hj''i, h1, hb''p⟩ := key_inj heq
      rw [hj''i] at hj'' hb'' h1
      obtain ⟨hrj', -⟩ := acqs_getElem hj'' (hrj hjn)
      have hlt := lt_of_mem_take (badList_sorted _ _ _) hb'' hrj'
      rw [hb''p] at hlt
      -- Thread `j` waits at `key j i (q + 1) L'[rj]`, which only `i` could hold.
      obtain ⟨m', hm'j, hm'⟩ := hblock j i rj hj'' hfj hrj'
      obtain ⟨j₃, a₃, b₃, hl₃⟩ := names_H hm'
      obtain ⟨hm'i, -, -, -⟩ := key_cross hl₃.symm hm'j
      rw [hm'i, key_swap _ _ hij.symm, hfr, H_acq i hr1, Finset.mem_union,
        List.mem_toFinset] at hm'
      rcases hm' with hm' | hm'
      · obtain ⟨j₄, c₄, -, heq₄⟩ := mem_held_pre.mp hm'
        obtain ⟨hj₄, h4, -⟩ := key_inj heq₄
        rw [← hj₄] at h4
        omega
      · rw [acqs_of hj, ← List.map_take] at hm'
        obtain ⟨c₅, -, heq₅⟩ := List.mem_map.mp hm'
        obtain ⟨-, h5, -⟩ := key_inj heq₅
        omega

/-- Coarse to fine: a reached coarse vector is reached at block boundaries. -/
theorem gReach_pre {k : Θ → ℕ} (hk : CReach M k) :
    Grid.GReach (realize M) fun i => (pre M i (k i)).length := by
  induction hk with
  | refl =>
    have h : (fun i => (pre M i ((fun _ : Θ => 0) i)).length) = fun _ => 0 := by
      funext i
      simp [pre]
    rw [h]
    exact Relation.ReflTransGen.refl
  | @tail k k' _ hstep ih =>
    obtain ⟨i, ⟨j, hj, hbad⟩, rfl⟩ := hstep
    -- The acquires of the block.
    have hA := rtg_update (i := i) (c := (pre M i (k i)).length + (acqs M i (k i)).length) ih
      (by simp) fun x hx1 hx2 => by
        apply gStep_update
        obtain ⟨r, rfl⟩ : ∃ r, x = (pre M i (k i)).length + r :=
          ⟨x - (pre M i (k i)).length, by omega⟩
        have hr : r < (badList M i j (val M i j (k i) + 1)).length := by
          rw [acqs_of hj, List.length_map] at hx2
          omega
        have hget := get_acq_of hj hr
        simp only [Grid.Enabled, Function.update_self, hget]
        intro m hm
        by_cases hmi : m = i
        · rw [hmi, Function.update_self] at hm
          exact not_mem_of_acquire hget hm
        · rw [Function.update_of_ne hmi, H_pre] at hm
          obtain ⟨j', q, -, heq⟩ := mem_held_pre.mp hm
          obtain ⟨hmj, hj'i, h3, -⟩ := key_cross heq.symm hmi
          rw [hmj, hj'i] at h3
          have := (mem_badList.mp (List.getElem_mem hr)).2
          rw [← h3] at this
          exact hbad this
    -- The releases of the block.
    have hB := rtg_update (i := i)
      (c := (pre M i (k i)).length + (acqs M i (k i)).length + (rels M i (k i)).length) hA
      (by simp) fun x hx1 hx2 => by
        simp only [Function.update_idem]
        apply gStep_update
        simp only [Function.update_self] at hx1
        obtain ⟨r, rfl⟩ : ∃ r, x = (pre M i (k i)).length + (acqs M i (k i)).length + r :=
          ⟨x - ((pre M i (k i)).length + (acqs M i (k i)).length), by omega⟩
        have hr : r < (rels M i (k i)).length := by omega
        apply enabled_of_release
        rw [Function.update_self]
        exact get_rel i hr
    rw [Function.update_idem] at hB
    have h1 : (fun m => (pre M m (Function.update k i (k i + 1) m)).length) =
        Function.update (fun m => (pre M m (k m)).length) i
          ((pre M i (k i)).length + (acqs M i (k i)).length + (rels M i (k i)).length) := by
      funext m
      by_cases hm : m = i
      · subst hm
        simp only [Function.update_self]
        rw [length_pre_succ, gate]
      · simp [Function.update_of_ne hm]
    rw [h1]
    exact hB

/-- The locks that a thread at the acquire part of block `s` holds. -/
private theorem mem_H_form {m : Θ} {s r : ℕ} (hr : r ≤ (acqs M m s).length)
    {l : Θ × Θ × ℕ × ℕ} (hl : l ∈ Grid.H (realize M) m ((pre M m s).length + r)) :
    ∃ j' e b, e ≤ 1 ∧ l = key m j' (val M m j' s + e) b := by
  rw [H_acq m hr, Finset.mem_union, List.mem_toFinset] at hl
  rcases hl with hl | hl
  · obtain ⟨j', q, -, rfl⟩ := mem_held_pre.mp hl
    exact ⟨j', 0, q, Nat.zero_le _, rfl⟩
  · have hl := List.mem_of_mem_take hl
    cases hs : (M.steps m)[s]? with
    | none => simp [acqs, hs] at hl
    | some j =>
      rw [acqs_of hs] at hl
      obtain ⟨q, -, rfl⟩ := List.mem_map.mp hl
      exact ⟨j, 1, q, le_rfl, rfl⟩

/-- Coarse to fine: a dead end gives a reached vector with an unfinished thread and no enabled
thread. -/
private theorem stuck_of_deadEnd [Finite Θ] {k : Θ → ℕ} (hk : CReach M k) (hd : DeadEnd M k) :
    ∃ f, Grid.GReach (realize M) f ∧ (∃ i, f i < (realize M i).length) ∧
      ∀ i, ¬Grid.Enabled (realize M) f i := by
  have hr : ∀ i, ∃ r, r ≤ (acqs M i (k i)).length ∧
      (∀ t (_ : t < r) (ht' : t < (acqs M i (k i)).length), ∀ m, m ≠ i → ∀ j' e b,
        e ≤ 1 → (acqs M i (k i))[t] ≠ key m j' (val M m j' (k m) + e) b) ∧
      (k i < (M.steps i).length → ∃ hr : r < (acqs M i (k i)).length, ∃ j, j ≠ i ∧
        (acqs M i (k i))[r] ∈ held (pre M j (k j))) := by
    intro i
    by_cases hi : k i < (M.steps i).length
    · obtain ⟨j, hj⟩ : ∃ j, (M.steps i)[k i]? = some j :=
        ⟨_, List.getElem?_eq_getElem hi⟩
      have hij := ne_of_step hj
      have hbad : M.bad i j (val M i j (k i) + 1) (val M j i (k j)) := by
        by_contra hb
        exact hd.2 i ⟨j, hj, hb⟩
      obtain ⟨r, hrL, hLr⟩ := List.getElem_of_mem (mem_badList.mpr ⟨val_le j i (k j), hbad⟩)
      have hrA : r < (acqs M i (k i)).length := by rw [acqs_of hj, List.length_map]; exact hrL
      refine ⟨r, hrA.le, fun t ht ht' m hmi j' e b he heq => ?_,
        fun _ => ⟨hrA, j, hij.symm, ?_⟩⟩
      · obtain ⟨htL, hget⟩ := acqs_getElem hj ht'
        rw [hget] at heq
        obtain ⟨hmj, hj'i, h3, -⟩ := key_cross heq.symm hmi
        rw [hmj, hj'i] at h3
        have := List.pairwise_iff_getElem.mp (badList_sorted i j _) t r htL hrL ht
        omega
      · obtain ⟨hrL', hget⟩ := acqs_getElem hj hrA
        rw [hget, hLr, key_swap _ _ hij]
        exact mem_held_pre.mpr ⟨i, _, mem_badList.mpr
          ⟨by rw [← val_succ_self hj]; exact val_le i j (k i + 1),
            (M.symm _ _ _ _).mp hbad⟩, rfl⟩
    · exact ⟨0, Nat.zero_le _, fun t ht => absurd ht (Nat.not_lt_zero _), fun h => absurd h hi⟩
  choose r hr0 hfree hblk using hr
  haveI := Fintype.ofFinite Θ
  have hS : ∀ S : Finset Θ,
      Grid.GReach (realize M) fun m => (pre M m (k m)).length + if m ∈ S then r m else 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using gReach_pre hk
    | insert a S ha ih =>
      have h := rtg_update (i := a) (c := (pre M a (k a)).length + r a) ih (by simp [ha])
        fun x hx1 hx2 => by
          apply gStep_update
          simp only [ha, if_false, Nat.add_zero] at hx1
          obtain ⟨t, rfl⟩ : ∃ t, x = (pre M a (k a)).length + t :=
            ⟨x - (pre M a (k a)).length, by omega⟩
          have ht : t < r a := by omega
          have ht' : t < (acqs M a (k a)).length := lt_of_lt_of_le ht (hr0 a)
          have hget := get_acq a ht'
          simp only [Grid.Enabled, Function.update_self, hget]
          intro m hm
          by_cases hma : m = a
          · rw [hma, Function.update_self] at hm
            exact not_mem_of_acquire hget hm
          · rw [Function.update_of_ne hma] at hm
            have hr' : (if m ∈ S then r m else 0) ≤ (acqs M m (k m)).length := by
              split
              · exact hr0 m
              · exact Nat.zero_le _
            obtain ⟨j', e, b, he, hl⟩ := mem_H_form hr' hm
            exact hfree a t ht ht' m hma j' e b he hl
      have h1 : (fun m => (pre M m (k m)).length + if m ∈ insert a S then r m else 0) =
          Function.update (fun m => (pre M m (k m)).length + if m ∈ S then r m else 0) a
            ((pre M a (k a)).length + r a) := by
        funext m
        by_cases hm : m = a
        · subst hm
          simp
        · simp [hm]
      rw [h1]
      exact h
  have hf : Grid.GReach (realize M) fun m => (pre M m (k m)).length + r m := by
    simpa using hS Finset.univ
  refine ⟨_, hf, ?_, fun i he => ?_⟩
  · obtain ⟨i, hi⟩ := hd.1
    obtain ⟨hri, -⟩ := hblk i hi
    refine ⟨i, ?_⟩
    have h1 := length_pre_succ (M := M) i (k i)
    have h2 := length_pre_le (M := M) i (k i + 1)
    unfold gate at h1
    show (pre M i (k i)).length + r i < (realize M i).length
    omega
  · by_cases hi : k i < (M.steps i).length
    · obtain ⟨hri, j, -, hheld⟩ := hblk i hi
      have hget := get_acq (M := M) i hri
      simp only [Grid.Enabled, hget] at he
      apply he j
      rw [H_acq j (hr0 j)]
      exact Finset.mem_union_left _ hheld
    · have hge : (M.steps i).length ≤ k i := by omega
      have h0 : r i = 0 := by
        have := hr0 i
        rw [acqs_none hge] at this
        simpa using this
      have hnone : (realize M i)[(pre M i (k i)).length + r i]? = none := by
        rw [h0, Nat.add_zero, pre_stable i hge]
        exact List.getElem?_eq_none le_rfl
      simp only [Grid.Enabled, hnone] at he

/-- The grid form over a finite thread type, from the two directions. -/
private theorem grid_stuck_iff_deadEnd_of_finite [Finite Θ] :
    (∃ k, Grid.GReach (realize M) k ∧ (∃ i, k i < (realize M i).length) ∧
        ∀ i, ¬Grid.Enabled (realize M) k i) ↔
      ∃ k, CReach M k ∧ DeadEnd M k := by
  constructor
  · rintro ⟨f, hf, hu, hno⟩
    obtain ⟨κ, hκ, hc⟩ := cReach_commit hf
    exact ⟨κ, hκ, deadEnd_commit hf hc hu hno⟩
  · rintro ⟨k, hk, hd⟩
    exact stuck_of_deadEnd hk hd

variable (M)

/-- Grid form: the lock program reaches a vector with an unfinished thread and no enabled
thread iff the maze reaches a dead end. Finiteness of the thread type cannot be dropped: over
`ℕ`, two threads that deadlock beside infinitely many pairs with empty words give a stuck
vector, while a dead end would have to finish infinitely many threads. -/
theorem grid_stuck_iff_deadEnd [Finite Θ] :
    (∃ k, Grid.GReach (realize M) k ∧ (∃ i, k i < (realize M i).length) ∧
        ∀ i, ¬Grid.Enabled (realize M) k i) ↔
      ∃ k, CReach M k ∧ DeadEnd M k :=
  grid_stuck_iff_deadEnd_of_finite

/-- A stuck state of the lock program is reachable iff the maze reaches a dead end. -/
theorem stuck_iff_deadEnd [Finite Θ] :
    system.closure (Stuck system Final) (root (realize M)) ↔
      ∃ k, CReach M k ∧ DeadEnd M k := by
  rw [Grid.stuck_iff]
  exact grid_stuck_iff_deadEnd M

/-- Every lock is used by at most two threads: the two named in it. -/
theorem key_mem_word {i : Θ} {l : Θ × Θ × ℕ × ℕ}
    (h : Op.acquire l ∈ realize M i ∨ Op.release l ∈ realize M i) :
    l.1 = i ∨ l.2.1 = i := by
  obtain ⟨j, a, b, rfl⟩ := names_word h
  exact key_names i j a b

end Targets

section Restrict

variable [LinearOrder Θ] (M : Maze Θ) (S : Θ → Prop) [DecidablePred S]

/-- The maze of the threads in `S`: a thread outside `S` has the empty word, a thread in `S`
keeps the steps whose partner is in `S`, and only pairs of threads in `S` exclude. -/
def Maze.restrict : Maze Θ where
  steps i := if S i then (M.steps i).filter fun j => decide (S j) else []
  bad i j p q := S i ∧ S j ∧ M.bad i j p q
  decBad _ _ _ _ := inferInstance
  irrefl := by
    intro i h
    split_ifs at h with hi
    · exact M.irrefl i (List.mem_filter.mp h).1
    · simp at h
  symm := by
    intro i j p q
    rw [M.symm]
    tauto
  zero_free := by
    rintro i j q ⟨-, -, h⟩
    exact M.zero_free i j q h
  last_free := by
    rintro i j q ⟨hi, hj, h⟩
    rw [if_pos hi, List.count_filter (by simpa using hj)] at h
    exact M.last_free i j q h

/-- The maze vector `x` replays the restricted vector `k`. A thread outside `S` has finished. A
thread in `S` has taken, among its steps against partners in `S`, exactly its first `k i`
restricted steps, and its next step, if any, is against a partner in `S`. -/
private def Replays (k x : Θ → ℕ) : Prop :=
  (∀ i, ¬S i → x i = (M.steps i).length) ∧ ∀ i, S i →
    ((M.steps i).take (x i)).filter (fun j => decide (S j)) =
        ((M.steps i).filter fun j => decide (S j)).take (k i) ∧
      ∀ j, (M.steps i)[x i]? = some j → S j

variable {M S}

/-- Past letters that fail the filter, the filtered prefix does not grow. -/
private theorem filter_take_skip {α : Type*} {p : α → Bool} {L : List α} {x y : ℕ}
    (hxy : x ≤ y) (h : ∀ z, x ≤ z → z < y → ∃ a, L[z]? = some a ∧ p a = false) :
    (L.take y).filter p = (L.take x).filter p := by
  induction y, hxy using Nat.le_induction with
  | base => rfl
  | succ y hy ih =>
    obtain ⟨a, ha, hpa⟩ := h y hy (Nat.lt_succ_self y)
    rw [List.take_add_one, List.filter_append, ha, ih fun z h1 h2 => h z h1 (by omega)]
    simp [hpa]

/-- From any position, a word reaches through failing letters a position whose letter, if any,
passes the filter. -/
private theorem exists_clean {α : Type*} (p : α → Bool) (L : List α) (x : ℕ) :
    ∃ y, x ≤ y ∧ (∀ z, x ≤ z → z < y → ∃ a, L[z]? = some a ∧ p a = false) ∧
      ∀ a, L[y]? = some a → p a = true := by
  classical
  have hex : ∃ y, x ≤ y ∧ ∀ a, L[y]? = some a → p a = true :=
    ⟨max x L.length, le_max_left _ _, fun a h => by
      rw [List.getElem?_eq_none (le_max_right _ _)] at h
      cases h⟩
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, fun z hz1 hz2 => ?_, (Nat.find_spec hex).2⟩
  have hn := Nat.find_min hex hz2
  simp only [not_and, not_forall] at hn
  obtain ⟨a, ha, hpa⟩ := hn hz1
  exact ⟨a, ha, by simpa using hpa⟩

/-- If the filtered prefix up to position `x` is the first `k` letters of the filtered word, and
the letter at `x`, if any, passes the filter, then letter `k` of the filtered word is the letter
at `x`. -/
private theorem getElem?_filter {α : Type*} {p : α → Bool} {L : List α} {x k : ℕ}
    (h : (L.take x).filter p = (L.filter p).take k) (hc : ∀ a, L[x]? = some a → p a = true) :
    (L.filter p)[k]? = L[x]? := by
  have h1 : (L.filter p).take k ++ (L.filter p).drop k =
      (L.filter p).take k ++ (L.drop x).filter p := by
    rw [List.take_append_drop, ← h, ← List.filter_append, List.take_append_drop]
  have h2 : (L.filter p)[k]? = ((L.drop x).filter p)[0]? := by
    rw [← List.append_cancel_left h1, List.getElem?_drop, Nat.add_zero]
  have h3 : L[x]? = (L.drop x)[0]? := by rw [List.getElem?_drop, Nat.add_zero]
  rw [h2, h3]
  rw [h3] at hc
  cases hL : L.drop x with
  | nil => rfl
  | cons a t =>
    rw [hL] at hc
    simp [hc a rfl]

/-- The word of a thread in `S` in the restriction: its steps against partners in `S`. -/
private theorem restrict_steps_of {i : Θ} (hi : S i) :
    (M.restrict S).steps i = (M.steps i).filter fun j => decide (S j) :=
  if_pos hi

/-- A thread outside `S` has the empty word in the restriction. -/
private theorem restrict_steps_not {i : Θ} (hi : ¬S i) : (M.restrict S).steps i = [] :=
  if_neg hi

/-- Against a partner in `S`, a thread in `S` has the same counter in the restriction as in the
maze, at positions with the same filtered prefix. -/
private theorem val_restrict {i j : Θ} {x n : ℕ} (hi : S i) (hj : S j)
    (h : ((M.steps i).take x).filter (fun j => decide (S j)) =
      ((M.steps i).filter fun j => decide (S j)).take n) :
    val (M.restrict S) i j n = val M i j x := by
  rw [val, val, restrict_steps_of hi, ← h, List.count_filter (by simpa using hj)]

/-- A partner at zero excludes nothing. -/
private theorem not_bad_zero (a j : Θ) (p : ℕ) : ¬M.bad a j p (val M j a 0) := by
  rw [val_zero, M.symm]
  exact M.zero_free j a p

/-- A finished partner excludes nothing. -/
private theorem not_bad_last (a j : Θ) (p : ℕ) :
    ¬M.bad a j p (val M j a (M.steps j).length) := by
  rw [val_length, M.symm]
  exact M.last_free j a p

/-- Running the threads one after another from `s` to `t`. Each step is checked against the
partner at its value in `s` (not yet run) and in `t` (already run). -/
private theorem cReach_seq [Finite Θ] {s t : Θ → ℕ} (hs : CReach M s)
    (hst : ∀ a, s a ≤ t a)
    (ht : ∀ a b, s a ≤ b → b < t a → ∃ j, (M.steps a)[b]? = some j ∧
      ¬M.bad a j (val M a j b + 1) (val M j a (s j)) ∧
        ¬M.bad a j (val M a j b + 1) (val M j a (t j))) :
    CReach M t := by
  haveI := Fintype.ofFinite Θ
  suffices h : ∀ D : Finset Θ, CReach M fun m => if m ∈ D then t m else s m by
    simpa using h Finset.univ
  intro D
  induction D using Finset.induction_on with
  | empty => simpa using hs
  | insert a D ha ih =>
    have h := rtg_update (i := a) (c := t a) ih (by simpa [ha] using hst a)
      fun b hb1 hb2 => by
        simp only [ha, if_false] at hb1
        obtain ⟨j, hj, h1, h2⟩ := ht a b hb1 hb2
        refine cStep_update hj ?_
        split_ifs
        · exact h2
        · exact h1
    have h1 : (fun m => if m ∈ insert a D then t m else s m) =
        Function.update (fun m => if m ∈ D then t m else s m) a (t a) := by
      funext m
      by_cases hm : m = a
      · subst hm
        simp
      · simp [hm]
    rw [h1]
    exact h

/-- The restricted origin is replayed: the threads outside `S` run to the end, then each thread
in `S` runs to its first step against a partner in `S`. -/
private theorem replays_zero [Finite Θ] :
    ∃ x, CReach M x ∧ Replays M S (fun _ => 0) x := by
  have h1 : CReach M fun m => if S m then 0 else (M.steps m).length := by
    refine cReach_seq Relation.ReflTransGen.refl (fun _ => Nat.zero_le _) fun a b _ hb => ?_
    by_cases ha : S a
    · simp [ha] at hb
    · simp only [ha, if_false] at hb
      obtain ⟨j, hj⟩ : ∃ j, (M.steps a)[b]? = some j := ⟨_, List.getElem?_eq_getElem hb⟩
      refine ⟨j, hj, not_bad_zero a j _, ?_⟩
      split_ifs
      · exact not_bad_zero a j _
      · exact not_bad_last a j _
  choose c hc1 hc2 hc3 using fun i => exists_clean (fun j => decide (S j)) (M.steps i) 0
  have h2 : CReach M fun m => if S m then c m else (M.steps m).length := by
    refine cReach_seq h1 (fun a => by split_ifs <;> simp) fun a b hb1 hb => ?_
    by_cases ha : S a
    · simp only [ha, if_true] at hb
      obtain ⟨j, hj, hnS⟩ := hc2 a b (Nat.zero_le _) hb
      have hnS : ¬S j := of_decide_eq_false hnS
      refine ⟨j, hj, ?_, ?_⟩ <;> simp only [hnS, if_false] <;> exact not_bad_last a j _
    · simp only [ha, if_false] at hb1 hb
      omega
  refine ⟨_, h2, fun m hm => by simp [hm], fun m hm => ⟨?_, fun j hj => ?_⟩⟩
  · simp only [hm, if_true]
    rw [filter_take_skip (Nat.zero_le _) (hc2 m)]
    simp
  · simp only [hm, if_true] at hj
    exact of_decide_eq_true (hc3 m j hj)

/-- Every reachable vector of the restriction is replayed by a reachable vector of the maze. -/
private theorem replays_of_cReach [Finite Θ] {k : Θ → ℕ} (hk : CReach (M.restrict S) k) :
    ∃ x, CReach M x ∧ Replays M S k x := by
  induction hk with
  | refl => exact replays_zero
  | @tail k k' _ hstep ih =>
    obtain ⟨x, hx, hxr, hxs⟩ := ih
    obtain ⟨i, ⟨j, hj, hbad⟩, rfl⟩ := hstep
    have hi : S i := by
      by_contra hi
      rw [restrict_steps_not hi] at hj
      simp at hj
    obtain ⟨hfi, hci⟩ := hxs i hi
    rw [restrict_steps_of hi] at hj
    have hjx : (M.steps i)[x i]? = some j := by
      rw [← getElem?_filter hfi fun a ha => decide_eq_true (hci a ha)]
      exact hj
    have hSj : S j := hci j hjx
    have hbad' : ¬M.bad i j (val M i j (x i) + 1) (val M j i (x j)) := by
      rw [← val_restrict hi hSj hfi, ← val_restrict hSj hi (hxs j hSj).1]
      exact fun h => hbad ⟨hi, hSj, h⟩
    obtain ⟨y, hy1, hy2, hy3⟩ := exists_clean (fun j => decide (S j)) (M.steps i) (x i + 1)
    have hx1 : CReach M (Function.update x i (x i + 1)) := hx.tail ⟨i, ⟨j, hjx, hbad'⟩, rfl⟩
    have hx2 : CReach M (Function.update x i y) := by
      have := rtg_update (i := i) (c := y) hx1 (by simpa using hy1) fun z hz1 hz2 => by
        rw [Function.update_self] at hz1
        rw [Function.update_idem, Function.update_idem]
        obtain ⟨j', hj', hnS⟩ := hy2 z hz1 hz2
        have hnS : ¬S j' := of_decide_eq_false hnS
        refine cStep_update (k := x) hj' ?_
        rw [hxr j' hnS]
        exact not_bad_last i j' _
      rwa [Function.update_idem] at this
    refine ⟨Function.update x i y, hx2, fun m hm => ?_, fun m hm => ?_⟩
    · have hmi : m ≠ i := fun h => hm (h ▸ hi)
      rw [Function.update_of_ne hmi]
      exact hxr m hm
    · by_cases hmi : m = i
      · subst hmi
        rw [Function.update_self, Function.update_self]
        refine ⟨?_, fun a ha => of_decide_eq_true (hy3 a ha)⟩
        rw [filter_take_skip hy1 hy2, List.take_add_one (i := x m), List.filter_append, hfi,
          hjx, List.take_add_one (i := k m), hj]
        simp [hSj]
      · rw [Function.update_of_ne hmi, Function.update_of_ne hmi]
        exact hxs m hm

/-- A maze vector that replays a restricted dead end is a dead end. -/
private theorem deadEnd_of_replays {k x : Θ → ℕ} (hr : Replays M S k x)
    (hd : DeadEnd (M.restrict S) k) : DeadEnd M x := by
  obtain ⟨hxr, hxs⟩ := hr
  refine ⟨?_, fun i ⟨j, hj, hbad⟩ => ?_⟩
  · obtain ⟨i, hi⟩ := hd.1
    have hSi : S i := by
      by_contra hSi
      rw [restrict_steps_not hSi] at hi
      simp at hi
    refine ⟨i, lt_of_not_ge fun hge => ?_⟩
    obtain ⟨hf, -⟩ := hxs i hSi
    rw [List.take_of_length_le hge] at hf
    have := congrArg List.length hf
    rw [List.length_take] at this
    rw [restrict_steps_of hSi] at hi
    omega
  · have hSi : S i := by
      by_contra hSi
      rw [hxr i hSi, List.getElem?_eq_none le_rfl] at hj
      cases hj
    obtain ⟨hf, hc⟩ := hxs i hSi
    have hSj : S j := hc j hj
    apply hd.2 i
    refine ⟨j, ?_, ?_⟩
    · rw [restrict_steps_of hSi, getElem?_filter hf fun a ha => decide_eq_true (hc a ha), hj]
    · rw [val_restrict hSi hSj hf, val_restrict hSj hSi (hxs j hSj).1]
      rintro ⟨-, -, h⟩
      exact hbad h

variable (M S)

/-- Every maze reaches its final vector: the threads can run one after another. -/
theorem cReach_top [Finite Θ] : CReach M fun i => (M.steps i).length := by
  refine cReach_seq (s := fun _ => 0) Relation.ReflTransGen.refl (fun _ => Nat.zero_le _)
    fun a b _ hb => ?_
  obtain ⟨j, hj⟩ : ∃ j, (M.steps a)[b]? = some j := ⟨_, List.getElem?_eq_getElem hb⟩
  exact ⟨j, hj, not_bad_zero a j _, not_bad_last a j _⟩

/-- **Restriction lifting.** A reachable dead end of the restriction to `S` gives a reachable dead
end of the maze in which every thread outside `S` has finished. -/
theorem deadEnd_of_restrict [Finite Θ]
    (h : ∃ k, CReach (M.restrict S) k ∧ DeadEnd (M.restrict S) k) :
    ∃ k, CReach M k ∧ DeadEnd M k ∧ ∀ i, ¬S i → k i = (M.steps i).length := by
  obtain ⟨k, hk, hd⟩ := h
  obtain ⟨x, hx, hr⟩ := replays_of_cReach hk
  exact ⟨x, hx, deadEnd_of_replays hr hd, hr.1⟩

/-- Hence the lock program of the maze reaches a stuck state as soon as the restriction to
some set of threads reaches a dead end. -/
theorem stuck_of_restrict [Finite Θ]
    (h : ∃ k, CReach (M.restrict S) k ∧ DeadEnd (M.restrict S) k) :
    system.closure (Stuck system Final) (root (realize M)) := by
  obtain ⟨k, hk, hd, -⟩ := deadEnd_of_restrict M S h
  exact (stuck_iff_deadEnd M).mpr ⟨k, hk, hd⟩

/-- The vector of the restriction to `S` under a vector of the maze: a thread in `S` has taken
as many restricted steps as it has taken steps against partners in `S`; a thread outside `S`
stands at zero. -/
def Maze.proj (x : Θ → ℕ) : Θ → ℕ := fun i =>
  if S i then (((M.steps i).take (x i)).filter fun j => decide (S j)).length else 0

variable {M S}

/-- The filtered prefix of a word is a prefix of the filtered word. -/
private theorem filter_take_eq {α : Type*} (p : α → Bool) (L : List α) (x : ℕ) :
    (L.take x).filter p = (L.filter p).take ((L.take x).filter p).length := by
  have h := congrArg (List.filter p) (List.take_append_drop x L)
  rw [List.filter_append] at h
  rw [← h]
  simp

/-- A thread in `S` stands at the length of its filtered prefix. -/
private theorem proj_of {x : Θ → ℕ} {i : Θ} (hi : S i) :
    M.proj S x i = (((M.steps i).take (x i)).filter fun j => decide (S j)).length :=
  if_pos hi

/-- A thread outside `S` stands at zero. -/
private theorem proj_not {x : Θ → ℕ} {i : Θ} (hi : ¬S i) : M.proj S x i = 0 :=
  if_neg hi

/-- A reachable vector stays inside the words. -/
private theorem le_length_of_cReach {k : Θ → ℕ} (hk : CReach M k) (i : Θ) :
    k i ≤ (M.steps i).length := by
  induction hk with
  | refl => exact Nat.zero_le _
  | tail _ hs ih =>
    obtain ⟨m, ⟨j, hj, -⟩, rfl⟩ := hs
    by_cases hmi : i = m
    · subst hmi
      have := (List.getElem?_eq_some_iff.mp hj).1
      rw [Function.update_self]
      omega
    · rw [Function.update_of_ne hmi]
      exact ih

variable (M S)

/-- The projection of a reachable vector is reachable in the restriction. -/
theorem cReach_proj {x : Θ → ℕ} (hx : CReach M x) : CReach (M.restrict S) (M.proj S x) := by
  induction hx with
  | refl =>
    have h : M.proj S (fun _ => 0) = fun _ => 0 := by
      funext i
      unfold Maze.proj
      split_ifs <;> simp
    rw [h]
    exact Relation.ReflTransGen.refl
  | @tail x _ _ hstep ih =>
    obtain ⟨i, ⟨j, hj, hbad⟩, rfl⟩ := hstep
    have hother : ∀ m, m ≠ i → M.proj S (Function.update x i (x i + 1)) m = M.proj S x m :=
      fun m hm => by simp [Maze.proj, Function.update_of_ne hm]
    have htake : (M.steps i).take (x i + 1) = (M.steps i).take (x i) ++ [j] := by
      rw [List.take_add_one, hj]
      rfl
    by_cases hij : S i ∧ S j
    · obtain ⟨hi, hSj⟩ := hij
      have heq : M.proj S (Function.update x i (x i + 1)) =
          Function.update (M.proj S x) i (M.proj S x i + 1) := by
        funext m
        by_cases hm : m = i
        · subst hm
          simp [Maze.proj, hi, htake, hSj]
        · rw [Function.update_of_ne hm, hother m hm]
      have hf : ∀ m, S m → ((M.steps m).take (x m)).filter (fun j => decide (S j)) =
          ((M.steps m).filter fun j => decide (S j)).take (M.proj S x m) := fun m hm => by
        rw [proj_of hm]
        exact filter_take_eq _ _ _
      rw [heq]
      refine ih.tail ⟨i, ⟨j, ?_, ?_⟩, rfl⟩
      · rw [restrict_steps_of hi, getElem?_filter (hf i hi) fun a ha => ?_, hj]
        rw [hj] at ha
        cases ha
        simpa using hSj
      · rw [val_restrict hi hSj (hf i hi), val_restrict hSj hi (hf j hSj)]
        rintro ⟨-, -, h⟩
        exact hbad h
    · have heq : M.proj S (Function.update x i (x i + 1)) = M.proj S x := by
        funext m
        by_cases hm : m = i
        · subst hm
          by_cases hi : S m
          · have hSj : ¬S j := fun h => hij ⟨hi, h⟩
            simp [Maze.proj, hi, htake, hSj]
          · simp [Maze.proj, hi]
        · exact hother m hm
      rw [heq]
      exact ih

/-- The reachable vectors of the restriction are exactly the projections of the reachable
vectors of the maze. -/
theorem cReach_restrict_iff [Finite Θ] {k : Θ → ℕ} :
    CReach (M.restrict S) k ↔ ∃ x, CReach M x ∧ M.proj S x = k := by
  refine ⟨fun hk => ?_, fun ⟨x, hx, h⟩ => h ▸ cReach_proj M S hx⟩
  obtain ⟨x, hx, -, hxs⟩ := replays_of_cReach hk
  refine ⟨x, hx, funext fun i => ?_⟩
  have hle := le_length_of_cReach hk i
  by_cases hi : S i
  · rw [proj_of hi, (hxs i hi).1, List.length_take, ← restrict_steps_of hi]
    exact Nat.min_eq_left hle
  · rw [proj_not hi]
    rw [restrict_steps_not hi] at hle
    simp at hle
    omega

end Restrict

end Minerva.Process.Deadlock.Exclusion

/-- info: 'Minerva.Process.Deadlock.Exclusion.length_word_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Exclusion.length_word_le

/-- info: 'Minerva.Process.Deadlock.Exclusion.mem_word' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Exclusion.mem_word

/-- info: 'Minerva.Process.Deadlock.Exclusion.blk_none' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Exclusion.blk_none

/-- info: 'Minerva.Process.Deadlock.Exclusion.blk_of' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Exclusion.blk_of

/-- info: 'Minerva.Process.Deadlock.Exclusion.pre_succ' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Exclusion.pre_succ

/-- info: 'Minerva.Process.Deadlock.Exclusion.wf_realize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Exclusion.wf_realize

/-- info: 'Minerva.Process.Deadlock.Exclusion.balanced_realize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Exclusion.balanced_realize

/-- info: 'Minerva.Process.Deadlock.Exclusion.noReacquire_realize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Exclusion.noReacquire_realize

/-- info: 'Minerva.Process.Deadlock.Exclusion.cReach_commit_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Exclusion.cReach_commit_cap

/-- info: 'Minerva.Process.Deadlock.Exclusion.le_of_commit_pre' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Exclusion.le_of_commit_pre

/-- info: 'Minerva.Process.Deadlock.Exclusion.gReach_pre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Exclusion.gReach_pre

/-- info: 'Minerva.Process.Deadlock.Exclusion.grid_stuck_iff_deadEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Exclusion.grid_stuck_iff_deadEnd

/-- info: 'Minerva.Process.Deadlock.Exclusion.stuck_iff_deadEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Exclusion.stuck_iff_deadEnd

/-- info: 'Minerva.Process.Deadlock.Exclusion.key_mem_word' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Exclusion.key_mem_word

/-- info: 'Minerva.Process.Deadlock.Exclusion.cReach_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Exclusion.cReach_top

/-- info: 'Minerva.Process.Deadlock.Exclusion.deadEnd_of_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Exclusion.deadEnd_of_restrict

/-- info: 'Minerva.Process.Deadlock.Exclusion.stuck_of_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Exclusion.stuck_of_restrict

/-- info: 'Minerva.Process.Deadlock.Exclusion.cReach_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Exclusion.cReach_proj

/-- info: 'Minerva.Process.Deadlock.Exclusion.cReach_restrict_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Exclusion.cReach_restrict_iff
