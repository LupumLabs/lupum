import Minerva.Process.Deadlock.Clock.Product
import Minerva.Process.Deadlock.ExclusionBoundary

/-!
# Product mazes are lock programs, as far as block boundaries go

## The question

`Exclusion.realize` gives a maze one lock per excluded pair. A product maze needs one lock per
product: a thread holds the lock of a product while its counter lies in its side. Locks are then
acquired again after release. Do the lock words reach the block boundaries of exactly the vectors
that the maze reaches?

## What the module owns

* `PMaze.lockOf`, `PMaze.entered`, `PMaze.left`, `PMaze.block`, `PMaze.word`, `PMaze.realize`,
  `PMaze.boundary`: the block of a step acquires the products that the new value enters, then
  releases the products that the old value leaves; the boundary of `t` blocks.
* `PMaze.gReach_boundary`, `PMaze.cReach_of_gReach_boundary`, `PMaze.cReach_iff_gReach_boundary`:
  a vector inside the words is reached by the maze iff its boundary is reached by the lock
  program.
* `PMaze.wf_realize`, `PMaze.balanced_realize`, `PMaze.lock_mem_word`: the words release only
  held locks, end with none held, and a lock `(a, b, c)` in the word of `i` has `a < b` and
  `i` one of the two.
* Machinery used by `RealizeStuck`: blocks as acquires and releases (`acqs`, `rels`, `blk`,
  `pre`, `acqs_of`, `acqs_none`, `pre_stable`, `length_pre_le`, `length_pre_succ`), held sets
  (`H_acq`, `H_pre`, `mem_held_pre`, `acq_fresh`), operations (`get_acq`, `get_rel`,
  `enabled_of_release`), lock names (`lockOf_inj`, `lockOf_swap`, `lockOf_cross`, `mem_entered`,
  `ne_step`), commitment (`gate`, `Commit`, `cReach_commit_cap`, `gReach_pre`).

## Non-claims

Nothing about stuck states. With products a thread can wait inside a block while it holds part
of the new value, and the order of the acquires then matters (Q482 note, discipline D); block
boundaries do not see this. Stuck states under that discipline: `RealizeStuck`. The words
re-acquire locks, so `NoReacquire` fails.

## Proof

As for `Exclusion.realize`. After `t` blocks a thread holds exactly the products its counters
lie in. Forward, a coarse step is replayed as its block: an entered product is held neither by
the thread nor, the new pair being allowed, by the partner. Converse by capped commitment
(`ExclusionBoundary`): a committed coarse step is enabled, since an excluded pair would put one
lock in two held sets of a legal vector; blocks committed at the origin acquire nothing, so their
counters lie in no product.
-/

namespace Minerva.Process.Deadlock.Clock

open MinervaOrder.Spine
open Minerva.Process.Deadlock.Locks
open Minerva.Process.Deadlock
open Minerva.Process.Deadlock.Exclusion

namespace PMaze

variable {Θ : Type*} [LinearOrder Θ] {N : ℕ} (P : PMaze Θ N)

/-- The lock of product `c` of the pair `{i, j}`, named from the smaller thread. -/
def lockOf (i j : Θ) (c : Fin N) : Θ × Θ × Fin N :=
  if i ≤ j then (i, j, c) else (j, i, c)

/-- The products that the step of `i` against `j` from value `p` enters. -/
def entered (i j : Θ) (p : ℕ) : List (Fin N) :=
  (List.finRange N).filter fun c => P.side i j c (p + 1) && !P.side i j c p

/-- The products that the step of `i` against `j` from value `p` leaves. -/
def left (i j : Θ) (p : ℕ) : List (Fin N) :=
  (List.finRange N).filter fun c => P.side i j c p && !P.side i j c (p + 1)

/-- The operations of step `s` of thread `i`, whose partner is `j`. -/
def block (i j : Θ) (s : ℕ) : List (Op (Θ × Θ × Fin N)) :=
  ((P.entered i j (val P.toMaze i j s)).map fun c => Op.acquire (lockOf i j c)) ++
    (P.left i j (val P.toMaze i j s)).map fun c => Op.release (lockOf i j c)

/-- The lock word of thread `i`. -/
def word (i : Θ) : List (Op (Θ × Θ × Fin N)) :=
  ((P.steps i).zipIdx.map fun js => P.block i js.1 js.2).flatten

/-- The lock program of the product maze. -/
def realize : Θ → List (Op (Θ × Θ × Fin N)) :=
  fun i => P.word i

/-- Letters in the first `t` blocks of thread `i`. -/
def boundary (i : Θ) (t : ℕ) : ℕ :=
  (((P.steps i).zipIdx.take t).map fun js => (P.block i js.1 js.2).length).sum

/-! ## Locks of products -/

section Locks

/-- `lockOf i` is injective in the partner and the product. -/
theorem lockOf_inj {i j j' : Θ} {c c' : Fin N} (h : lockOf i j c = lockOf i j' c') :
    j = j' ∧ c = c' := by
  unfold lockOf at h
  split_ifs at h with h1 h2 h2 <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨h₁, h₂, h₃⟩ := h
  · exact ⟨h₂, h₃⟩
  · exact absurd (le_of_eq h₁) h2
  · exact absurd (le_of_eq h₁.symm) h1
  · exact ⟨h₁, h₃⟩

/-- The two names of a lock. -/
theorem lockOf_swap {i j : Θ} (c : Fin N) (hij : i ≠ j) : lockOf i j c = lockOf j i c := by
  unfold lockOf
  split_ifs with h1 h2 h2
  · exact absurd (le_antisymm h1 h2) hij
  · rfl
  · rfl
  · exact absurd (le_total i j) (by simp [h1, h2])

/-- A lock of `m` that is a lock of another thread `i` names `i` as the partner of `m`. -/
theorem lockOf_cross {m i j j' : Θ} {c c' : Fin N} (h : lockOf m j' c = lockOf i j c')
    (hm : m ≠ i) : m = j ∧ j' = i ∧ c = c' := by
  unfold lockOf at h
  split_ifs at h with h1 h2 h2 <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨h₁, h₂, h₃⟩ := h
  · exact absurd h₁ hm
  · exact ⟨h₁, h₂, h₃⟩
  · exact ⟨h₂, h₁, h₃⟩
  · exact absurd h₂ hm

/-- A lock of two distinct threads names them in order. -/
private theorem lockOf_lt {i j : Θ} (c : Fin N) (hij : j ≠ i) :
    (lockOf i j c).1 < (lockOf i j c).2.1 ∧ ((lockOf i j c).1 = i ∨ (lockOf i j c).2.1 = i) := by
  unfold lockOf
  split_ifs with h
  · exact ⟨lt_of_le_of_ne h (Ne.symm hij), Or.inl rfl⟩
  · exact ⟨lt_of_not_ge h, Or.inr rfl⟩

/-- In a list without repetition, the entry at `r` is not among the first `r`. -/
private theorem getElem_not_mem_take {α : Type*} {L : List α} (hn : L.Nodup) {r : ℕ}
    (hr : r < L.length) : L[r] ∉ L.take r := by
  intro h
  obtain ⟨t, ht, he⟩ := List.getElem_of_mem h
  rw [List.getElem_take] at he
  have := (List.Nodup.getElem_inj_iff hn).mp he
  rw [List.length_take] at ht
  omega

end Locks

/-! ## Counters and sides -/

section Sides

variable {P}

private theorem bad_iff {i j : Θ} {p q : ℕ} :
    P.toMaze.bad i j p q ↔ ∃ c, P.side i j c p = true ∧ P.side j i c q = true :=
  Iff.rfl

private theorem steps_toMaze : P.toMaze.steps = P.steps := rfl

theorem mem_entered {i j : Θ} {p : ℕ} {c : Fin N} :
    c ∈ P.entered i j p ↔ P.side i j c (p + 1) = true ∧ P.side i j c p = false := by
  simp [entered]

private theorem mem_left {i j : Θ} {p : ℕ} {c : Fin N} :
    c ∈ P.left i j p ↔ P.side i j c p = true ∧ P.side i j c (p + 1) = false := by
  simp [left]

private theorem entered_nodup (i j : Θ) (p : ℕ) : (P.entered i j p).Nodup :=
  (List.nodup_finRange N).filter _

private theorem left_nodup (i j : Θ) (p : ℕ) : (P.left i j p).Nodup :=
  (List.nodup_finRange N).filter _

private theorem val_zero (i j : Θ) : val P.toMaze i j 0 = 0 := by
  simp [val]

private theorem val_self {i j : Θ} {s : ℕ} (hj : (P.steps i)[s]? = some j) :
    val P.toMaze i j (s + 1) = val P.toMaze i j s + 1 :=
  val_step_self P.toMaze hj

private theorem val_ne {i j j' : Θ} {s : ℕ} (hj : (P.steps i)[s]? = some j) (hne : j' ≠ j) :
    val P.toMaze i j' (s + 1) = val P.toMaze i j' s :=
  val_step_ne P.toMaze hj hne

private theorem val_succ_none {i j : Θ} {s : ℕ} (h : (P.steps i)[s]? = none) :
    val P.toMaze i j (s + 1) = val P.toMaze i j s := by
  simp [val, steps_toMaze, List.take_add_one, h]

private theorem val_length (i j : Θ) :
    val P.toMaze i j (P.steps i).length = (P.steps i).count j := by
  simp [val, steps_toMaze]

theorem ne_step {i j : Θ} {s : ℕ} (hj : (P.steps i)[s]? = some j) : i ≠ j :=
  fun h => P.irrefl i (by subst h; exact List.mem_of_getElem? hj)

end Sides

/-! ## Blocks and held sets -/

section Blocks

/-- The locks that step `s` of thread `i` acquires; none past the end of the word. -/
def acqs (i : Θ) (s : ℕ) : List (Θ × Θ × Fin N) :=
  match (P.steps i)[s]? with
  | some j => (P.entered i j (val P.toMaze i j s)).map (lockOf i j)
  | none => []

/-- The locks that step `s` of thread `i` releases; none past the end of the word. -/
def rels (i : Θ) (s : ℕ) : List (Θ × Θ × Fin N) :=
  match (P.steps i)[s]? with
  | some j => (P.left i j (val P.toMaze i j s)).map (lockOf i j)
  | none => []

/-- Block `s` of thread `i`, empty past the end of the word. -/
def blk (i : Θ) (s : ℕ) : List (Op (Θ × Θ × Fin N)) :=
  (acqs P i s).map Op.acquire ++ (rels P i s).map Op.release

/-- The first `s` blocks of thread `i`. -/
def pre (i : Θ) (s : ℕ) : List (Op (Θ × Θ × Fin N)) :=
  ((List.range s).map (blk P i)).flatten

variable {P}

theorem acqs_of {i j : Θ} {s : ℕ} (hj : (P.steps i)[s]? = some j) :
    acqs P i s = (P.entered i j (val P.toMaze i j s)).map (lockOf i j) := by
  simp [acqs, hj]

private theorem rels_of {i j : Θ} {s : ℕ} (hj : (P.steps i)[s]? = some j) :
    rels P i s = (P.left i j (val P.toMaze i j s)).map (lockOf i j) := by
  simp [rels, hj]

theorem acqs_none {i : Θ} {s : ℕ} (h : (P.steps i)[s]? = none) : acqs P i s = [] := by
  simp [acqs, h]

private theorem rels_none {i : Θ} {s : ℕ} (h : (P.steps i)[s]? = none) : rels P i s = [] := by
  simp [rels, h]

private theorem blk_none {i : Θ} {s : ℕ} (h : (P.steps i).length ≤ s) : blk P i s = [] := by
  have h' := List.getElem?_eq_none h
  simp [blk, acqs_none h', rels_none h']

private theorem blk_of {i j : Θ} {s : ℕ} (hj : (P.steps i)[s]? = some j) :
    blk P i s = P.block i j s := by
  simp [blk, block, acqs_of hj, rels_of hj, List.map_map, Function.comp_def]

private theorem length_blk (i : Θ) (s : ℕ) :
    (blk P i s).length = (acqs P i s).length + (rels P i s).length := by
  simp [blk]

private theorem pre_succ (i : Θ) (s : ℕ) : pre P i (s + 1) = pre P i s ++ blk P i s := by
  simp [pre, List.range_succ]

private theorem word_eq (i : Θ) : P.word i = pre P i (P.steps i).length := by
  unfold word pre
  congr 1
  refine List.ext_getElem (by simp) fun s h1 _ => ?_
  have hs : s < (P.steps i).length := by simpa using h1
  simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_range, zero_add]
  rw [blk_of (List.getElem?_eq_getElem hs)]

private theorem boundary_eq (i : Θ) (t : ℕ) : P.boundary i t = (pre P i t).length := by
  induction t with
  | zero => simp [boundary, pre]
  | succ t ih =>
    rw [pre_succ, List.length_append, ← ih, boundary, boundary, List.take_add_one,
      List.map_append, List.sum_append, List.getElem?_zipIdx]
    cases hs : (P.steps i)[t]? with
    | none => simp [blk_none (List.getElem?_eq_none_iff.mp hs)]
    | some j => simp [blk_of hs]

private theorem pre_prefix (i : Θ) {s t : ℕ} (h : s ≤ t) :
    ∃ u, pre P i t = pre P i s ++ u := by
  induction t, h using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ t _ ih =>
    obtain ⟨u, hu⟩ := ih
    exact ⟨u ++ blk P i t, by rw [pre_succ, hu, List.append_assoc]⟩

theorem pre_stable (i : Θ) {s : ℕ} (h : (P.steps i).length ≤ s) :
    pre P i s = P.word i := by
  induction s, h using Nat.le_induction with
  | base => exact (word_eq i).symm
  | succ s hs ih => rw [pre_succ, ih, blk_none hs, List.append_nil]

private theorem word_split (i : Θ) (s : ℕ) : ∃ u, P.word i = pre P i s ++ blk P i s ++ u := by
  obtain ⟨u, hu⟩ := pre_prefix (P := P) i (le_max_left (s + 1) (P.steps i).length)
  rw [pre_stable i (le_max_right _ _), pre_succ] at hu
  exact ⟨u, hu⟩

private theorem take_word (i : Θ) {s r : ℕ} (hr : r ≤ (blk P i s).length) :
    (P.word i).take ((pre P i s).length + r) = pre P i s ++ (blk P i s).take r := by
  obtain ⟨u, hu⟩ := word_split (P := P) i s
  rw [hu, List.append_assoc, List.take_append, List.take_of_length_le (by omega),
    List.take_append, Nat.add_sub_cancel_left, Nat.sub_eq_zero_of_le hr, List.take_zero,
    List.append_nil]

private theorem getElem_word (i : Θ) {s r : ℕ} (hr : r < (blk P i s).length) :
    (P.realize i)[(pre P i s).length + r]? = (blk P i s)[r]? := by
  obtain ⟨u, hu⟩ := word_split (P := P) i s
  rw [realize, hu, List.append_assoc, List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left, List.getElem?_append_left hr]

theorem length_pre_le (i : Θ) (s : ℕ) : (pre P i s).length ≤ (P.realize i).length := by
  obtain ⟨u, hu⟩ := word_split (P := P) i s
  rw [realize, hu]
  simp only [List.length_append]
  omega

private theorem foldl_acquire {L : Type*} [DecidableEq L] (H : Finset L) (xs : List L) :
    (xs.map Op.acquire).foldl record H = H ∪ xs.toFinset := by
  induction xs generalizing H with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.foldl_cons, ih, List.toFinset_cons, Finset.union_insert]
    exact Finset.insert_union _ _ _

private theorem foldl_release {L : Type*} [DecidableEq L] (H : Finset L) (xs : List L) :
    (xs.map Op.release).foldl record H = H \ xs.toFinset := by
  induction xs generalizing H with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.foldl_cons, ih, List.toFinset_cons, Finset.sdiff_insert]
    exact Finset.erase_sdiff_comm _ _ _

private theorem held_pre_succ (i : Θ) (s : ℕ) :
    held (pre P i (s + 1)) =
      (held (pre P i s) ∪ (acqs P i s).toFinset) \ (rels P i s).toFinset := by
  rw [pre_succ, held, List.foldl_append, blk, List.foldl_append, foldl_acquire, foldl_release]
  rfl

theorem H_acq (i : Θ) {s r : ℕ} (hr : r ≤ (acqs P i s).length) :
    Grid.H P.realize i ((pre P i s).length + r) =
      held (pre P i s) ∪ ((acqs P i s).take r).toFinset := by
  have hb : r ≤ (blk P i s).length := by rw [length_blk]; omega
  rw [Grid.H, realize, take_word i hb, held, List.foldl_append, blk, List.take_append,
    List.length_map, Nat.sub_eq_zero_of_le hr, List.take_zero, List.append_nil, ← List.map_take,
    foldl_acquire]
  rfl

private theorem H_rel (i : Θ) {s r : ℕ} (hr : r ≤ (rels P i s).length) :
    Grid.H P.realize i ((pre P i s).length + (acqs P i s).length + r) =
      (held (pre P i s) ∪ (acqs P i s).toFinset) \ ((rels P i s).take r).toFinset := by
  have hb : (acqs P i s).length + r ≤ (blk P i s).length := by rw [length_blk]; omega
  rw [Nat.add_assoc, Grid.H, realize, take_word i hb, held, List.foldl_append, blk,
    List.take_append, List.length_map, List.take_of_length_le (by simp), Nat.add_sub_cancel_left,
    List.foldl_append, ← List.map_take, foldl_acquire, foldl_release]
  rfl

theorem get_acq (i : Θ) {s r : ℕ} (hr : r < (acqs P i s).length) :
    (P.realize i)[(pre P i s).length + r]? = some (.acquire (acqs P i s)[r]) := by
  have hb : r < (blk P i s).length := by rw [length_blk]; omega
  rw [getElem_word i hb, blk, List.getElem?_append_left (by simpa using hr)]
  simp

theorem get_rel (i : Θ) {s r : ℕ} (hr : r < (rels P i s).length) :
    (P.realize i)[(pre P i s).length + (acqs P i s).length + r]? =
      some (.release (rels P i s)[r]) := by
  have hb : (acqs P i s).length + r < (blk P i s).length := by rw [length_blk]; omega
  rw [Nat.add_assoc, getElem_word i hb, blk, List.getElem?_append_right (by simp)]
  simp

/-- After `s` blocks thread `i` holds exactly the products its counters lie in. -/
theorem mem_held_pre {i : Θ} {s : ℕ} {l : Θ × Θ × Fin N} :
    l ∈ held (pre P i s) ↔
      ∃ j c, P.side i j c (val P.toMaze i j s) = true ∧ l = lockOf i j c := by
  induction s with
  | zero => simp [pre, held, val_zero, P.zero_free]
  | succ s ih =>
    rw [held_pre_succ, Finset.mem_sdiff, Finset.mem_union, ih, List.mem_toFinset,
      List.mem_toFinset]
    cases hs : (P.steps i)[s]? with
    | none =>
      rw [acqs_none hs, rels_none hs]
      simp only [List.not_mem_nil, or_false, not_false_eq_true, and_true, val_succ_none hs]
    | some j₀ =>
      rw [acqs_of hs, rels_of hs]
      constructor
      · rintro ⟨⟨j, c, hc, rfl⟩ | hl, hn⟩
        · by_cases hj : j = j₀
          · subst hj
            refine ⟨j, c, ?_, rfl⟩
            rw [val_self hs]
            cases h2 : P.side i j c (val P.toMaze i j s + 1) with
            | true => rfl
            | false => exact absurd (List.mem_map.mpr ⟨c, mem_left.mpr ⟨hc, h2⟩, rfl⟩) hn
          · exact ⟨j, c, by rwa [val_ne hs hj], rfl⟩
        · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hl
          exact ⟨j₀, c, by rw [val_self hs]; exact (mem_entered.mp hc).1, rfl⟩
      · rintro ⟨j, c, hc, rfl⟩
        by_cases hj : j = j₀
        · subst hj
          rw [val_self hs] at hc
          refine ⟨?_, fun hm => ?_⟩
          · cases h0 : P.side i j c (val P.toMaze i j s) with
            | true => exact Or.inl ⟨j, c, h0, rfl⟩
            | false => exact Or.inr (List.mem_map.mpr ⟨c, mem_entered.mpr ⟨hc, h0⟩, rfl⟩)
          · obtain ⟨c', hc', h⟩ := List.mem_map.mp hm
            obtain ⟨-, rfl⟩ := lockOf_inj h
            rw [(mem_left.mp hc').2] at hc
            exact Bool.false_ne_true hc
        · rw [val_ne hs hj] at hc
          refine ⟨Or.inl ⟨j, c, hc, rfl⟩, fun hm => ?_⟩
          obtain ⟨c', -, h⟩ := List.mem_map.mp hm
          exact hj (lockOf_inj h).1.symm

/-- A block releases only locks held before it. -/
private theorem rels_sub_held (i : Θ) (s : ℕ) :
    ∀ x ∈ rels P i s, x ∈ held (pre P i s) := by
  intro x hx
  cases hs : (P.steps i)[s]? with
  | none => simp [rels_none hs] at hx
  | some j =>
    rw [rels_of hs] at hx
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    exact mem_held_pre.mpr ⟨j, c, (mem_left.mp hc).1, rfl⟩

/-- A block acquires no lock held before it. -/
private theorem acqs_disjoint_held (i : Θ) (s : ℕ) :
    ∀ x ∈ acqs P i s, x ∉ held (pre P i s) := by
  intro x hx hh
  cases hs : (P.steps i)[s]? with
  | none => simp [acqs_none hs] at hx
  | some j =>
    rw [acqs_of hs] at hx
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j', c', h', heq⟩ := mem_held_pre.mp hh
    obtain ⟨rfl, rfl⟩ := lockOf_inj heq
    rw [(mem_entered.mp hc).2] at h'
    exact Bool.false_ne_true h'

private theorem acqs_nodup (i : Θ) (s : ℕ) : (acqs P i s).Nodup := by
  cases hs : (P.steps i)[s]? with
  | none => simp [acqs_none hs]
  | some j =>
    rw [acqs_of hs]
    exact (entered_nodup i j _).map fun a b h => (lockOf_inj h).2

private theorem rels_nodup (i : Θ) (s : ℕ) : (rels P i s).Nodup := by
  cases hs : (P.steps i)[s]? with
  | none => simp [rels_none hs]
  | some j =>
    rw [rels_of hs]
    exact (left_nodup i j _).map fun a b h => (lockOf_inj h).2

/-- Every operation of the first blocks of `i` names a lock of `i` and a partner. -/
private theorem names_pre {i : Θ} {s : ℕ} {o : Op (Θ × Θ × Fin N)} (h : o ∈ pre P i s) :
    ∃ j c, j ≠ i ∧ (o = .acquire (lockOf i j c) ∨ o = .release (lockOf i j c)) := by
  obtain ⟨b, hb, ho⟩ := List.mem_flatten.mp h
  obtain ⟨t, -, rfl⟩ := List.mem_map.mp hb
  cases ht : (P.steps i)[t]? with
  | none => simp [blk, acqs_none ht, rels_none ht] at ho
  | some j =>
    have hji : j ≠ i := Ne.symm (ne_step ht)
    rw [blk, acqs_of ht, rels_of ht] at ho
    rcases List.mem_append.mp ho with ho | ho
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ho
      obtain ⟨c, -, rfl⟩ := List.mem_map.mp hl
      exact ⟨j, c, hji, Or.inl rfl⟩
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ho
      obtain ⟨c, -, rfl⟩ := List.mem_map.mp hl
      exact ⟨j, c, hji, Or.inr rfl⟩

/-- Along blocks that acquire nothing, from the start, no counter lies in a product. -/
private theorem side_false_of_nil {i : Θ} {b : ℕ} (h : ∀ t < b, acqs P i t = []) (j : Θ)
    (c : Fin N) : P.side i j c (val P.toMaze i j b) = false := by
  induction b with
  | zero => rw [val_zero]; exact P.zero_free i j c
  | succ b ih =>
    have ih' := ih fun t ht => h t (by omega)
    cases hs : (P.steps i)[b]? with
    | none => rw [val_succ_none hs]; exact ih'
    | some j₀ =>
      by_cases hj : j = j₀
      · subst hj
        rw [val_self hs]
        have hn := h b (by omega)
        rw [acqs_of hs, List.map_eq_nil_iff] at hn
        cases hc : P.side i j c (val P.toMaze i j b + 1) with
        | false => rfl
        | true =>
          have hm : c ∈ P.entered i j (val P.toMaze i j b) := mem_entered.mpr ⟨hc, ih'⟩
          rw [hn] at hm
          simp at hm
      · rw [val_ne hs hj]; exact ih'

end Blocks

/-! ## Checks along a word -/

section Along

variable {L : Type*} [DecidableEq L]

private theorem along_append (ok : Finset L → Op L → Prop) (H : Finset L) (u v : List (Op L)) :
    Along ok H (u ++ v) ↔ Along ok H u ∧ Along ok (u.foldl record H) v := by
  induction u generalizing H with
  | nil => simp [Along]
  | cons op u ih => simp only [List.cons_append, Along, ih, List.foldl_cons, and_assoc]

private theorem along_release_acq (H : Finset L) (xs : List L) :
    Along releaseOk H (xs.map Op.acquire) := by
  induction xs generalizing H with
  | nil => trivial
  | cons x xs ih => exact ⟨trivial, ih _⟩

private theorem along_release_rel {H : Finset L} {xs : List L} (hn : xs.Nodup)
    (hs : ∀ x ∈ xs, x ∈ H) : Along releaseOk H (xs.map Op.release) := by
  induction xs generalizing H with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨hx, hn⟩ := List.nodup_cons.mp hn
    refine ⟨hs x List.mem_cons_self, ih hn fun y hy => ?_⟩
    exact Finset.mem_erase.mpr ⟨fun h => hx (h ▸ hy), hs y (List.mem_cons_of_mem _ hy)⟩

end Along

/-- The words release only locks they hold. -/
private theorem wf_word : WF P.realize := by
  rw [wf_iff]
  intro i
  rw [realize, word_eq]
  suffices h : ∀ s, Along releaseOk ∅ (pre P i s) from h _
  intro s
  induction s with
  | zero => simp [pre, Along]
  | succ s ih =>
    rw [pre_succ, along_append, blk, along_append, foldl_acquire]
    exact ⟨ih, along_release_acq _ _, along_release_rel (rels_nodup i s) fun x hx =>
      Finset.mem_union_left _ (rels_sub_held i s x hx)⟩

/-! ## Committed blocks -/

section Commit

/-- The position after the acquires of block `t`. -/
def gate (i : Θ) (t : ℕ) : ℕ :=
  (pre P i t).length + (acqs P i t).length

/-- At position `x` of thread `i` the first `m` blocks are committed: their acquires are done,
and those of the next block are not. -/
def Commit (i : Θ) (x m : ℕ) : Prop :=
  m ≤ (P.steps i).length ∧ (∀ t < m, gate P i t ≤ x) ∧
    (m < (P.steps i).length → x < gate P i m)

variable {P}

theorem length_pre_succ (i : Θ) (t : ℕ) :
    (pre P i (t + 1)).length = gate P i t + (rels P i t).length := by
  rw [pre_succ, List.length_append, length_blk, gate]
  omega

private theorem gate_mono (i : Θ) {t t' : ℕ} (h : t ≤ t') : gate P i t ≤ gate P i t' := by
  induction t', h using Nat.le_induction with
  | base => exact le_rfl
  | succ t' _ ih =>
    have h1 := length_pre_succ (P := P) i t'
    have h2 : gate P i (t' + 1) = (pre P i (t' + 1)).length + (acqs P i (t' + 1)).length := rfl
    omega

private theorem commit_exists (i : Θ) (x : ℕ) : ∃ m, Commit P i x m := by
  classical
  have hex : ∃ m, (P.steps i).length ≤ m ∨ x < gate P i m := ⟨_, Or.inl le_rfl⟩
  refine ⟨Nat.find hex, Nat.find_min' hex (Or.inl le_rfl), fun t ht => ?_, fun h => ?_⟩
  · have := Nat.find_min hex ht
    exact not_lt.mp fun h => this (Or.inr h)
  · exact (Nat.find_spec hex).resolve_left (by omega)

private theorem commit_le {i : Θ} {x m m' : ℕ} (h : Commit P i x m)
    (h' : Commit P i (x + 1) m') : m ≤ m' := by
  refine le_of_not_gt fun hlt => ?_
  have h1 := h.2.1 m' hlt
  have h2 := h'.2.2 (by have := h.1; omega)
  omega

private theorem commit_gate {i : Θ} {x m m' b : ℕ} (h : Commit P i x m)
    (h' : Commit P i (x + 1) m') (hb : m ≤ b) (hb' : b < m') :
    b < (P.steps i).length ∧ gate P i b = x + 1 := by
  have hn : b < (P.steps i).length := by have := h'.1; omega
  refine ⟨hn, le_antisymm (h'.2.1 b hb') ?_⟩
  have h1 := h.2.2 (by omega)
  have h2 := gate_mono (P := P) i hb
  omega

theorem H_pre (i : Θ) (s : ℕ) :
    Grid.H P.realize i (pre P i s).length = held (pre P i s) := by
  simpa using H_acq (P := P) i (s := s) (Nat.zero_le _)

theorem enabled_of_release {f : Θ → ℕ} {i : Θ} {l : Θ × Θ × Fin N}
    (h : (P.realize i)[f i]? = some (.release l)) : Grid.Enabled P.realize f i := by
  simp only [Grid.Enabled, h]
  exact wf_word P i _ l _ (by rw [← Grid.drop_of_getElem? h, List.take_append_drop])

/-- At a committed position, the thread holds every lock of its committed values. -/
private theorem held_sub_H {i : Θ} {x m : ℕ} (hc : Commit P i x m)
    (hx : x ≤ (P.realize i).length) : held (pre P i m) ⊆ Grid.H P.realize i x := by
  intro l hl
  by_cases hlt : x < (pre P i m).length
  · obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := by
      cases m with
      | zero => simp [pre] at hlt
      | succ t => exact ⟨t, rfl⟩
    have hg := hc.2.1 t (Nat.lt_succ_self t)
    rw [length_pre_succ] at hlt
    have hr : x - gate P i t ≤ (rels P i t).length := by omega
    have hx' : x = (pre P i t).length + (acqs P i t).length + (x - gate P i t) := by
      unfold gate at hg ⊢
      omega
    rw [held_pre_succ, Finset.mem_sdiff] at hl
    rw [hx', H_rel i hr, Finset.mem_sdiff]
    exact ⟨hl.1, fun h => hl.2 (List.mem_toFinset.mpr
      (List.mem_of_mem_take (List.mem_toFinset.mp h)))⟩
  · have hr : x - (pre P i m).length ≤ (acqs P i m).length := by
      by_cases hm : m < (P.steps i).length
      · have := hc.2.2 hm
        unfold gate at this
        omega
      · rw [pre_stable i (by omega)]
        rw [realize] at hx
        omega
    have hx' : x = (pre P i m).length + (x - (pre P i m).length) := by omega
    rw [hx', H_acq i hr]
    exact Finset.mem_union_left _ hl

/-- Within its first `c` blocks, a thread holds every lock of its committed values capped at
`c`. -/
private theorem held_sub_H_cap {i : Θ} {x m c : ℕ} (hc : Commit P i x m)
    (hx : x ≤ (pre P i c).length) : held (pre P i (min m c)) ⊆ Grid.H P.realize i x := by
  by_cases hmc : m ≤ c
  · rw [min_eq_left hmc]
    exact held_sub_H hc (hx.trans (length_pre_le i c))
  · have h1 := hc.2.1 c (by omega)
    have hx' : x = (pre P i c).length := by
      unfold gate at h1
      omega
    rw [min_eq_right (by omega), hx', H_pre]

/-- A step whose changed pair is not excluded is a coarse step. -/
private theorem cStep_update {k : Θ → ℕ} {i j : Θ} {b : ℕ} (hj : (P.steps i)[b]? = some j)
    (hbad : ¬P.toMaze.bad i j (val P.toMaze i j b + 1) (val P.toMaze j i (k j))) :
    CStep P.toMaze (Function.update k i b) (Function.update k i (b + 1)) := by
  refine ⟨i, ⟨j, ?_, ?_⟩, ?_⟩
  · rw [Function.update_self]
    exact hj
  · rwa [Function.update_self, Function.update_of_ne (ne_step hj).symm]
  · rw [Function.update_self, Function.update_idem]

/-- An enabled thread makes a grid step. -/
private theorem gStep_update {k : Θ → ℕ} {i : Θ} {x : ℕ}
    (h : Grid.Enabled P.realize (Function.update k i x) i) :
    Grid.Step P.realize (Function.update k i x) (Function.update k i (x + 1)) :=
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

/-- Fine to coarse, capped: while each thread stays within its first `c` blocks, the committed
vector capped at `c` is reached. -/
theorem cReach_commit_cap [Finite Θ] (c : Θ → ℕ) {f : Θ → ℕ}
    (hf : Grid.GReach P.realize f) (hfc : ∀ i, f i ≤ (pre P i (c i)).length) :
    ∃ κ, CReach P.toMaze κ ∧ ∀ i, ∃ m, Commit P i (f i) m ∧ κ i = min m (c i) := by
  induction hf with
  | refl =>
    choose κ hκ using fun i => commit_exists (P := P) i 0
    refine ⟨fun i => min (κ i) (c i), ?_, fun i => ⟨κ i, hκ i, rfl⟩⟩
    haveI := Fintype.ofFinite Θ
    suffices h : ∀ S : Finset Θ, CReach P.toMaze fun m => if m ∈ S then min (κ m) (c m) else 0 by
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
        have hb : b < (P.steps a).length := by have := (hκ a).1; omega
        obtain ⟨j, hj⟩ : ∃ j, (P.steps a)[b]? = some j := ⟨_, List.getElem?_eq_getElem hb⟩
        refine cStep_update hj fun hbad => ?_
        obtain ⟨d, h1, -⟩ := bad_iff.mp hbad
        rw [← val_self hj] at h1
        have hnil : ∀ t < b + 1, acqs P a t = [] := fun t ht => by
          have := (hκ a).2.1 t (by omega)
          unfold gate at this
          exact List.length_eq_zero_iff.mp (by omega)
        rw [side_false_of_nil hnil j d] at h1
        exact Bool.false_ne_true h1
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
    have hgc : ∀ n, g n ≤ (pre P n (c n)).length := fun n => by
      have := hfc n
      by_cases hn : n = i
      · subst hn
        rw [Function.update_self] at this
        omega
      · rwa [Function.update_of_ne hn] at this
    obtain ⟨κ, hκ, hc⟩ := ih hgc
    choose μ hμ hκμ using hc
    obtain ⟨m', hm'⟩ := commit_exists (P := P) i (g i + 1)
    have hL := Grid.legal_of_gReach (hg.tail ⟨i, he, rfl⟩)
    refine ⟨Function.update κ i (min m' (c i)), rtg_update hκ ?_ fun b hb1 hb2 => ?_,
      fun n => ?_⟩
    · rw [hκμ i]
      exact min_le_min_right _ (commit_le (hμ i) hm')
    · have hb1' : μ i ≤ b := by
        rw [hκμ i] at hb1
        omega
      obtain ⟨hb, hgate⟩ := commit_gate (hμ i) hm' hb1' (lt_of_lt_of_le hb2 (min_le_left _ _))
      obtain ⟨j, hj⟩ : ∃ j, (P.steps i)[b]? = some j := ⟨_, List.getElem?_eq_getElem hb⟩
      refine cStep_update hj fun hbad => ?_
      have hij := ne_step hj
      obtain ⟨d, h1, h2⟩ := bad_iff.mp hbad
      rw [← val_self hj] at h1
      have hi : lockOf i j d ∈ Grid.H P.realize i (Function.update g i (g i + 1) i) := by
        rw [Function.update_self, ← hgate, gate, H_acq i le_rfl, List.take_length]
        have hm : lockOf i j d ∈ held (pre P i (b + 1)) := mem_held_pre.mpr ⟨j, d, h1, rfl⟩
        rw [held_pre_succ] at hm
        exact Finset.sdiff_subset hm
      have hj' : lockOf i j d ∈ Grid.H P.realize j (Function.update g i (g i + 1) j) := by
        rw [Function.update_of_ne hij.symm, lockOf_swap _ hij]
        refine held_sub_H_cap (hμ j) (hgc j) ?_
        rw [← hκμ j]
        exact mem_held_pre.mpr ⟨i, d, h2, rfl⟩
      exact Finset.disjoint_left.mp (hL.2 i j hij) hi hj'
    · by_cases hn : n = i
      · subst hn
        exact ⟨m', by simpa using hm', by simp⟩
      · exact ⟨μ n, by simpa [Function.update_of_ne hn] using hμ n,
          by simpa [Function.update_of_ne hn] using hκμ n⟩

/-- At the end of its first `t` blocks, inside the word, a thread has committed at least `t`
blocks. -/
private theorem le_of_commit_pre {i : Θ} {t m : ℕ} (ht : t ≤ (P.steps i).length)
    (hc : Commit P i (pre P i t).length m) : t ≤ m := by
  refine le_of_not_gt fun hlt => ?_
  have h1 := hc.2.2 (by omega)
  have h2 := length_pre_succ (P := P) i m
  obtain ⟨u, hu⟩ := pre_prefix (P := P) i (show m + 1 ≤ t by omega)
  have h3 := congrArg List.length hu
  rw [List.length_append] at h3
  omega

/-- An acquire of a block is not held by its own thread. -/
theorem acq_fresh (i : Θ) {s r : ℕ} (hr : r < (acqs P i s).length) :
    (acqs P i s)[r] ∉ Grid.H P.realize i ((pre P i s).length + r) := by
  rw [H_acq i hr.le, Finset.mem_union, List.mem_toFinset]
  rintro (h | h)
  · exact acqs_disjoint_held i s _ (List.getElem_mem hr) h
  · exact getElem_not_mem_take (acqs_nodup i s) hr h

/-- An acquire of an enabled coarse step is not held by another thread at its boundary. -/
private theorem acq_free {k : Θ → ℕ} {i j m : Θ} (hj : (P.steps i)[k i]? = some j)
    (hbad : ¬P.toMaze.bad i j (val P.toMaze i j (k i) + 1) (val P.toMaze j i (k j)))
    (hmi : m ≠ i) {l : Θ × Θ × Fin N} (hl : l ∈ acqs P i (k i)) :
    l ∉ held (pre P m (k m)) := by
  intro hm
  rw [acqs_of hj] at hl
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hl
  obtain ⟨j', d', hs, heq⟩ := mem_held_pre.mp hm
  obtain ⟨rfl, rfl, rfl⟩ := lockOf_cross heq.symm hmi
  exact hbad (bad_iff.mpr ⟨d', (mem_entered.mp hd).1, hs⟩)

/-- Coarse to fine: a reached coarse vector is reached at block boundaries. -/
theorem gReach_pre {k : Θ → ℕ} (hk : CReach P.toMaze k) :
    Grid.GReach P.realize fun i => (pre P i (k i)).length := by
  induction hk with
  | refl =>
    have h : (fun i => (pre P i ((fun _ : Θ => 0) i)).length) = fun _ => 0 := by
      funext i
      simp [pre]
    rw [h]
    exact Relation.ReflTransGen.refl
  | @tail k k' _ hstep ih =>
    obtain ⟨i, ⟨j, hj, hbad⟩, rfl⟩ := hstep
    have hj' : (P.steps i)[k i]? = some j := hj
    -- The acquires of the block.
    have hA := rtg_update (i := i) (c := (pre P i (k i)).length + (acqs P i (k i)).length) ih
      (by simp) fun x hx1 hx2 => by
        apply gStep_update
        obtain ⟨r, rfl⟩ : ∃ r, x = (pre P i (k i)).length + r :=
          ⟨x - (pre P i (k i)).length, by omega⟩
        have hr : r < (acqs P i (k i)).length := by omega
        have hget := get_acq i hr
        simp only [Grid.Enabled, Function.update_self, hget]
        intro m hm
        by_cases hmi : m = i
        · rw [hmi, Function.update_self] at hm
          exact acq_fresh i hr hm
        · rw [Function.update_of_ne hmi, H_pre] at hm
          exact acq_free hj' hbad hmi (List.getElem_mem hr) hm
    -- The releases of the block.
    have hB := rtg_update (i := i)
      (c := (pre P i (k i)).length + (acqs P i (k i)).length + (rels P i (k i)).length) hA
      (by simp) fun x hx1 hx2 => by
        simp only [Function.update_idem]
        apply gStep_update
        simp only [Function.update_self] at hx1
        obtain ⟨r, rfl⟩ : ∃ r, x = (pre P i (k i)).length + (acqs P i (k i)).length + r :=
          ⟨x - ((pre P i (k i)).length + (acqs P i (k i)).length), by omega⟩
        have hr : r < (rels P i (k i)).length := by omega
        apply enabled_of_release
        rw [Function.update_self]
        exact get_rel i hr
    rw [Function.update_idem] at hB
    have h1 : (fun m => (pre P m (Function.update k i (k i + 1) m)).length) =
        Function.update (fun m => (pre P m (k m)).length) i
          ((pre P i (k i)).length + (acqs P i (k i)).length + (rels P i (k i)).length) := by
      funext m
      by_cases hm : m = i
      · subst hm
        simp only [Function.update_self]
        rw [length_pre_succ, gate]
      · simp [Function.update_of_ne hm]
    rw [h1]
    exact hB

end Commit

/-- Coarse to fine: a reached vector of the maze is reached by the lock program at its
boundary. -/
theorem gReach_boundary {t : Θ → ℕ} (h : CReach P.toMaze t) :
    Grid.GReach P.realize fun i => P.boundary i (t i) := by
  simpa only [boundary_eq] using gReach_pre h

/-- Fine to coarse: a vector inside the words whose boundary the lock program reaches is reached
by the maze. -/
theorem cReach_of_gReach_boundary [Finite Θ] {t : Θ → ℕ}
    (ht : ∀ i, t i ≤ (P.steps i).length)
    (h : Grid.GReach P.realize fun i => P.boundary i (t i)) : CReach P.toMaze t := by
  simp only [boundary_eq] at h
  obtain ⟨κ, hκ, hc⟩ := cReach_commit_cap t h fun _ => le_rfl
  have hκt : κ = t := funext fun i => by
    obtain ⟨m, hm, he⟩ := hc i
    rw [he]
    exact min_eq_right (le_of_commit_pre (ht i) hm)
  rwa [hκt] at hκ

/-- Block-boundary transfer for product mazes. -/
theorem cReach_iff_gReach_boundary [Finite Θ] {t : Θ → ℕ}
    (ht : ∀ i, t i ≤ (P.steps i).length) :
    CReach P.toMaze t ↔ Grid.GReach P.realize fun i => P.boundary i (t i) :=
  ⟨P.gReach_boundary, P.cReach_of_gReach_boundary ht⟩

/-- The words release only locks they hold. -/
theorem wf_realize : WF P.realize :=
  wf_word P

/-- The words end with no lock held. -/
theorem balanced_realize : Balanced P.realize := by
  intro i
  rw [realize, word_eq, Finset.eq_empty_iff_forall_notMem]
  intro l hl
  obtain ⟨j, c, hc, -⟩ := mem_held_pre.mp hl
  rw [val_length, P.last_free] at hc
  exact Bool.false_ne_true hc

/-- A lock in the word of `i` is named by two threads in order, and `i` is one of them. -/
theorem lock_mem_word {i : Θ} {l : Θ × Θ × Fin N}
    (h : Op.acquire l ∈ P.realize i ∨ Op.release l ∈ P.realize i) :
    l.1 < l.2.1 ∧ (l.1 = i ∨ l.2.1 = i) := by
  rw [realize, word_eq] at h
  rcases h with h | h <;> obtain ⟨j, c, hji, ho | ho⟩ := names_pre h <;> cases ho <;>
    exact lockOf_lt c hji

end PMaze

end Minerva.Process.Deadlock.Clock

/-- info: 'Minerva.Process.Deadlock.Clock.PMaze.gReach_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.PMaze.gReach_boundary

/-- info: 'Minerva.Process.Deadlock.Clock.PMaze.cReach_of_gReach_boundary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.PMaze.cReach_of_gReach_boundary

/-- info: 'Minerva.Process.Deadlock.Clock.PMaze.cReach_iff_gReach_boundary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.PMaze.cReach_iff_gReach_boundary

/-- info: 'Minerva.Process.Deadlock.Clock.PMaze.wf_realize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.PMaze.wf_realize

/-- info: 'Minerva.Process.Deadlock.Clock.PMaze.balanced_realize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.PMaze.balanced_realize

/-- info: 'Minerva.Process.Deadlock.Clock.PMaze.lock_mem_word' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.PMaze.lock_mem_word

/-- info: 'Minerva.Process.Deadlock.Clock.PMaze.lockOf_inj' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.PMaze.lockOf_inj

/-- info: 'Minerva.Process.Deadlock.Clock.PMaze.lockOf_swap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.PMaze.lockOf_swap

/-- info: 'Minerva.Process.Deadlock.Clock.PMaze.lockOf_cross' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.PMaze.lockOf_cross

/-- info: 'Minerva.Process.Deadlock.Clock.PMaze.mem_entered' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.PMaze.mem_entered

/-- info: 'Minerva.Process.Deadlock.Clock.PMaze.ne_step' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.PMaze.ne_step

/-- info: 'Minerva.Process.Deadlock.Clock.PMaze.acqs_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.PMaze.acqs_of

/-- info: 'Minerva.Process.Deadlock.Clock.PMaze.acqs_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.PMaze.acqs_none

/-- info: 'Minerva.Process.Deadlock.Clock.PMaze.pre_stable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.PMaze.pre_stable

/-- info: 'Minerva.Process.Deadlock.Clock.PMaze.length_pre_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.PMaze.length_pre_le

/-- info: 'Minerva.Process.Deadlock.Clock.PMaze.H_acq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.PMaze.H_acq

/-- info: 'Minerva.Process.Deadlock.Clock.PMaze.get_acq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.PMaze.get_acq

/-- info: 'Minerva.Process.Deadlock.Clock.PMaze.get_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.PMaze.get_rel

/-- info: 'Minerva.Process.Deadlock.Clock.PMaze.mem_held_pre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.PMaze.mem_held_pre

/-- info: 'Minerva.Process.Deadlock.Clock.PMaze.length_pre_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.PMaze.length_pre_succ

/-- info: 'Minerva.Process.Deadlock.Clock.PMaze.H_pre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.PMaze.H_pre

/-- info: 'Minerva.Process.Deadlock.Clock.PMaze.enabled_of_release' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.PMaze.enabled_of_release

/-- info: 'Minerva.Process.Deadlock.Clock.PMaze.cReach_commit_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.PMaze.cReach_commit_cap

/-- info: 'Minerva.Process.Deadlock.Clock.PMaze.acq_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.PMaze.acq_fresh

/-- info: 'Minerva.Process.Deadlock.Clock.PMaze.gReach_pre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.PMaze.gReach_pre
