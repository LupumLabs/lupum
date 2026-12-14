import Cubical.FoundationsPure
import Minerva.Process.Cubes.Forward

/-! # Witness runs: pure lemmas

Facts used by the proofs of `table.reach.witness`, no generated code.

* `sum_le_pos`, `sum_lt_size`: the coordinate sum of a vector of the box is below `size`, so
  `height` does not overflow on admitted inputs.
* `Replays S y x w`: a run to `y` followed by `w` is a run to `x`. `replays_nil`,
  `replays_cons` (one step back from a legal `y` along a positive axis), `replays_origin`.
* `reached_pred`: a reached vector other than `0` has a reached predecessor.
* `TraceInv`: the invariant of the `trace` loop on the cells of the run buffer;
  `traceInv_start`, `traceInv_step`, `traceInv_done`.
* `IsTable`: the guide is the reach table. -/

open Aeneas Aeneas.Std Result
open Minerva.Process.Cubes

namespace cubical

/-! ## Coordinate sums -/

/-- The coordinate sum is at most the cell: every stride is positive. -/
theorem sum_le_pos {K : Usize} (extent : Array Usize K) (x : Fin K.val → ℕ) :
    ∑ i, x i ≤ pos extent x := by
  unfold pos
  refine Finset.sum_le_sum fun i _ => ?_
  exact Nat.le_mul_of_pos_right _ (Finset.prod_pos fun _ _ => Nat.succ_pos _)

/-- In the box the coordinate sum is below `size`. -/
theorem sum_lt_size {K : Usize} {extent : Array Usize K} {x : Fin K.val → ℕ}
    (hx : InBox extent x) : ∑ i, x i < size extent :=
  (sum_le_pos extent x).trans_lt (pos_lt_size hx)

/-- The coordinate sum of an array as a sum over the first `K` places. -/
theorem sum_vert {K : Usize} (v : Array Usize K) :
    ∑ i, vert v i = ∑ j ∈ Finset.range K.val, coord v j :=
  Fin.sum_univ_eq_sum_range (fun j => coord v j) K.val

/-- One step down on a positive axis lowers the coordinate sum by one. -/
theorem sum_down_single {Θ : Type*} [Fintype Θ] [DecidableEq Θ] {v : Θ → ℕ} {i : Θ}
    (hi : 0 < v i) : ∑ j, down v {i} j + 1 = ∑ j, v j := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have h : ∑ j ∈ Finset.univ.erase i, down v {i} j = ∑ j ∈ Finset.univ.erase i, v j :=
    Finset.sum_congr rfl fun j hj => by simp [down, Finset.ne_of_mem_erase hj]
  rw [h]
  simp only [down, Finset.mem_singleton, if_true]
  omega

/-- A coordinate sum of zero is the origin. -/
theorem eq_zero_of_sum {Θ : Type*} [Fintype Θ] {v : Θ → ℕ} (h : ∑ j, v j = 0) : v = 0 := by
  funext j
  exact (Finset.sum_eq_zero_iff.mp h) j (Finset.mem_univ j)

/-! ## Runs replayed backwards -/

section Runs

variable {Θ : Type*} [DecidableEq Θ]

/-- A step on a positive axis from the vector below. -/
theorem vec_append_down {x : Θ → ℕ} {i : Θ} (hi : 0 < x i) {u : List Θ}
    (hu : vec u = down x {i}) : vec (u ++ [i]) = x := by
  funext j
  rw [vec_append, Pi.add_apply, hu]
  by_cases hj : j = i
  · subst hj
    simp [down, vec]
    omega
  · simp [down, vec, hj, Ne.symm hj]

/-- `w` replays from `y` to `x`: a run to `y` followed by `w` is a run to `x`. -/
def Replays (S : VSys Θ) (y x : Θ → ℕ) (w : List Θ) : Prop :=
  ∀ u, IsRun S u → vec u = y → IsRun S (u ++ w) ∧ vec (u ++ w) = x

theorem replays_nil (S : VSys Θ) (x : Θ → ℕ) : Replays S x x [] :=
  fun u hu hv => by simpa using ⟨hu, hv⟩

/-- One step back from a legal `y` along a positive axis `i`. -/
theorem replays_cons {S : VSys Θ} {y x : Θ → ℕ} {w : List Θ} {i : Θ} (hl : S.legal y)
    (hi : 0 < y i) (h : Replays S y x w) : Replays S (down y {i}) x (i :: w) := by
  intro u hu hv
  have hv' : vec (u ++ [i]) = y := vec_append_down hi hv
  have hr : IsRun S (u ++ [i]) := isRun_append_singleton.mpr ⟨hu, hv' ▸ hl⟩
  simpa using h (u ++ [i]) hr hv'

theorem isRun_nil {S : VSys Θ} (hl : S.legal 0) : IsRun S [] := by
  intro u hu
  simp only [List.inits, List.mem_singleton] at hu
  subst hu
  rw [vec_nil]
  exact hl

/-- At a legal origin a replayed word is a run. -/
theorem replays_origin {S : VSys Θ} {x : Θ → ℕ} {w : List Θ} (hl : S.legal 0)
    (h : Replays S 0 x w) : IsRun S w ∧ vec w = x := by
  simpa using h [] (isRun_nil hl) vec_nil

theorem legal_of_reached {S : VSys Θ} {x : Θ → ℕ} (h : Reached S x) : S.legal x := by
  obtain ⟨r, hr, rfl⟩ := h
  exact isRun_legal hr

/-- A reached vector other than the origin has a reached predecessor: cut the last step. -/
theorem reached_pred {S : VSys Θ} {x : Θ → ℕ} (h : Reached S x) (hx : x ≠ 0) :
    ∃ i, 0 < x i ∧ Reached S (down x {i}) := by
  obtain ⟨r, hr, rfl⟩ := h
  rcases List.eq_nil_or_concat r with h0 | ⟨u, i, h1⟩
  · subst h0
    exact absurd vec_nil hx
  · rw [List.concat_eq_append] at h1
    subst h1
    refine ⟨i, ?_, u, isRun_of_prefix hr (List.prefix_append _ _), ?_⟩
    · simp [vec]
    · funext j
      by_cases hj : j = i
      · subst hj
        simp [down, vec]
      · simp [down, vec, hj, Ne.symm hj]

end Runs

/-! ## The invariant of `trace` -/

/-- The walk of `trace` stands at `v` with `k` steps left: `v` has coordinate sum `k`, and the
letters in cells `k` to `total` of the buffer replay from `v` to `start`. -/
def TraceInv {K : Usize} (S : VSys (Fin K.val)) (start : Fin K.val → ℕ) (total : ℕ)
    (cells : List ℕ) (v : Fin K.val → ℕ) (k : ℕ) : Prop :=
  ∑ i, v i = k ∧ ∃ w : List (Fin K.val), w.length = total - k ∧
    (cells.drop k).take (total - k) = w.map (fun i => i.val) ∧ Replays S v start w

theorem traceInv_start {K : Usize} (S : VSys (Fin K.val)) (start : Fin K.val → ℕ)
    (cells : List ℕ) : TraceInv S start (∑ i, start i) cells start (∑ i, start i) :=
  ⟨rfl, [], by simp, by simp, replays_nil S start⟩

/-- Writing axis `i` at cell `k` after stepping down from a legal `v`. -/
theorem traceInv_step {K : Usize} {S : VSys (Fin K.val)} {start v : Fin K.val → ℕ}
    {total k : ℕ} {cells : List ℕ} {i : Fin K.val} (h : TraceInv S start total cells v (k + 1))
    (hk : k + 1 ≤ total) (hl : S.legal v) (hi : 0 < v i) (hc : k < cells.length) :
    TraceInv S start total (cells.set k i.val) (down v {i}) k := by
  obtain ⟨hs, w, hw, hcw, hr⟩ := h
  refine ⟨by have := sum_down_single hi; omega, i :: w, by simp [hw]; omega, ?_,
    replays_cons hl hi hr⟩
  have hd : (cells.set k i.val).drop k = i.val :: cells.drop (k + 1) := by
    rw [List.drop_set, if_neg (Nat.lt_irrefl k), Nat.sub_self, List.drop_eq_getElem_cons hc,
      List.set_cons_zero]
  have ht : total - k = (total - (k + 1)) + 1 := by omega
  rw [hd, ht, List.take_succ_cons, hcw, List.map_cons]

/-- At the end of the walk, at a legal origin, the first `total` cells are a run to `start`. -/
theorem traceInv_done {K : Usize} {S : VSys (Fin K.val)} {start v : Fin K.val → ℕ}
    {total : ℕ} {cells : List ℕ} (h : TraceInv S start total cells v 0) (hl : S.legal v) :
    ∃ w : List (Fin K.val), w.length = total ∧ cells.take total = w.map (fun i => i.val) ∧
      IsRun S w ∧ vec w = start := by
  obtain ⟨hs, w, hw, hcw, hr⟩ := h
  have hv : v = 0 := eq_zero_of_sum hs
  subst hv
  refine ⟨w, by simpa using hw, by simpa using hcw, replays_origin hl hr⟩

/-- The guide is the reach table of the denoted system. -/
def IsTable {K : Usize} (extent : Array Usize K) (marks : Slice Bool) (guide : Slice Bool) :
    Prop :=
  guide.val.length = size extent ∧ ∀ y : Fin K.val → ℕ, InBox extent y →
    (guide.val[pos extent y]! = true ↔ Reached (denote extent marks) y)

end cubical

/-- info: 'cubical.sum_le_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.sum_le_pos

/-- info: 'cubical.sum_lt_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.sum_lt_size

/-- info: 'cubical.sum_vert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.sum_vert

/-- info: 'cubical.sum_down_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.sum_down_single

/-- info: 'cubical.eq_zero_of_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms cubical.eq_zero_of_sum

/-- info: 'cubical.vec_append_down' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.vec_append_down

/-- info: 'cubical.replays_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms cubical.replays_nil

/-- info: 'cubical.replays_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.replays_cons

/-- info: 'cubical.isRun_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms cubical.isRun_nil

/-- info: 'cubical.replays_origin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms cubical.replays_origin

/-- info: 'cubical.legal_of_reached' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms cubical.legal_of_reached

/-- info: 'cubical.reached_pred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.reached_pred

/-- info: 'cubical.traceInv_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.traceInv_start

/-- info: 'cubical.traceInv_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.traceInv_step

/-- info: 'cubical.traceInv_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.traceInv_done
