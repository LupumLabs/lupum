import Minerva.Process.Deadlock.Clock.CoverSound

/-!
# A clock and one thread per counter: the products miss every run to the goal

## What the module owns

* `zipIdx_unique`: a position of the check list holds one check.
* `clock_sub`: in a clock plane every product lies inside the pairs excluded by `table`.
* `cy_small`, `mid_bounds`: on a run to the goal a thread whose clock has not moved against it
  is within its last band, and any counter of a thread is within its span of the clock.
* `pair_mid`: on a run to the goal a pair of two counter threads that lies in a product lies in
  a strip: the two sides belong to the same check, because windows are a period apart.
* `mid_avoid`: no pair on a run of `table` to the goal lies in a product.
* `completeP`, `cReachP_goal_iff`: `CReach (tableP n cs).toMaze (goal n cs) ↔ Accepts n cs`.

## Non-claims

`tableP` and `table` do not reach the same vectors: a thread that runs ahead at the origin can
stand in a product whose two sides come from different checks. Such a vector is on no run to
the goal.
-/

namespace Minerva.Process.Deadlock.Clock

open Minerva.Process.Deadlock.Exclusion

variable {k : ℕ} {n : ℕ} {cs : List (Check k)}

theorem zipIdx_unique {ci cj : Check k × ℕ} (hi : ci ∈ cs.zipIdx) (hj : cj ∈ cs.zipIdx)
    (h : ci.2 = cj.2) : ci = cj := by
  obtain ⟨hi1, hi2⟩ := mem_zipIdx_get hi
  obtain ⟨hj1, hj2⟩ := mem_zipIdx_get hj
  refine Prod.ext ?_ h
  rw [← hi2, ← hj2]
  congr 1

/-- In a clock plane every product lies inside the pairs excluded by `table`. -/
theorem clock_sub {t c x y : ℕ} (htk : t ≤ k) (hc : c < 35)
    (hA : ClockA n cs t c x) (hB : ClockB n cs t c y) : BadClock n cs t x y := by
  have hpe := period_eq k n
  have hsp := lead_le_span (k := k) (n := n) htk (le_refl n)
  have hrange : Band k n t x y ∨ OnRow n cs t x y → x ≤ y ∧ y ≤ x + lead k n t n + 1 := by
    rintro (⟨w, hw, h⟩ | ⟨i, _, _, h1, h2⟩)
    · have := lead_mono k n t hw; omega
    · exact ⟨h1, h2⟩
  by_cases h0 : c = 0
  · subst h0
    rw [clockA_zero] at hA
    rw [clockB_zero] at hB
    refine Or.inl ?_
    rintro (h | ⟨i, _, hx, _, _⟩)
    · exact hB (hA ▸ h)
    · have := row_le (k := k) (n := n) (Nat.zero_le i)
      have := row_zero k n
      omega
  by_cases h1 : c = 1
  · subst h1
    rw [clockA_one] at hA
    rw [clockB_one] at hB
    exact Or.inl fun h => by have := hrange h; omega
  by_cases h2 : c < 12
  · rw [clockA_res (by omega) (by omega)] at hA
    rw [clockB_nine (by omega) h2] at hB
    refine Or.inl ?_
    rintro (⟨w, hw, h⟩ | ⟨i, hi, hx, _, _⟩)
    · obtain ⟨m, hm⟩ := lead_ten k n t w; omega
    · exact hA.2 ⟨i, hi, hx⟩
  by_cases h3 : c < 22
  · rw [clockA_res (by omega) h3] at hA
    rw [clockB_two (by omega) h3] at hB
    refine Or.inl ?_
    rintro (⟨w, hw, h⟩ | ⟨i, hi, hx, _, _⟩)
    · obtain ⟨m, hm⟩ := lead_ten k n t w; omega
    · exact hA.2 ⟨i, hi, hx⟩
  by_cases h4 : c = 22
  · subst h4
    rw [clockA_row (by omega) (by omega)] at hA
    rw [clockB_below] at hB
    obtain ⟨i, hi, hx⟩ := hA
    obtain ⟨j, hj, hy⟩ := hB
    refine Or.inl fun h => ?_
    have := hrange h
    rcases Nat.lt_or_ge i j with hlt | hge
    · have := row_lt (k := k) (n := n) hlt; omega
    · have := row_le (k := k) (n := n) hge; omega
  by_cases h5 : c = 23
  · subst h5
    rw [clockA_row (by omega) (by omega)] at hA
    rw [clockB_top] at hB
    obtain ⟨i, hi, hx⟩ := hA
    obtain ⟨j, hj, hy⟩ := hB
    refine Or.inl fun h => ?_
    have := hrange h
    rcases Nat.lt_or_ge j i with hlt | hge
    · have := row_lt (k := k) (n := n) hlt; omega
    · have := row_le (k := k) (n := n) hge; omega
  by_cases h6 : c = 24
  · subst h6
    rw [clockA_exit] at hA
    rw [clockB_exit] at hB
    obtain ⟨i, hi, hx⟩ := hA
    obtain ⟨j, hj, hy1, hy2, hy3⟩ := hB
    refine Or.inl ?_
    rintro (h | ⟨i', hi', hx', _, _⟩)
    · have := hrange (Or.inl h)
      rcases Nat.lt_trichotomy i j with hlt | heq | hgt
      · have := row_lt (k := k) (n := n) hlt; omega
      · subst heq; exact hy3 (hx ▸ h)
      · have := row_lt (k := k) (n := n) hgt; omega
    · rcases Nat.lt_trichotomy i i' with hlt | heq | hgt
      · have := row_lt (k := k) (n := n) hlt; omega
      · subst heq; omega
      · have := row_lt (k := k) (n := n) hgt; omega
  · rw [clockA_un (by omega)] at hA
    rw [clockB_un (by omega)] at hB
    obtain ⟨ci, hmi, hOi, hx⟩ := hA
    obtain ⟨cj, hmj, hOj, hy⟩ := hB
    by_cases hij : ci.2 = cj.2
    · have e : ci = cj := zipIdx_unique hmi hmj hij
      subst e
      exact Or.inr ⟨ci, hmi, hOi.1, hOi.2.1, hOi.2.2.1, hOi.2.2.2, by omega, by omega,
        by omega⟩
    · refine Or.inl fun h => ?_
      have hr := hrange h
      have hwi := win_eq k n ci.2
      have hwj := win_eq k n cj.2
      have hlead := lead_mono k n t hOj.2.2.1
      rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
      · have := row_lt (k := k) (n := n) hlt; omega
      · have := row_lt (k := k) (n := n) hgt; omega

/-- On a run to the goal a thread whose clock has not moved against it is within its last
band. -/
theorem cy_small {σ : Fin (k + 1) → ℕ} (hr : CReach (table n cs) σ)
    (hg : Relation.ReflTransGen (CStep (table n cs)) σ (goal n cs)) {t : Fin (k + 1)}
    (ht : t ≠ 0) (hx : cx n cs σ t = 0) : cy n cs σ t ≤ lead k n t.val n + 2 := by
  revert hr hx
  induction hg using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro _ hx
    exfalso
    unfold cx at hx
    rw [val_goal n cs ht] at hx
    have h1 : gr n cs (0 : Fin (k + 1)) = horizon k n cs.length := by simp [gr]
    have h2 := horizon_eq k n cs.length
    omega
  | @head τ _ hs hg ih =>
    intro hr hx
    have hr' := Relation.ReflTransGen.tail hr hs
    obtain ⟨i, ⟨j, hj, -⟩, rfl⟩ := hs
    rcases cell_step n cs hj ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · by_cases hy : cy n cs τ t = 0
      · omega
      · have hb := fun i => le_of_steps _ hg i
        have hl := (clock_legal n cs hr' hb ht (by omega) (by omega)).1
        rw [h1, h2, hx] at hl
        rcases hl with ⟨w, hw, hw'⟩ | ⟨i', _, hrow, _, _⟩
        · have := lead_mono k n t.val hw; omega
        · have := row_le (k := k) (n := n) (Nat.zero_le i')
          have := row_zero k n
          omega
    · have := ih hr' (by omega); omega
    · have := ih hr' (by omega); omega

/-- On a run to the goal any counter of a thread is within its span of the clock. -/
theorem mid_bounds {σ : Fin (k + 1) → ℕ} (hr : CReach (table n cs) σ)
    (hg : Relation.ReflTransGen (CStep (table n cs)) σ (goal n cs)) {a b : Fin (k + 1)}
    (ha : a ≠ 0) (hba : b ≠ a) :
    cx n cs σ a ≤ val (table n cs) a b (σ a) + 2 ∧
      val (table n cs) a b (σ a) ≤ cx n cs σ a + lead k n a.val n + 3 := by
  have hb := fun j => le_of_steps _ hg j
  have hpos : σ a ≤ rounds k n cs.length a.val * k := by
    have h1 := hb a
    rw [goal_eq] at h1
    exact h1.trans (Nat.mul_le_mul_right k (by have := gr_lt n cs a; omega))
  have h1 := val_near n cs hba hpos
  have h2 := val_near n cs (Ne.symm ha) hpos
  have h3 : cy n cs σ a = val (table n cs) a 0 (σ a) := rfl
  by_cases hx0 : cx n cs σ a = 0
  · have := cy_small hr hg ha hx0; omega
  by_cases hy0 : cy n cs σ a = 0
  · have hx1 : cx n cs σ a ≤ 1 := by
      by_contra hc
      have := cy_pos n cs hr hg ha (by omega)
      omega
    omega
  rcases (clock_legal n cs hr hb ha (by omega) (by omega)).1 with ⟨w, hw, hw'⟩ | ⟨i, _, _, h4, h5⟩
  · have := lead_mono k n a.val hw; omega
  · omega

/-- On a run to the goal a pair of two counter threads that lies in a product lies in a
strip. -/
theorem pair_mid {σ : Fin (k + 1) → ℕ} (hr : CReach (table n cs) σ)
    (hg : Relation.ReflTransGen (CStep (table n cs)) σ (goal n cs)) {a b : Fin (k + 1)}
    (ha : a ≠ 0) (hab : a.val < b.val) {c : ℕ}
    (hA : PairA n cs a.val b.val c (val (table n cs) a b (σ a)))
    (hB : PairB n cs a.val b.val c (val (table n cs) b a (σ b))) :
    BadPair n cs a.val b.val (val (table n cs) a b (σ a)) (val (table n cs) b a (σ b)) := by
  have hav := pos_of_ne ha
  have hb0 : b ≠ 0 := fun h => by rw [h] at hab; simp at hab
  have hne : a ≠ b := fun h => by rw [h] at hab; exact Nat.lt_irrefl _ hab
  have hak : a.val ≤ k := Nat.lt_succ_iff.mp a.isLt
  have hbk : b.val ≤ k := Nat.lt_succ_iff.mp b.isLt
  obtain ⟨hc5, ci, hmi, hi1, hi2, hAo⟩ := hA
  obtain ⟨-, cj, hmj, hj1, hj2, hBo⟩ := hB
  have ma := mid_bounds hr hg ha (Ne.symm hne)
  have mb := mid_bounds hr hg hb0 hne
  have hbg := fun j => le_of_steps _ hg j
  have hpos0 : σ 0 ≤ rounds k n cs.length (0 : Fin (k + 1)).val * k := by
    have h1 := hbg 0
    rw [goal_eq] at h1
    exact h1.trans (Nat.mul_le_mul_right k (by have := gr_lt n cs (0 : Fin (k + 1)); omega))
  have ca := val_near n cs ha hpos0
  have cb := val_near n cs hb0 hpos0
  have ea : cx n cs σ a = val (table n cs) 0 a (σ 0) := rfl
  have eb : cx n cs σ b = val (table n cs) 0 b (σ 0) := rfl
  have san := lead_le_span (k := k) (n := n) hak (le_refl n)
  have sbn := lead_le_span (k := k) (n := n) hbk (le_refl n)
  have sa1 := lead_le_span (k := k) (n := n) hak hi1
  have sa2 := lead_le_span (k := k) (n := n) hak hi2
  have sb1 := lead_le_span (k := k) (n := n) hbk hj1
  have sb2 := lead_le_span (k := k) (n := n) hbk hj2
  have hpe := period_eq k n
  have hwi := win_eq k n ci.2
  have hwj := win_eq k n cj.2
  have hxA : win k n ci.2 ≤ val (table n cs) a b (σ a) ∧
      val (table n cs) a b (σ a) ≤ win k n ci.2 + span k n + 4 := by
    rcases hAo with ⟨-, -, hx⟩ | ⟨-, -, hx⟩ <;> omega
  have hyB : win k n cj.2 ≤ val (table n cs) b a (σ b) + 3 ∧
      val (table n cs) b a (σ b) ≤ win k n cj.2 + span k n + 7 := by
    rcases hBo with ⟨-, -, h1, h2⟩ | ⟨-, -, h1, h2⟩ <;> omega
  have hij : ci.2 = cj.2 := by
    by_contra hc
    rcases Nat.lt_or_gt_of_ne hc with hlt | hgt
    · have := row_lt (k := k) (n := n) hlt; omega
    · have := row_lt (k := k) (n := n) hgt; omega
  have e : ci = cj := zipIdx_unique hmi hmj hij
  subst e
  rcases hAo with ⟨e1, e2, hx⟩ | ⟨e1, e2, hx⟩
  · rcases hBo with ⟨-, -, h1, h2⟩ | ⟨f1, -, -, -⟩
    · refine ⟨ci, hmi, hi1, hi2, Or.inl ⟨e1, e2, ?_⟩⟩
      unfold Strip
      omega
    · omega
  · rcases hBo with ⟨f1, -, -, -⟩ | ⟨-, -, h1, h2⟩
    · omega
    · refine ⟨ci, hmi, hi1, hi2, Or.inr ⟨e1, e2, ?_⟩⟩
      unfold Strip
      omega

/-- No pair on a run of `table` to the goal lies in a product. -/
theorem mid_avoid {σ : Fin (k + 1) → ℕ} (hr : CReach (table n cs) σ)
    (hg : Relation.ReflTransGen (CStep (table n cs)) σ (goal n cs)) (i j : Fin (k + 1))
    (hij : i ≠ j) :
    ¬(tableP n cs).toMaze.bad i j (val (table n cs) i j (σ i)) (val (table n cs) j i (σ j)) := by
  rw [badP_iff]
  rintro ⟨c, ⟨p1, p2, p3⟩, ⟨q1, q2, q3⟩⟩
  have hleg := legal_of_cReach (table n cs) (bad_irrefl n cs) hr i j
  have hcore : ¬Core n cs i.val j.val (val (table n cs) i j (σ i))
      (val (table n cs) j i (σ j)) := fun hc => hleg ⟨p1, p2, q1, q2, hc⟩
  by_cases hi : i.val = 0
  · have hj : j.val ≠ 0 := fun h => hij (Fin.ext (by omega))
    rw [hi] at p3 q3 hcore
    rw [sideCore_clockA hj] at p3
    rw [sideCore_clockB hj] at q3
    rw [core_clock_left hj] at hcore
    exact hcore (clock_sub (Nat.lt_succ_iff.mp j.isLt) c.isLt p3 q3)
  · by_cases hj : j.val = 0
    · rw [hj] at p3 q3 hcore
      rw [sideCore_clockB hi] at p3
      rw [sideCore_clockA hi] at q3
      rw [core_clock_right hi] at hcore
      exact hcore (clock_sub (Nat.lt_succ_iff.mp i.isLt) c.isLt q3 p3)
    · have hi0 : i ≠ 0 := fun h => hi (by rw [h]; rfl)
      have hj0 : j ≠ 0 := fun h => hj (by rw [h]; rfl)
      rcases Nat.lt_trichotomy i.val j.val with hlt | heq | hgt
      · rw [sideCore_lt hi hlt] at p3
        rw [sideCore_gt hi hlt] at q3
        rw [core_lt hi hlt] at hcore
        exact hcore (pair_mid hr hg hi0 hlt p3 q3)
      · exact hij (Fin.ext heq)
      · rw [sideCore_gt hj hgt] at p3
        rw [sideCore_lt hj hgt] at q3
        rw [core_gt hj hgt] at hcore
        exact hcore (pair_mid hr hg hj0 hgt q3 p3)

/-- An accepting computation yields a run of the product maze to the goal. -/
theorem completeP (h : Accepts n cs) : CReach (tableP n cs).toMaze (goal n cs) :=
  cReach_goal_of_mid (M := table n cs) (M' := (tableP n cs).toMaze) (fun _ => rfl)
    (fun _ hr hg i j hij => mid_avoid hr hg i j hij) (complete h)

/-- The product maze reaches the goal iff the machine accepts. -/
theorem cReachP_goal_iff : CReach (tableP n cs).toMaze (goal n cs) ↔ Accepts n cs :=
  ⟨soundP, completeP⟩

end Minerva.Process.Deadlock.Clock

/-- info: 'Minerva.Process.Deadlock.Clock.zipIdx_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.zipIdx_unique

/-- info: 'Minerva.Process.Deadlock.Clock.clock_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.clock_sub

/-- info: 'Minerva.Process.Deadlock.Clock.cy_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.cy_small

/-- info: 'Minerva.Process.Deadlock.Clock.mid_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.mid_bounds

/-- info: 'Minerva.Process.Deadlock.Clock.pair_mid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.pair_mid

/-- info: 'Minerva.Process.Deadlock.Clock.mid_avoid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.mid_avoid

/-- info: 'Minerva.Process.Deadlock.Clock.completeP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.completeP

/-- info: 'Minerva.Process.Deadlock.Clock.cReachP_goal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.cReachP_goal_iff
