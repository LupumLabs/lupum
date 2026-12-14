import Minerva.Process.Deadlock.Clock.Word
import Minerva.Process.Deadlock.Clock.Arith

/-!
# A clock and one thread per counter: soundness

A run of `table` to `goal` yields an accepting computation.

## What the module owns

* `cx`, `cy`, `lab`, `labv`: the cell of a thread in its clock plane, and the counter value read
  from it: the lead, rounded down, zero while a coordinate is zero.
* `gr`, `goal_eq`, `val_le_gr`, `gr_lt`: the goal in rounds; a vector below the goal has every
  counter below its last value.
* `clock_legal`, `pair_legal`: on a reached vector below the goal, positive cells obey the cells
  of `Defs`.
* `cy_pos`: on a run to the goal, a thread has moved against the clock once the clock is at 2.
* `lab_step`, `lab_le`: on a run to the goal labels never decrease and stay at most `n`.
* `sample_passes`: when the clock ends round `win i + 2`, the labels pass check `i`.
* `sound`: `CReach (table n cs) (goal n cs) → Accepts n cs`.

## Proof

Backwards along the run: if the clock has not yet ended round `win i + 2`, the machine accepts
the checks from `i` on, starting at the labels. A step keeps the claim because labels grow; the
step that ends the round takes the labels of the new vector as the values of check `i`.

## Non-claims

Nothing about dead ends: a rejected choice can leave the table stuck.
-/

namespace Minerva.Process.Deadlock.Clock

open Minerva.Process.Deadlock.Exclusion

variable {k : ℕ} (n : ℕ) (cs : List (Check k))

/-- The counter of the clock against thread `t`. -/
def cx (σ : Fin (k + 1) → ℕ) (t : Fin (k + 1)) : ℕ := val (table n cs) 0 t (σ 0)

/-- The counter of thread `t` against the clock. -/
def cy (σ : Fin (k + 1) → ℕ) (t : Fin (k + 1)) : ℕ := val (table n cs) t 0 (σ t)

/-- The counter value read from the clock plane of thread `t`. -/
def lab (σ : Fin (k + 1) → ℕ) (t : Fin (k + 1)) : ℕ :=
  if cx n cs σ t = 0 ∨ cy n cs σ t = 0 then 0
  else (cy n cs σ t - cx n cs σ t + 2) / ((k * n + t.val) * g)

/-- The counter vector read from a position vector. -/
def labv (σ : Fin (k + 1) → ℕ) : Fin k → ℕ := fun a => lab n cs σ a.succ

/-- The goal in rounds. -/
def gr (i : Fin (k + 1)) : ℕ :=
  if i.val = 0 then horizon k n cs.length else horizon k n cs.length + lead k n i.val n

theorem goal_eq (i : Fin (k + 1)) : goal n cs i = gr n cs i * k := rfl

theorem gr_lt (i : Fin (k + 1)) : gr n cs i + 8 ≤ rounds k n cs.length i.val := by
  unfold gr rounds
  split_ifs <;> omega

theorem val_mono {Θ : Type*} [LinearOrder Θ] (M : Maze Θ) (i j : Θ) {s s' : ℕ} (h : s ≤ s') :
    val M i j s ≤ val M i j s' :=
  (List.take_sublist_take_left h).count_le j

theorem val_le_gr {σ : Fin (k + 1) → ℕ} {i j : Fin (k + 1)} (hij : j ≠ i)
    (h : σ i ≤ goal n cs i) : val (table n cs) i j (σ i) ≤ gr n cs i := by
  have h1 := val_mono (table n cs) i j h
  rw [goal_eq, val_round n cs hij (by have := gr_lt n cs i; omega)] at h1
  exact h1

theorem val_goal {i j : Fin (k + 1)} (hij : j ≠ i) :
    val (table n cs) i j (goal n cs i) = gr n cs i := by
  rw [goal_eq, val_round n cs hij (by have := gr_lt n cs i; omega)]

theorem core_irrefl (i p q : ℕ) : ¬Core n cs i i p q := by
  unfold Core
  by_cases hi : i = 0 <;> simp [hi]

theorem bad_irrefl (i : Fin (k + 1)) (p q : ℕ) : ¬(table n cs).bad i i p q :=
  fun h => core_irrefl n cs i.val p q h.2.2.2.2

theorem pos_of_ne {t : Fin (k + 1)} (ht : t ≠ 0) : 1 ≤ t.val :=
  Nat.pos_of_ne_zero fun h => ht (Fin.ext h)

/-- Positive counters of a reached vector below the goal are not excluded. -/
theorem core_legal {σ : Fin (k + 1) → ℕ} (hr : CReach (table n cs) σ)
    (hb : ∀ i, σ i ≤ goal n cs i) {a b : Fin (k + 1)} (hab : a ≠ b)
    (hp : 0 < val (table n cs) a b (σ a)) (hq : 0 < val (table n cs) b a (σ b)) :
    ¬Core n cs a.val b.val (val (table n cs) a b (σ a)) (val (table n cs) b a (σ b)) := by
  intro hc
  have h1 := val_le_gr n cs (Ne.symm hab) (hb a)
  have h2 := val_le_gr n cs hab (hb b)
  have h3 := gr_lt n cs a
  have h4 := gr_lt n cs b
  exact legal_of_cReach (table n cs) (bad_irrefl n cs) hr a b
    ⟨hp, by omega, hq, by omega, hc⟩

/-- The clock plane of a reached vector below the goal. -/
theorem clock_legal {σ : Fin (k + 1) → ℕ} (hr : CReach (table n cs) σ)
    (hb : ∀ i, σ i ≤ goal n cs i) {t : Fin (k + 1)} (ht : t ≠ 0)
    (hx : 0 < cx n cs σ t) (hy : 0 < cy n cs σ t) :
    (Band k n t.val (cx n cs σ t) (cy n cs σ t) ∨ OnRow n cs t.val (cx n cs σ t) (cy n cs σ t)) ∧
      ¬Unary n cs t.val (cx n cs σ t) (cy n cs σ t) := by
  have h := core_legal n cs hr hb (Ne.symm ht) hx hy
  have htv := pos_of_ne ht
  unfold Core at h
  rw [if_pos (by simp), if_neg (by omega)] at h
  unfold BadClock at h
  constructor
  · by_contra hc; exact h (Or.inl hc)
  · exact fun hu => h (Or.inr hu)

/-- The plane of two counter threads of a reached vector below the goal. -/
theorem pair_legal {σ : Fin (k + 1) → ℕ} (hr : CReach (table n cs) σ)
    (hb : ∀ i, σ i ≤ goal n cs i) {a b : Fin (k + 1)} (ha : a ≠ 0) (hab : a.val < b.val)
    (hp : 0 < val (table n cs) a b (σ a)) (hq : 0 < val (table n cs) b a (σ b)) :
    ¬BadPair n cs a.val b.val (val (table n cs) a b (σ a)) (val (table n cs) b a (σ b)) := by
  have hne : a ≠ b := fun h => by rw [h] at hab; exact Nat.lt_irrefl _ hab
  have h := core_legal n cs hr hb hne hp hq
  have hav := pos_of_ne ha
  unfold Core at h
  rw [if_neg (by omega), if_neg (by omega), if_pos hab] at h
  exact h

/-- One step changes the cell of a clock plane by at most one coordinate. -/
theorem cell_step {σ : Fin (k + 1) → ℕ} {i j : Fin (k + 1)}
    (hj : ((table n cs).steps i)[σ i]? = some j) {t : Fin (k + 1)} (ht : t ≠ 0) :
    let σ' := Function.update σ i (σ i + 1)
    (cx n cs σ' t = cx n cs σ t + 1 ∧ cy n cs σ' t = cy n cs σ t) ∨
      (cx n cs σ' t = cx n cs σ t ∧ cy n cs σ' t = cy n cs σ t + 1) ∨
      (cx n cs σ' t = cx n cs σ t ∧ cy n cs σ' t = cy n cs σ t) := by
  intro σ'
  unfold cx cy
  by_cases hi0 : i = 0
  · subst hi0
    have e0 : σ' 0 = σ 0 + 1 := Function.update_self ..
    have et : σ' t = σ t := Function.update_of_ne ht ..
    rw [e0, et]
    by_cases hjt : t = j
    · subst hjt
      exact Or.inl ⟨val_step_self _ hj, rfl⟩
    · exact Or.inr (Or.inr ⟨val_step_ne _ hj hjt, rfl⟩)
  · have e0 : σ' 0 = σ 0 := Function.update_of_ne (Ne.symm hi0) ..
    rw [e0]
    by_cases hit : i = t
    · subst hit
      have et : σ' i = σ i + 1 := Function.update_self ..
      rw [et]
      by_cases hj0 : (0 : Fin (k + 1)) = j
      · subst hj0
        exact Or.inr (Or.inl ⟨rfl, val_step_self _ hj⟩)
      · exact Or.inr (Or.inr ⟨rfl, val_step_ne _ hj hj0⟩)
    · have et : σ' t = σ t := Function.update_of_ne (Ne.symm hit) ..
      rw [et]
      exact Or.inr (Or.inr ⟨rfl, rfl⟩)

/-- On a run to the goal a thread has moved against the clock once the clock is at 2. -/
theorem cy_pos {σ : Fin (k + 1) → ℕ} (hr : CReach (table n cs) σ)
    (hg : Relation.ReflTransGen (CStep (table n cs)) σ (goal n cs)) {t : Fin (k + 1)}
    (ht : t ≠ 0) (hx : 2 ≤ cx n cs σ t) : 1 ≤ cy n cs σ t := by
  revert hr hx
  induction hg using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro _ _
    unfold cy
    rw [val_goal n cs (Ne.symm ht)]
    unfold gr
    have := horizon_eq k n cs.length
    split_ifs <;> omega
  | head hs hg ih =>
    intro hr hx
    have hr' := Relation.ReflTransGen.tail hr hs
    obtain ⟨i, ⟨j, hj, -⟩, rfl⟩ := hs
    by_contra hy
    rcases cell_step n cs hj ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := ih hr' (by omega); omega
    · have hb := fun i => le_of_steps _ hg i
      have hl := (clock_legal n cs hr' hb ht (by omega) (by omega)).1
      rcases hl with ⟨w, _, hw⟩ | ⟨i', _, _, hle, _⟩ <;> omega
    · have := ih hr' (by omega); omega

section Cells

variable {n cs}

theorem lab_band {t x y w : ℕ} (ht : 1 ≤ t)
    (h : y = x + lead k n t w ∨ y = x + lead k n t w + 1) :
    (y - x + 2) / ((k * n + t) * g) = w := by
  rcases h with h | h
  · have e : y - x + 2 = lead k n t w + 2 := by omega
    rw [e]; exact div_band ht w (by norm_num)
  · have e : y - x + 2 = lead k n t w + 3 := by omega
    rw [e]; exact div_band ht w (by norm_num)

theorem lab_le_n {t x y : ℕ} (ht : 1 ≤ t) (h : Band k n t x y ∨ OnRow n cs t x y) :
    (y - x + 2) / ((k * n + t) * g) ≤ n := by
  rcases h with ⟨w, hw, hb⟩ | ⟨i, _, _, _, hle⟩
  · rw [lab_band ht hb]; exact hw
  · calc (y - x + 2) / ((k * n + t) * g) ≤ (lead k n t n + 3) / ((k * n + t) * g) :=
          Nat.div_le_div_right (by omega)
      _ = n := div_band ht n (by norm_num)

theorem lab_x_step {t x y : ℕ} (ht : 1 ≤ t) (h : Band k n t x y ∨ OnRow n cs t x y)
    (h' : Band k n t (x + 1) y ∨ OnRow n cs t (x + 1) y) :
    (y - x + 2) / ((k * n + t) * g) ≤ (y - (x + 1) + 2) / ((k * n + t) * g) := by
  rcases h with ⟨w, hw, hb⟩ | ⟨i, _, hx, hxy, hle⟩
  · rcases h' with ⟨w', hw', hb'⟩ | ⟨i', _, hx', hxy', hle'⟩
    · rw [lab_band ht hb, lab_band ht hb']
      by_contra hc
      have := lead_gap (k := k) (n := n) ht (Nat.lt_of_not_le hc)
      omega
    · rw [lab_band ht hb]
      have e : y - (x + 1) + 2 = lead k n t w + 1 ∨ y - (x + 1) + 2 = lead k n t w + 2 := by
        omega
      rcases e with e | e <;> rw [e, div_band ht w (by norm_num)]
  · rcases h' with ⟨w', hw', hb'⟩ | ⟨i', _, hx', hxy', hle'⟩
    · rw [lab_band ht hb']
      have e : y - x + 2 = lead k n t w' + 3 ∨ y - x + 2 = lead k n t w' + 4 := by omega
      rcases e with e | e <;> rw [e, div_band ht w' (by norm_num)]
    · exfalso
      have hp := period_eq k n
      rcases Nat.lt_trichotomy i i' with hlt | heq | hgt
      · have := row_lt (k := k) (n := n) hlt; omega
      · subst heq; omega
      · have := row_lt (k := k) (n := n) hgt; omega

end Cells

/-- Labels never decrease along a run to the goal. -/
theorem lab_step {σ σ' : Fin (k + 1) → ℕ} (hr : CReach (table n cs) σ)
    (hs : CStep (table n cs) σ σ')
    (hg : Relation.ReflTransGen (CStep (table n cs)) σ' (goal n cs)) {t : Fin (k + 1)}
    (ht : t ≠ 0) : lab n cs σ t ≤ lab n cs σ' t := by
  unfold lab
  by_cases h0 : cx n cs σ t = 0 ∨ cy n cs σ t = 0
  · rw [if_pos h0]; exact Nat.zero_le _
  rw [if_neg h0]
  have hr' := Relation.ReflTransGen.tail hr hs
  have hb' := fun i => le_of_steps _ hg i
  have hb : ∀ i, σ i ≤ goal n cs i := fun i =>
    (le_of_steps _ (Relation.ReflTransGen.single hs) i).trans (hb' i)
  obtain ⟨i, ⟨j, hj, -⟩, rfl⟩ := hs
  have htv := pos_of_ne ht
  have hl := (clock_legal n cs hr hb ht (by omega) (by omega)).1
  rcases cell_step n cs hj ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hl' := (clock_legal n cs hr' hb' ht (by omega) (by omega)).1
    rw [if_neg (by omega), h1, h2]
    rw [h1, h2] at hl'
    exact lab_x_step htv hl hl'
  · rw [if_neg (by omega), h1, h2]
    exact Nat.div_le_div_right (by omega)
  · rw [if_neg (by omega), h1, h2]

/-- Labels on a run to the goal are at most `n`. -/
theorem lab_le {σ : Fin (k + 1) → ℕ} (hr : CReach (table n cs) σ)
    (hb : ∀ i, σ i ≤ goal n cs i) {t : Fin (k + 1)} (ht : t ≠ 0) : lab n cs σ t ≤ n := by
  unfold lab
  split_ifs with h0
  · exact Nat.zero_le _
  · exact lab_le_n (pos_of_ne ht) (clock_legal n cs hr hb ht (by omega) (by omega)).1

/-- When the clock ends round `win i + 2`, the labels pass check `i`. -/
theorem sample_passes {σ : Fin (k + 1) → ℕ} (hr : CReach (table n cs) σ)
    (hg : Relation.ReflTransGen (CStep (table n cs)) σ (goal n cs)) {i : ℕ}
    (hi : i < cs.length) (hσ : σ 0 = (win k n i + 2) * k) :
    cs[i].Passes (labv n cs σ) := by
  have hb := fun j => le_of_steps _ hg j
  have hwin : win k n i + 2 ≤ horizon k n cs.length := by
    have := row_lt (k := k) (n := n) hi
    have := period_eq k n
    have := win_eq k n i
    have := horizon_eq k n cs.length
    omega
  have hcx : ∀ t : Fin (k + 1), t ≠ 0 → cx n cs σ t = win k n i + 2 := by
    intro t ht
    unfold cx
    rw [hσ]
    refine val_round n cs ht ?_
    have := rounds_zero k n cs.length
    simp only [Fin.val_zero]
    omega
  have hband : ∀ t : Fin (k + 1), t ≠ 0 →
      (cy n cs σ t = win k n i + 2 + lead k n t.val (lab n cs σ t) ∨
        cy n cs σ t = win k n i + 2 + lead k n t.val (lab n cs σ t) + 1) ∧
      lab n cs σ t ≤ n ∧ ¬Unary n cs t.val (win k n i + 2) (cy n cs σ t) := by
    intro t ht
    have hx := hcx t ht
    have hy := cy_pos n cs hr hg ht (by omega)
    obtain ⟨hl, hu⟩ := clock_legal n cs hr hb ht (by omega) (by omega)
    rw [hx] at hl hu
    rcases hl with ⟨w, hw, hw'⟩ | ⟨i', _, hrow, _, _⟩
    · have e : lab n cs σ t = w := by
        unfold lab
        rw [if_neg (by omega), hx]
        exact lab_band (pos_of_ne ht) hw'
      rw [e]
      exact ⟨hw', hw, hu⟩
    · exfalso
      have := win_eq k n i
      have := period_eq k n
      rcases Nat.lt_or_ge i i' with hlt | hge
      · have := row_lt (k := k) (n := n) hlt; omega
      · have := row_le (k := k) (n := n) hge; omega
  have hmem : (cs[i], i) ∈ cs.zipIdx :=
    List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi)
  have hnear : ∀ a b : Fin (k + 1), a ≠ 0 → b ≠ a →
      val (table n cs) a b (σ a) ≤ cy n cs σ a + 1 ∧
        cy n cs σ a ≤ val (table n cs) a b (σ a) + 1 := by
    intro a b ha hba
    have hpos : σ a ≤ rounds k n cs.length a.val * k := by
      have h1 := hb a
      rw [goal_eq] at h1
      exact h1.trans (Nat.mul_le_mul_right k (by have := gr_lt n cs a; omega))
    have h1 := val_near n cs hba hpos
    have h2 := val_near n cs (Ne.symm ha) hpos
    unfold cy
    omega
  rintro ⟨h1, h2⟩
  have hs1 : (cs[i].c1.succ : Fin (k + 1)) ≠ 0 := Fin.succ_ne_zero _
  have hs2 : (cs[i].c2.succ : Fin (k + 1)) ≠ 0 := Fin.succ_ne_zero _
  obtain ⟨hb1, hn1, hu1⟩ := hband _ hs1
  obtain ⟨hb2, hn2, hu2⟩ := hband _ hs2
  have e1 : lab n cs σ cs[i].c1.succ = cs[i].r1 := h1
  have e2 : lab n cs σ cs[i].c2.succ = cs[i].r2 := h2
  rw [e1] at hb1 hn1
  rw [e2] at hb2 hn2
  have v1 : (cs[i].c1.succ : Fin (k + 1)).val = cs[i].c1.val + 1 := Fin.val_succ _
  have v2 : (cs[i].c2.succ : Fin (k + 1)).val = cs[i].c2.val + 1 := Fin.val_succ _
  by_cases hc : cs[i].c1 = cs[i].c2
  · have hrr : cs[i].r1 = cs[i].r2 := by rw [← e1, ← e2, hc]
    refine hu1 ⟨(cs[i], i), hmem, ?_⟩
    dsimp only
    exact ⟨hc, hrr, hn1, v1.symm, by omega, by omega, hb1⟩
  · have hvne : cs[i].c1.val ≠ cs[i].c2.val := fun h => hc (Fin.ext h)
    have hne12 : (cs[i].c1.succ : Fin (k + 1)) ≠ cs[i].c2.succ := fun h => hc (Fin.succ_inj.mp h)
    obtain ⟨na1, na2⟩ := hnear _ _ hs1 (Ne.symm hne12)
    obtain ⟨nb1, nb2⟩ := hnear _ _ hs2 hne12
    rcases Nat.lt_or_gt_of_ne hvne with hlt | hgt
    · refine pair_legal n cs hr hb hs1 (by omega) (by omega) (by omega)
        ⟨(cs[i], i), hmem, hn1, hn2, Or.inl ⟨v1.symm, v2.symm, ?_⟩⟩
      unfold Strip
      dsimp only
      omega
    · refine pair_legal n cs hr hb hs2 (by omega) (by omega) (by omega)
        ⟨(cs[i], i), hmem, hn1, hn2, Or.inr ⟨v1.symm, v2.symm, ?_⟩⟩
      unfold Strip
      dsimp only
      omega

variable {n cs}

theorem acceptsFrom_anti {l : List (Check k)} {v w : Fin k → ℕ} (h : ∀ a, v a ≤ w a)
    (hw : AcceptsFrom n l w) : AcceptsFrom n l v := by
  cases l with
  | nil => trivial
  | cons c l =>
    obtain ⟨v', h1, h2, h3, h4⟩ := hw
    exact ⟨v', fun a => (h a).trans (h1 a), h2, h3, h4⟩

/-- A run to the goal yields an accepting computation. -/
theorem sound (h : CReach (table n cs) (goal n cs)) : Accepts n cs := by
  have key : ∀ σ, Relation.ReflTransGen (CStep (table n cs)) σ (goal n cs) →
      CReach (table n cs) σ → ∀ i, i ≤ cs.length →
        (i < cs.length → σ 0 < (win k n i + 2) * k) →
          AcceptsFrom n (cs.drop i) (labv n cs σ) := by
    intro σ hg
    induction hg using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro _ i hi hlt
      rcases Nat.lt_or_ge i cs.length with hi' | hi'
      · exfalso
        have h1 := hlt hi'
        have h2 : win k n i + 2 ≤ horizon k n cs.length := by
          have := row_lt (k := k) (n := n) hi'
          have := period_eq k n
          have := win_eq k n i
          have := horizon_eq k n cs.length
          omega
        rw [goal_eq] at h1
        have h3 : gr n cs 0 = horizon k n cs.length := by simp [gr]
        rw [h3] at h1
        exact absurd (Nat.mul_le_mul_right k h2) (by omega)
      · rw [List.drop_of_length_le hi']; trivial
    | head hs hg ih =>
      rename_i σ σ'
      intro hr i hi hlt
      have hr' := Relation.ReflTransGen.tail hr hs
      have hmono : ∀ a, labv n cs σ a ≤ labv n cs σ' a :=
        fun a => lab_step n cs hr hs hg (Fin.succ_ne_zero a)
      rcases Nat.lt_or_ge i cs.length with hi' | hi'
      · have hσ := hlt hi'
        rcases Nat.lt_or_ge (σ' 0) ((win k n i + 2) * k) with hlt' | hge'
        · exact acceptsFrom_anti hmono (ih hr' i hi fun _ => hlt')
        · have hstep : σ' 0 ≤ σ 0 + 1 := by
            obtain ⟨i', _, rfl⟩ := hs
            by_cases h0 : (0 : Fin (k + 1)) = i'
            · subst h0; rw [Function.update_self]
            · rw [Function.update_of_ne h0]; omega
          have heq : σ' 0 = (win k n i + 2) * k := by omega
          have hk : 0 < k := Nat.pos_of_ne_zero fun h0 => by subst h0; omega
          have hnext : i + 1 < cs.length → σ' 0 < (win k n (i + 1) + 2) * k := by
            intro _
            rw [heq]
            have h1 := win_eq k n i
            have h2 := win_eq k n (i + 1)
            have h3 := row_succ k n i
            have h4 := period_eq k n
            have hw : win k n i + 2 < win k n (i + 1) + 2 := by omega
            exact Nat.mul_lt_mul_of_pos_right hw hk
          have ih' := ih hr' (i + 1) hi' hnext
          rw [List.drop_eq_getElem_cons hi']
          exact ⟨labv n cs σ', hmono,
            fun a => lab_le n cs hr' (fun j => le_of_steps _ hg j) (Fin.succ_ne_zero a),
            sample_passes n cs hr' hg hi' heq, ih'⟩
      · rw [List.drop_of_length_le hi']; trivial
  have h0 := key _ h Relation.ReflTransGen.refl 0 (Nat.zero_le _) (fun hpos => by
    have hk : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact (cs[0]'hpos).c1.elim0
      · exact hk
    exact Nat.mul_pos (by omega) hk)
  rw [List.drop_zero] at h0
  have e : labv n cs (fun _ => 0) = fun _ => 0 := by
    funext a
    unfold labv lab cx
    rw [if_pos (Or.inl (by simp [val]))]
  rw [e] at h0
  exact h0

end Minerva.Process.Deadlock.Clock

/-- info: 'Minerva.Process.Deadlock.Clock.goal_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.goal_eq

/-- info: 'Minerva.Process.Deadlock.Clock.gr_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.gr_lt

/-- info: 'Minerva.Process.Deadlock.Clock.val_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.val_mono

/-- info: 'Minerva.Process.Deadlock.Clock.val_le_gr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.val_le_gr

/-- info: 'Minerva.Process.Deadlock.Clock.val_goal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.val_goal

/-- info: 'Minerva.Process.Deadlock.Clock.core_irrefl' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.core_irrefl

/-- info: 'Minerva.Process.Deadlock.Clock.bad_irrefl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.bad_irrefl

/-- info: 'Minerva.Process.Deadlock.Clock.pos_of_ne' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.pos_of_ne

/-- info: 'Minerva.Process.Deadlock.Clock.core_legal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.core_legal

/-- info: 'Minerva.Process.Deadlock.Clock.clock_legal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.clock_legal

/-- info: 'Minerva.Process.Deadlock.Clock.pair_legal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.pair_legal

/-- info: 'Minerva.Process.Deadlock.Clock.cell_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.cell_step

/-- info: 'Minerva.Process.Deadlock.Clock.cy_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.cy_pos

/-- info: 'Minerva.Process.Deadlock.Clock.lab_band' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.lab_band

/-- info: 'Minerva.Process.Deadlock.Clock.lab_le_n' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.lab_le_n

/-- info: 'Minerva.Process.Deadlock.Clock.lab_x_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.lab_x_step

/-- info: 'Minerva.Process.Deadlock.Clock.lab_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.lab_step

/-- info: 'Minerva.Process.Deadlock.Clock.lab_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.lab_le

/-- info: 'Minerva.Process.Deadlock.Clock.sample_passes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.sample_passes

/-- info: 'Minerva.Process.Deadlock.Clock.acceptsFrom_anti' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.acceptsFrom_anti

/-- info: 'Minerva.Process.Deadlock.Clock.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.sound
