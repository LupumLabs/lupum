import Minerva.Process.Deadlock.Token.CompleteMoves

/-!
# A clock, a token and one thread per counter: the stops of the honest run

## The question

From which stops does the honest run of `Complete` go on, and to which? The stop `S t j w`: C at
the end of round `t`, P one step into round `t + j U`, counter thread `a` at the end of round
`t + g (w a) + 1`.

## What the module owns

* `stop`, `target_C`, `target_P`, `target_Rk`, `target_R`, `legalR_band`.
* `cycle_step`, `cycle_run`: `S t j w` to `S (t + 1) j w` while token `j` is current; C takes a
  round, then every counter thread, then P.
* `raise`: on the free row of check `q` the counter threads grow their leads.
* `rule`: P runs along the row of a rule whose guard passes, from band `q` to band `q + 1`.
* `finish`: from `S (x* - 1) r w` to `target`.

## Non-claims

Nothing about the order of the checks or acceptance; `Complete` chains the stops.
-/

namespace Minerva.Process.Deadlock.Token.Run

open Minerva.Process.Deadlock.Exclusion
open Minerva.Process.Deadlock.RoundRobin (rank)
open Minerva.Process.Deadlock.Clock (Check)

variable {k : ℕ} {n : ℕ} {cs : List (Check (k + 1))}

/-- The stop `S t j w`. -/
def stop (n t j : ℕ) (w : ℕ → ℕ) : Fin (k + 3) → ℕ :=
  vec t (t + j * stride n) fun a => t + g * w a + 1

theorem target_C {i : Fin (k + 3)} (hi : i.val = 0) :
    target n cs i = meet n cs.length * (k + 2) := by
  unfold target
  rw [if_pos hi]

theorem target_P {i : Fin (k + 3)} (hi : i.val = 1) :
    target n cs i = (wallP n cs.length - 1) * (k + 2) + 1 := by
  unfold target
  rw [if_neg (by omega), if_pos hi]

theorem target_Rk {i : Fin (k + 3)} (hi : i.val = k + 2) :
    target n cs i = (meet n cs.length + top n + 1) * (k + 2) := by
  unfold target
  rw [if_neg (by omega), if_neg (by omega), if_pos hi]

theorem target_R {i : Fin (k + 3)} (h2 : 2 ≤ i.val) (h3 : i.val < k + 2) :
    target n cs i = (wall n cs.length - 1) * (k + 2) + i.val := by
  unfold target
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-- A band cell of a counter thread is legal, in the tail too. -/
private theorem legalR_band {r a x y w : ℕ} (hw : w ≤ n) (hy : y = x + g * w ∨ y = x + g * w + 1) :
    LegalR n r k a x y := by
  unfold LegalR
  split_ifs
  · exact Or.inl ⟨w, hw, hy⟩
  · have : g * w ≤ top n := Nat.mul_le_mul_left g hw
    exact ⟨by omega, fun _ => by omega⟩

private theorem gw_le {w : ℕ → ℕ} (hw : ∀ a, w a ≤ n) (a : ℕ) : g * w a ≤ 10 * n := by
  rw [g_mul]
  have := hw a
  omega

/-- One cycle: C takes a round, every counter thread takes a round, P steps against the counter
threads and then against C. -/
private theorem cycle_step {t j : ℕ} {w : ℕ → ℕ} (hw : ∀ a, w a ≤ n) (hj : j ≤ cs.length)
    (hlo : j = 0 ∨ time n (j - 1) 0 ≤ t) (hhi : j < cs.length → t + 1 ≤ time n j 1)
    (ht : t + 2 ≤ meet n cs.length) :
    Relation.ReflTransGen (CStep (table n cs)) (stop n t j w) (stop n (t + 1) j w) := by
  have hgw := gw_le hw
  have hjU : j * stride n ≤ cs.length * stride n := Nat.mul_le_mul_right _ hj
  have hWP := wallP_eq n cs.length
  have hW := wall_eq n cs.length
  have hM := meet_eq n cs.length
  unfold stop
  refine (move_C (by omega) (by omega) (fun a => by have := hgw a; omega) ?_ ?_).trans
    ((move_R (tr' := fun a => t + 1 + g * w a + 1) (by omega) (by omega) (fun a => by omega)
      (fun a => by have := hgw a; omega) ?_ ?_).trans
    (move_P (tp' := t + 1 + j * stride n) (by omega) (by omega) (by omega)
      (fun a => by have := hgw a; omega) ?_ ?_))
  · exact Or.inl ⟨j, hj, Or.inl (by omega), hlo.imp_right fun h => by omega⟩
  · intro a _
    exact legalR_band (hw a) (Or.inl (by omega))
  · intro a h _ h1 h2
    exact legalR_band (hw a) (Or.inr (by omega))
  · intro a h _ h1 h2
    rintro (hb | ⟨-, hx, -⟩)
    · exact cycle_box (δ := 0) (w := w a) hlo hhi (Nat.zero_le 1) (by omega) hb
    · omega
  · intro h h1 h2
    exact Or.inl ⟨j, hj, Or.inr (by omega), hlo.imp_right fun h => by omega⟩
  · intro a h _ h1 h2
    have e : h = t + j * stride n := by omega
    subst e
    rintro (hb | ⟨-, hx, -⟩)
    · exact cycle_box (δ := 1) (w := w a) hlo hhi le_rfl (by omega) hb
    · omega

/-- Cycles while token `j` is current. -/
theorem cycle_run {t t' j : ℕ} {w : ℕ → ℕ} (hw : ∀ a, w a ≤ n) (hj : j ≤ cs.length)
    (hlo : j = 0 ∨ time n (j - 1) 0 ≤ t) (htt : t ≤ t')
    (hhi : j < cs.length → t' ≤ time n j 1) (ht : t' + 1 ≤ meet n cs.length) :
    Relation.ReflTransGen (CStep (table n cs)) (stop n t j w) (stop n t' j w) := by
  induction t', htt using Nat.le_induction with
  | base => exact Relation.ReflTransGen.refl
  | succ s hs ih =>
    refine (ih (fun h => by have := hhi h; omega) (by omega)).trans ?_
    exact cycle_step hw hj (hlo.imp_right fun h => le_trans h hs)
      (fun h => by have := hhi h; omega) (by omega)

/-- On the free row of check `q` the counter threads grow their leads. -/
theorem raise {q : ℕ} (hq : q < cs.length) {w w' : ℕ → ℕ} (hww : ∀ a, w a ≤ w' a)
    (hw' : ∀ a, w' a ≤ n) :
    Relation.ReflTransGen (CStep (table n cs)) (stop n (free n q) q w)
      (stop n (free n q) q w') := by
  have hgw := gw_le hw'
  have hgg : ∀ a, g * w a ≤ g * w' a := fun a => Nat.mul_le_mul_left g (hww a)
  have hqP := mul_step (period n) hq
  have hqU := mul_step (stride n) hq
  have hF := free_eq n q
  have hP := period_eq n
  have hWP := wallP_eq n cs.length
  have hW := wall_eq n cs.length
  have hM := meet_eq n cs.length
  have hT := tailStart_eq n cs.length
  unfold stop
  apply move_R (by omega) (by omega) (fun a => by have := hgg a; omega)
    (fun a => by have := hgw a; omega)
  · intro a h _ h1 h2
    unfold LegalR
    rw [if_pos (by omega)]
    exact Or.inr ⟨q, hq, rfl, by omega, by have := hgw a; rw [top_eq]; omega⟩
  · intro a h _ h1 h2
    rintro (hb | ⟨-, hx, -⟩)
    · exact raise_box hb
    · omega

/-- P runs along the row of rule `s` of check `q` when its guard passes. -/
theorem rule {q s : ℕ} (hq : q < cs.length) (hs : s ≤ 1) {w : ℕ → ℕ} (hw : ∀ a, w a ≤ n)
    (hpass0 : s = 0 → cs[q].r1 ≤ n → w cs[q].c1.val ≠ cs[q].r1)
    (hpass1 : s = 1 → cs[q].r2 ≤ n → w cs[q].c2.val ≠ cs[q].r2) :
    Relation.ReflTransGen (CStep (table n cs)) (stop n (time n q s) q w)
      (stop n (time n q s) (q + 1) w) := by
  have hgw := gw_le hw
  have hqP := mul_step (period n) hq
  have hqU := mul_step (stride n) hq
  have hsU : (q + 1) * stride n = q * stride n + stride n := Nat.succ_mul q (stride n)
  have hT : q * period n + 6 ≤ time n q s ∧ time n q s ≤ q * period n + 10 * n + 14 := by
    obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
    · rw [time_zero]; omega
    · rw [time_one]; omega
  have hP := period_eq n
  have hU := stride_eq n
  have hWP := wallP_eq n cs.length
  have hW := wall_eq n cs.length
  have hM := meet_eq n cs.length
  unfold stop
  apply move_P (by omega) (by omega) (by omega) (fun a => by have := hgw a; omega)
  · intro h h1 h2
    exact Or.inr ⟨q, hq, s, hs, rfl, by omega, by omega⟩
  · intro a h _ h1 h2
    rintro (hb | ⟨-, hx, -⟩)
    · rcases rule_box hq hs (hw a) (by omega) (by omega) hb with ⟨rfl, ha, hv⟩ | ⟨rfl, ha, hv⟩
      · exact hpass0 rfl (by rw [hv]; exact hw a) (by rw [ha, hv])
      · exact hpass1 rfl (by rw [hv]; exact hw a) (by rw [ha, hv])
    · omega

/-- After C's last round the counter threads run to the dead end, in any order: each stops just
before the step that would put it on the wall of the next. -/
private theorem finish_R {w : ℕ → ℕ} (hw : ∀ a, w a ≤ n) :
    Relation.ReflTransGen (CStep (table n cs))
      (vec (meet n cs.length) (wallP n cs.length - 1) fun a => meet n cs.length + g * w a)
      (target n cs) := by
  have hgw := gw_le hw
  have hWP := wallP_eq n cs.length
  have hW := wall_eq n cs.length
  have hM := meet_eq n cs.length
  have hTS := tailStart_eq n cs.length
  have htop := top_eq n
  have hWd : (wall n cs.length - 1) * (k + 2) + (k + 2) ≤ (wall n cs.length + 2) * (k + 2) := by
    have := Nat.mul_le_mul_right (k + 2) (by omega : wall n cs.length - 1 + 1 ≤ wall n cs.length + 2)
    rw [Nat.succ_mul] at this
    exact this
  apply run_all (robin n cs)
  · intro i
    rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ i.val = k + 2 ∨ (2 ≤ i.val ∧ i.val < k + 2))
      with h0 | h1 | hk | ⟨h2, h3⟩
    · rw [vec_C h0, target_C h0]
    · rw [vec_P h1, target_P h1]
    · rw [vec_R (by omega), target_Rk hk]
      exact Nat.mul_le_mul_right _ (by have := hgw (i.val - 2); omega)
    · rw [vec_R h2, target_R h2 h3]
      have := Nat.mul_le_mul_right (k + 2)
        (by have := hgw (i.val - 2); omega :
          meet n cs.length + g * w (i.val - 2) ≤ wall n cs.length - 1)
      omega
  · intro i
    unfold roundsOf
    rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ i.val = k + 2 ∨ (2 ≤ i.val ∧ i.val < k + 2))
      with h0 | h1 | hk | ⟨h2, h3⟩
    · rw [target_C h0, h0, rounds_C]
      exact Nat.mul_le_mul_right _ (by omega)
    · rw [target_P h1, h1, rounds_P]
      have := Nat.mul_le_mul_right (k + 2)
        (by omega : wallP n cs.length - 1 + 1 ≤ wallP n cs.length + 2)
      rw [Nat.succ_mul] at this
      omega
    · rw [target_Rk hk, rounds_R _ _ (by omega)]
      exact Nat.mul_le_mul_right _ (by omega)
    · rw [target_R h2 h3, rounds_R _ _ h2]
      omega
  · intro i j hji h h1 h2 q hq1 hq2
    have hjv := j.isLt
    have hiv := i.isLt
    have hr := rank_cases hji
    have hne : j.val ≠ i.val := fun h => hji (Fin.ext h)
    rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ 2 ≤ i.val) with hi0 | hi1 | hi
    · rw [vec_C hi0] at h1
      rw [target_C hi0] at h2
      omega
    · rw [vec_P hi1] at h1
      rw [target_P hi1] at h2
      omega
    rw [vec_R hi] at h1
    have hh1 : meet n cs.length + g * w (i.val - 2) ≤ h := by
      rcases le_cases (c := meet n cs.length + g * w (i.val - 2)) (f := 0)
        (by omega : rank i j < k + 2) h1 with h3 | h3 <;> omega
    rcases (by omega : j.val = 0 ∨ j.val = 1 ∨ 2 ≤ j.val) with hj0 | hj1 | hj2
    · have hq : q = meet n cs.length * (k + 2) := by
        rw [vec_C hj0] at hq1
        rw [target_C hj0] at hq2
        omega
      rw [hq, val_end (Ne.symm hji) (by rw [hj0, rounds_C]; omega)]
      refine nb_RC hi hj0 ?_
      unfold LegalR
      rw [if_neg (by omega)]
      refine ⟨by omega, fun hk => ?_⟩
      rw [target_Rk (by omega)] at h2
      rcases lt_cases (c := meet n cs.length + top n + 1) (f := 0) (Nat.zero_le (k + 2)) h2
        with h4 | h4 <;> omega
    · have hq : q = (wallP n cs.length - 1) * (k + 2) + 1 := by
        rw [vec_P hj1] at hq1
        rw [target_P hj1] at hq2
        omega
      rw [hq, val_PR hj1 hi (by omega)]
      refine nb_RP hi hj1 ?_
      rintro (hb | ⟨-, hx, -⟩)
      · exact end_box hb
      · omega
    · refine nb_RR hi hj2 (fun hji1 => ?_) (fun hij1 => ?_)
      · rw [target_R hi (by omega)] at h2
        rcases lt_cases (c := wall n cs.length - 1) (f := i.val) (by omega) h2 with h4 | h4 <;>
          omega
      · rw [target_R hj2 (by omega)] at hq2
        have hv := val_mono (table n cs) j i hq2
        have hjr : wall n cs.length - 1 < roundsOf n cs.length j := by
          show _ < rounds n cs.length j.val
          rw [rounds_R _ _ hj2]
          omega
        rw [RoundRobin.val_mid (robin n cs) (Ne.symm hji) hjr (by omega : j.val ≤ k + 2)] at hv
        have hr' := rank_cases (Ne.symm hji)
        have : ¬rank j i < j.val := by omega
        rw [if_neg this] at hv
        omega

/-- The end: C takes its last counted round, then the counter threads run to the dead end. -/
theorem finish {w : ℕ → ℕ} (hw : ∀ a, w a ≤ n) :
    Relation.ReflTransGen (CStep (table n cs)) (stop n (meet n cs.length - 1) cs.length w)
      (target n cs) := by
  have hgw := gw_le hw
  have hWP := wallP_eq n cs.length
  have hW := wall_eq n cs.length
  have hM := meet_eq n cs.length
  have hP := period_eq n
  unfold stop
  refine (move_C (by omega) (by omega) (fun a => by have := hgw a; omega) ?_ ?_).trans ?_
  · refine Or.inl ⟨cs.length, le_rfl, Or.inl (by omega), ?_⟩
    rcases Nat.eq_zero_or_pos cs.length with h0 | h0
    · exact Or.inl h0
    · right
      rw [time_zero]
      have := Nat.mul_le_mul_right (period n) (Nat.sub_le cs.length 1)
      omega
  · intro a _
    exact legalR_band (hw a) (Or.inl (by omega))
  · have e1 : meet n cs.length - 1 + 1 = meet n cs.length := by omega
    have e2 : meet n cs.length - 1 + cs.length * stride n = wallP n cs.length - 1 := by omega
    have e3 : (fun a => meet n cs.length - 1 + g * w a + 1) = fun a => meet n cs.length + g * w a := by
      funext a
      omega
    rw [e1, e2, e3]
    exact finish_R hw

end Minerva.Process.Deadlock.Token.Run

/-- info: 'Minerva.Process.Deadlock.Token.Run.target_C' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Run.target_C

/-- info: 'Minerva.Process.Deadlock.Token.Run.target_P' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Run.target_P

/-- info: 'Minerva.Process.Deadlock.Token.Run.target_Rk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Run.target_Rk

/-- info: 'Minerva.Process.Deadlock.Token.Run.target_R' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Run.target_R

/-- info: 'Minerva.Process.Deadlock.Token.Run.cycle_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Run.cycle_run

/-- info: 'Minerva.Process.Deadlock.Token.Run.raise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Run.raise

/-- info: 'Minerva.Process.Deadlock.Token.Run.rule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Run.rule

/-- info: 'Minerva.Process.Deadlock.Token.Run.finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Run.finish
