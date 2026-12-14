import Minerva.Process.Deadlock.Token.CompleteStops

/-!
# A clock, a token and one thread per counter: completeness

## The question

If the machine accepts, does the table reach its dead end, and is that vector a dead end?

## What the module owns

* `deadEnd_target`: in `target` some thread is unfinished and no thread can step, for every
  machine.
* `complete`: an accepting computation gives a run to `target`.
* `Run.lift`, `Run.complete_from`: the counter values by index; from the free row of check `q`
  with the values of an accepting computation of the remaining checks, the run reaches `target`.

## Non-claims

Nothing about rejecting machines beyond `deadEnd_target`; `Sound` shows that they do not reach
`target`.

## Proof

The honest run through the stops `S t j w` of `CompleteStops`: start, cycle to the free row of
check `q`, raise the counters to the next accepting vector, cycle to the first rule, take it if
its guard passes, else cycle to the second and take it, cycle on; after the last check cycle to
`x* - 1` and finish. The dead end: each thread's next cell is excluded, by the plane (C, P), the
wall of P, the wall of the next counter thread, and the upper edge of the tail for the last one.
-/

namespace Minerva.Process.Deadlock.Token

open Minerva.Process.Deadlock.Exclusion
open Minerva.Process.Deadlock.Clock (Check AcceptsFrom Accepts)

variable {k : ℕ} {n : ℕ} {cs : List (Check (k + 1))}

namespace Run

/-- Counter values by index, zero beyond the counters. -/
def lift (v : Fin (k + 1) → ℕ) : ℕ → ℕ := fun a => if h : a < k + 1 then v ⟨a, h⟩ else 0

private theorem lift_val (v : Fin (k + 1) → ℕ) (a : Fin (k + 1)) : lift v a.val = v a := by
  unfold lift
  rw [dif_pos a.isLt]

private theorem lift_le {v : Fin (k + 1) → ℕ} (hv : ∀ a, v a ≤ n) (a : ℕ) : lift v a ≤ n := by
  unfold lift
  split_ifs
  · exact hv _
  · exact Nat.zero_le _

private theorem lift_mono {v v' : Fin (k + 1) → ℕ} (h : ∀ a, v a ≤ v' a) (a : ℕ) :
    lift v a ≤ lift v' a := by
  unfold lift
  split_ifs
  · exact h _
  · exact le_rfl

/-- From the free row of check `q`, an accepting computation of the remaining checks runs to the
dead end. -/
theorem complete_from {q : ℕ} (hq : q ≤ cs.length) {v : Fin (k + 1) → ℕ} (hv : ∀ a, v a ≤ n)
    (hacc : AcceptsFrom n (cs.drop q) v) :
    Relation.ReflTransGen (CStep (table n cs)) (stop n (free n q) q (lift v)) (target n cs) := by
  have hP := period_eq n
  have hM := meet_eq n cs.length
  induction hm : cs.length - q generalizing q v with
  | zero =>
    have hqr : q = cs.length := by omega
    subst hqr
    have hF := free_eq n cs.length
    refine (cycle_run (t' := meet n cs.length - 1) (lift_le hv) le_rfl ?_ (by omega)
      (fun h => absurd h (lt_irrefl _)) (by omega)).trans (finish (lift_le hv))
    rcases Nat.eq_zero_or_pos cs.length with h0 | h0
    · exact Or.inl h0
    · right
      rw [time_zero]
      have := pred_mul_add cs.length (period n) h0
      omega
  | succ m ih =>
    have hq' : q < cs.length := by omega
    rw [List.drop_eq_getElem_cons hq'] at hacc
    obtain ⟨v', h1, h2, h3, h4⟩ := hacc
    have hF := free_eq n q
    have hF1 := free_eq n (q + 1)
    have t0 := time_zero n q
    have t1 := time_one n q
    have hqP := mul_step (period n) hq'
    have hsP : (q + 1) * period n = q * period n + period n := Nat.succ_mul q (period n)
    have hlo : q = 0 ∨ time n (q - 1) 0 ≤ free n q := by
      rcases Nat.eq_zero_or_pos q with h0 | h0
      · exact Or.inl h0
      · right
        rw [time_zero]
        have := pred_mul_add q (period n) h0
        omega
    have hlo1 : q + 1 = 0 ∨ time n (q + 1 - 1) 0 ≤ time n q 0 := by
      right
      rw [Nat.add_sub_cancel]
    have hhi1 : q + 1 < cs.length → free n (q + 1) ≤ time n (q + 1) 1 := by
      intro _
      rw [time_one]
      omega
    have hw' := lift_le h2
    refine (raise hq' (lift_mono h1) hw').trans ?_
    refine (cycle_run (t := free n q) (t' := time n q 0) hw' hq'.le hlo (by omega)
      (fun _ => by omega) (by omega)).trans ?_
    have hnext := ih (q := q + 1) (by omega) h2 h4 (by omega)
    by_cases hc1 : v' cs[q].c1 = cs[q].r1
    · have hc2 : v' cs[q].c2 ≠ cs[q].r2 := fun h => h3 ⟨hc1, h⟩
      refine (cycle_run (t := time n q 0) (t' := time n q 1) hw' hq'.le
        (hlo.imp_right fun h => by omega) (by omega) (fun _ => le_rfl) (by omega)).trans ?_
      refine (rule (s := 1) hq' le_rfl hw' (fun h => absurd h Nat.one_ne_zero)
        (fun _ _ => by rw [lift_val]; exact hc2)).trans ?_
      have hlo2 : q + 1 = 0 ∨ time n (q + 1 - 1) 0 ≤ time n q 1 := by
        right
        rw [Nat.add_sub_cancel]
        omega
      refine (cycle_run (t := time n q 1) (t' := free n (q + 1)) hw' hq'
        hlo2 (by omega) hhi1 (by omega)).trans hnext
    · refine (rule (s := 0) hq' (Nat.zero_le 1) hw' (fun _ _ => by rw [lift_val]; exact hc1)
        (fun h => absurd h Nat.zero_ne_one)).trans ?_
      refine (cycle_run (t := time n q 0) (t' := free n (q + 1)) hw' hq' hlo1 (by omega) hhi1
        (by omega)).trans hnext

private theorem bad_of {i j : Fin (k + 3)} {p q : ℕ} (h1 : 0 < p)
    (h2 : p < rounds n cs.length i.val) (h3 : 0 < q) (h4 : q < rounds n cs.length j.val)
    (h5 : Core n cs i.val j.val p q) : (table n cs).bad i j p q := by
  show 0 < p ∧ p < rounds n cs.length i.val ∧ 0 < q ∧ q < rounds n cs.length j.val ∧
    Core n cs i.val j.val p q
  exact ⟨h1, h2, h3, h4, h5⟩

private theorem nth_val (i : Fin (k + 3)) {e : ℕ} (he : e < k + 2) :
    (RoundRobin.nth i e he).val = if e < i.val then e else e + 1 := by
  unfold RoundRobin.nth
  split_ifs <;> rfl

/-- The partner of the next step at `h * (k + 2) + e`. -/
private theorem partner {i j : Fin (k + 3)} {h e : ℕ} (hh : h < rounds n cs.length i.val)
    (he : e < k + 2) (hj : ((table n cs).steps i)[h * (k + 2) + e]? = some j) :
    j.val = if e < i.val then e else e + 1 := by
  rw [RoundRobin.step_mid (robin n cs) i hh he] at hj
  rw [← Option.some_inj.mp hj, nth_val]

end Run

open Run in
/-- The target is a dead end of the table of every machine. -/
theorem deadEnd_target : DeadEnd (table n cs) (target n cs) := by
  have hM := meet_eq n cs.length
  have hWP := wallP_eq n cs.length
  have hW := wall_eq n cs.length
  have hTS := tailStart_eq n cs.length
  have hP := period_eq n
  have hU := stride_eq n
  have htop := top_eq n
  refine ⟨⟨⟨0, by omega⟩, ?_⟩, fun i => ?_⟩
  · rw [RoundRobin.length_steps (robin n cs), target_C rfl]
    show _ < rounds n cs.length 0 * (k + 2)
    rw [rounds_C]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  rintro ⟨j, hj, hnb⟩
  apply hnb
  have hiv := i.isLt
  have hjv := j.isLt
  rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ i.val = k + 2 ∨ (2 ≤ i.val ∧ i.val < k + 2))
    with h0 | h1 | hk | ⟨h2, h3⟩
  · -- C steps against P into a cell of no band and no row
    rw [target_C h0] at hj ⊢
    have hj0 : j.val = 1 := by
      have := partner (h := meet n cs.length) (e := 0) (by rw [h0, rounds_C]; omega) (by omega)
        (hj : _ = _)
      rw [this, if_neg (by omega)]
    have hji : j ≠ i := fun h => by rw [h] at hj0; omega
    rw [val_end hji (by rw [h0, rounds_C]; omega), target_P hj0, val_PC hj0 h0 (by omega)]
    refine bad_of (by omega) (by rw [h0, rounds_C]; omega) (by omega)
      (by rw [hj0, rounds_P]; omega) ?_
    rw [h0, hj0]
    simp only [Core]
    rintro (⟨j', hj', hy, -⟩ | ⟨q, hq, s, hs, hx, -, -⟩)
    · rcases Nat.lt_or_ge j' cs.length with hlt | hge
      · have := mul_step (stride n) hlt
        omega
      · have : j' = cs.length := by omega
        subst this
        omega
    · have := mul_step (period n) hq
      have : time n q s ≤ q * period n + 10 * n + 14 := by
        obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
        · rw [time_zero]; omega
        · exact (time_one n q).le
      omega
  · -- P steps against the first counter thread into its wall
    rw [target_P h1] at hj ⊢
    have hj2 : j.val = 2 := by
      have := partner (h := wallP n cs.length - 1) (e := 1) (by rw [h1, rounds_P]; omega)
        (by omega) hj
      rw [this, if_neg (by omega)]
    rw [val_PR h1 (by omega) (by omega)]
    have hy : val (table n cs) j i (target n cs j) = meet n cs.length + top n + 1 ∨
        val (table n cs) j i (target n cs j) = wall n cs.length := by
      have hij : i ≠ j := fun h => by rw [h] at h1; omega
      rcases Nat.eq_zero_or_pos k with hk0 | hk0
      · left
        rw [target_Rk (by omega), val_end hij (by rw [rounds_R _ _ (by omega)]; omega)]
      · right
        rw [target_R (by omega) (by omega)]
        have hjr : wall n cs.length - 1 < roundsOf n cs.length j := by
          show _ < rounds n cs.length j.val
          rw [rounds_R _ _ (by omega)]
          omega
        rw [RoundRobin.val_mid (robin n cs) hij hjr (by omega)]
        have : RoundRobin.rank j i < j.val := by
          unfold RoundRobin.rank
          split_ifs <;> omega
        rw [if_pos this]
        omega
    refine bad_of (by omega) (by rw [h1, rounds_P]; omega) (by omega)
      (by rw [rounds_R _ _ (by omega)]; omega) ?_
    rw [h1, hj2]
    simp only [Core]
    exact Or.inr ⟨rfl, by omega, by omega, by omega⟩
  · -- the last counter thread steps against C above the upper edge of the tail
    rw [target_Rk hk] at hj ⊢
    have hj0 : j.val = 0 := by
      have := partner (h := meet n cs.length + top n + 1) (e := 0)
        (by rw [hk, rounds_R _ _ (by omega)]; omega) (by omega) (hj : _ = _)
      rw [this, if_pos (by omega)]
    have hji : j ≠ i := fun h => by rw [h] at hj0; omega
    rw [val_end hji (by rw [rounds_R _ _ (by omega)]; omega), target_C hj0,
      val_end (Ne.symm hji) (by rw [hj0, rounds_C]; omega)]
    refine bad_of (by omega) (by rw [rounds_R _ _ (by omega)]; omega) (by omega)
      (by rw [hj0, rounds_C]; omega) ?_
    rw [hk, hj0]
    have hk2 : k + 2 ≠ 0 := by omega
    have hk1 : k + 2 ≠ 1 := by omega
    simp only [Core, hk2, hk1, if_true, if_false, Nat.add_sub_cancel]
    unfold LegalR
    rw [if_neg (by omega)]
    omega
  · -- a counter thread steps against the next one into its wall
    have hpos := target_R (n := n) (cs := cs) h2 h3
    rw [hpos] at hj ⊢
    have hj1 : j.val = i.val + 1 := by
      have := partner (h := wall n cs.length - 1) (e := i.val)
        (by rw [rounds_R _ _ h2]; omega) (by omega) hj
      rw [this, if_neg (by omega)]
    have hji : j ≠ i := fun h => by rw [h] at hj1; omega
    have hir : wall n cs.length - 1 < roundsOf n cs.length i := by
      show _ < rounds n cs.length i.val
      rw [rounds_R _ _ h2]
      omega
    rw [RoundRobin.val_mid (robin n cs) hji hir (by omega)]
    have : ¬RoundRobin.rank i j < i.val := by
      unfold RoundRobin.rank
      split_ifs <;> omega
    rw [if_neg this]
    have hy : val (table n cs) j i (target n cs j) = meet n cs.length + top n + 1 ∨
        val (table n cs) j i (target n cs j) = wall n cs.length := by
      have hij : i ≠ j := Ne.symm hji
      rcases (by omega : j.val = k + 2 ∨ j.val < k + 2) with hjk | hjk
      · left
        rw [target_Rk hjk, val_end hij (by rw [rounds_R _ _ (by omega)]; omega)]
      · right
        rw [target_R (by omega) hjk]
        have hjr : wall n cs.length - 1 < roundsOf n cs.length j := by
          show _ < rounds n cs.length j.val
          rw [rounds_R _ _ (by omega)]
          omega
        rw [RoundRobin.val_mid (robin n cs) hij hjr (by omega)]
        have : RoundRobin.rank j i < j.val := by
          unfold RoundRobin.rank
          split_ifs <;> omega
        rw [if_pos this]
        omega
    refine bad_of (by omega) (by rw [rounds_R _ _ h2]; omega) (by omega)
      (by rw [rounds_R _ _ (by omega)]; omega) ?_
    have hi0 : i.val ≠ 0 := by omega
    have hi1 : i.val ≠ 1 := by omega
    have hj0 : j.val ≠ 0 := by omega
    have hj1' : j.val ≠ 1 := by omega
    have hij : i.val ≠ j.val := by omega
    have hlt : i.val < j.val := by omega
    simp only [Core, hi0, hi1, hj0, hj1', hij, hlt, if_true, if_false]
    exact ⟨by omega, by omega, by omega, by omega⟩

open Run in
/-- An accepting computation gives a run to the dead end. -/
theorem complete (h : Accepts n cs) : CReach (table n cs) (target n cs) := by
  have e : stop (k := k) n 0 0 (lift (k := k) fun _ => 0) = vec 0 0 fun _ => 1 := by
    unfold stop
    congr 1
    · simp
    · funext a
      unfold lift
      split_ifs <;> rfl
  have hM := meet_eq n cs.length
  have hF := free_eq n 0
  unfold CReach
  refine start.trans ?_
  rw [← e]
  refine (cycle_run (t' := free n 0) (lift_le (k := k) (n := n) (v := fun _ => 0) fun _ => Nat.zero_le _) (Nat.zero_le _)
    (Or.inl rfl) (Nat.zero_le _) (fun _ => by rw [time_one]; omega) (by omega)).trans ?_
  exact complete_from (Nat.zero_le _) (fun _ => Nat.zero_le _) (by rw [List.drop_zero]; exact h)

end Minerva.Process.Deadlock.Token

/-- info: 'Minerva.Process.Deadlock.Token.Run.complete_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Run.complete_from

/-- info: 'Minerva.Process.Deadlock.Token.deadEnd_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.deadEnd_target

/-- info: 'Minerva.Process.Deadlock.Token.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.complete
