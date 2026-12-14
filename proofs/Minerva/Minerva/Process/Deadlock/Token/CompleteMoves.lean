import Minerva.Process.Deadlock.Token.CompleteCells

/-!
# A clock, a token and one thread per counter: three moves

## The question

The honest run of `Complete` stops at vectors where the clock and the counter threads stand at
round ends and the token thread one step into a round. Which cells must be legal for the clock,
for the counter threads, or for the token thread to move on from such a vector?

## What the module owns

* `vec`: C at the end of round `tc`, P one step into round `tp`, counter thread `a` at the end of
  round `tr a`; `vec_C`, `vec_P`, `vec_R`, `vec_le`.
* `val_end`, `val_PC`, `val_PR`, `rank_cases`: the counters of these threads.
* `move_C`: C takes one round. `move_R`: the counter threads run to later round ends. `move_P`:
  P runs to a later round, one step in. Each from the cells of its own steps only.
* `start`: from the origin to `vec 0 0 1`.

## Non-claims

The cell hypotheses are discharged in `CompleteStops`; nothing here about boxes or walls.
-/

namespace Minerva.Process.Deadlock.Token.Run

open Minerva.Process.Deadlock.Exclusion
open Minerva.Process.Deadlock.RoundRobin (rank Robin)
open Minerva.Process.Deadlock.Clock (Check)

variable {k : ℕ} {n : ℕ} {cs : List (Check (k + 1))}

/-- C at the end of round `tc`, P one step into round `tp`, counter thread `a` at the end of
round `tr a`. -/
def vec (tc tp : ℕ) (tr : ℕ → ℕ) : Fin (k + 3) → ℕ := fun i =>
  if i.val = 0 then tc * (k + 2) else if i.val = 1 then tp * (k + 2) + 1
  else tr (i.val - 2) * (k + 2)

theorem vec_C {tc tp : ℕ} {tr : ℕ → ℕ} {i : Fin (k + 3)} (hi : i.val = 0) :
    vec tc tp tr i = tc * (k + 2) := by
  unfold vec
  rw [if_pos hi]

theorem vec_P {tc tp : ℕ} {tr : ℕ → ℕ} {i : Fin (k + 3)} (hi : i.val = 1) :
    vec tc tp tr i = tp * (k + 2) + 1 := by
  unfold vec
  rw [if_neg (by omega), if_pos hi]

theorem vec_R {tc tp : ℕ} {tr : ℕ → ℕ} {i : Fin (k + 3)} (hi : 2 ≤ i.val) :
    vec tc tp tr i = tr (i.val - 2) * (k + 2) := by
  unfold vec
  rw [if_neg (by omega), if_neg (by omega)]

private theorem vec_le {tc tp : ℕ} {tr : ℕ → ℕ} (htc : tc ≤ meet n cs.length + 2)
    (htp : tp < wallP n cs.length + 2) (htr : ∀ a, tr a ≤ wall n cs.length + 2)
    (i : Fin (k + 3)) : vec tc tp tr i ≤ roundsOf n cs.length i * (k + 2) := by
  unfold roundsOf
  rcases Nat.lt_or_ge i.val 2 with h | h
  · rcases (by omega : i.val = 0 ∨ i.val = 1) with h0 | h1
    · rw [vec_C h0, h0, rounds_C]
      exact Nat.mul_le_mul_right _ htc
    · rw [vec_P h1, h1, rounds_P]
      have := Nat.mul_le_mul_right (k + 2) (Nat.succ_le_of_lt htp)
      rw [Nat.succ_mul] at this
      omega
  · rw [vec_R h, rounds_R _ _ h]
    exact Nat.mul_le_mul_right _ (htr _)

/-! ## Counters -/

theorem val_end {i j : Fin (k + 3)} (hji : j ≠ i) {c : ℕ} (hc : c ≤ rounds n cs.length i.val) :
    val (table n cs) i j (c * (k + 2)) = c :=
  RoundRobin.val_round (robin n cs) hji hc

theorem val_PC {i j : Fin (k + 3)} (hi : i.val = 1) (hj : j.val = 0) {c : ℕ}
    (hc : c < wallP n cs.length + 2) : val (table n cs) i j (c * (k + 2) + 1) = c + 1 := by
  have hji : j ≠ i := fun h => by rw [h] at hj; omega
  have hc' : c < roundsOf n cs.length i := by
    show c < rounds n cs.length i.val
    rw [hi, rounds_P]
    exact hc
  rw [RoundRobin.val_mid (robin n cs) hji hc' (by omega : 1 ≤ k + 2)]
  have : rank i j < 1 := by unfold rank; split_ifs <;> omega
  rw [if_pos this]

theorem val_PR {i j : Fin (k + 3)} (hi : i.val = 1) (hj : 2 ≤ j.val) {c : ℕ}
    (hc : c < wallP n cs.length + 2) : val (table n cs) i j (c * (k + 2) + 1) = c := by
  have hji : j ≠ i := fun h => by rw [h] at hj; omega
  have hc' : c < roundsOf n cs.length i := by
    show c < rounds n cs.length i.val
    rw [hi, rounds_P]
    exact hc
  rw [RoundRobin.val_mid (robin n cs) hji hc' (by omega : 1 ≤ k + 2)]
  have : ¬rank i j < 1 := by unfold rank; split_ifs <;> omega
  rw [if_neg this, Nat.add_zero]

theorem rank_cases {i j : Fin (k + 3)} (hji : j ≠ i) :
    (j.val < i.val ∧ rank i j = j.val) ∨ (i.val < j.val ∧ rank i j = j.val - 1) := by
  have : j.val ≠ i.val := fun h => hji (Fin.ext h)
  unfold rank
  split_ifs <;> omega

private theorem ne_val {i j : Fin (k + 3)} (hji : j ≠ i) : j.val ≠ i.val :=
  fun h => hji (Fin.ext h)

/-- A thread that stands has no step to check. -/
private theorem stands {a b x : ℕ} (h : a = b) (h1 : a ≤ x) (h2 : x < b) : False := by omega

/-! ## Moves -/

/-- C takes one round. -/
theorem move_C {tc tp : ℕ} {tr : ℕ → ℕ} (htc : tc + 1 ≤ meet n cs.length + 2)
    (htp : tp < wallP n cs.length + 2) (htr : ∀ a, tr a ≤ wall n cs.length + 2)
    (hP : LegalP n cs.length (tc + 1) (tp + 1))
    (hR : ∀ a, a ≤ k → LegalR n cs.length k a (tc + 1) (tr a)) :
    Relation.ReflTransGen (CStep (table n cs)) (vec tc tp tr) (vec (tc + 1) tp tr) := by
  apply run_all (robin n cs)
  · intro i
    unfold vec
    split_ifs
    · exact Nat.mul_le_mul_right _ (Nat.le_succ tc)
    · exact le_rfl
    · exact le_rfl
  · exact vec_le htc htp htr
  · intro i j hji h h1 h2 q hq1 hq2
    have hjv := j.isLt
    have hr := rank_cases hji
    have hne := ne_val hji
    rcases Nat.lt_or_ge i.val 1 with hi | hi
    swap
    · refine (stands ?_ h1 h2).elim
      unfold vec
      split_ifs <;> first | rfl | omega
    have hi0 : i.val = 0 := by omega
    rw [vec_C hi0] at h1 h2
    have hh : h = tc := by
      rcases le_cases (c := tc) (f := 0) (by omega : rank i j < k + 2) h1 with h3 | h3 <;>
        rcases lt_cases (c := tc + 1) (Nat.zero_le (k + 2)) h2 with h4 | h4 <;>
        omega
    subst hh
    have hq : q = vec h tp tr j := by
      refine le_antisymm ?_ hq1
      unfold vec at hq2 ⊢
      rw [if_neg (by omega)] at hq2 ⊢
      exact hq2
    subst hq
    rcases (by omega : j.val = 1 ∨ 2 ≤ j.val) with hj1 | hj2
    · rw [vec_P hj1, val_PC hj1 hi0 htp]
      exact nb_CP hi0 hj1 hP
    · rw [vec_R hj2, val_end (Ne.symm hji) (by rw [rounds_R _ _ hj2]; exact htr _)]
      exact nb_CR hi0 hj2 (hR _ (by omega))

/-- The counter threads run to later round ends while C and P stand. -/
theorem move_R {tc tp : ℕ} {tr tr' : ℕ → ℕ} (htc : tc ≤ meet n cs.length + 2)
    (htp : tp < wallP n cs.length + 2) (hle : ∀ a, tr a ≤ tr' a)
    (hW : ∀ a, tr' a < wall n cs.length)
    (hC : ∀ a h, a ≤ k → tr a ≤ h → h < tr' a → LegalR n cs.length k a tc (h + 1))
    (hP : ∀ a h, a ≤ k → tr a ≤ h → h < tr' a → ¬BadP n cs a tp (h + 1)) :
    Relation.ReflTransGen (CStep (table n cs)) (vec tc tp tr) (vec tc tp tr') := by
  apply run_all (robin n cs)
  · intro i
    unfold vec
    split_ifs
    · exact le_rfl
    · exact le_rfl
    · exact Nat.mul_le_mul_right _ (hle _)
  · exact vec_le htc htp fun a => by have := hW a; omega
  · intro i j hji h h1 h2 q hq1 hq2
    have hjv := j.isLt
    have hiv := i.isLt
    have hr := rank_cases hji
    have hne := ne_val hji
    rcases Nat.lt_or_ge i.val 2 with hi | hi
    · refine (stands ?_ h1 h2).elim
      unfold vec
      split_ifs <;> first | rfl | omega
    rw [vec_R hi] at h1 h2
    have hh1 : tr (i.val - 2) ≤ h := by
      rcases le_cases (c := tr (i.val - 2)) (f := 0) (by omega : rank i j < k + 2) h1
        with h3 | h3 <;> omega
    have hh2 : h < tr' (i.val - 2) := by
      rcases lt_cases (c := tr' (i.val - 2)) (Nat.zero_le (k + 2)) h2
        with h4 | h4 <;> omega
    rcases (by omega : j.val = 0 ∨ j.val = 1 ∨ 2 ≤ j.val) with hj0 | hj1 | hj2
    · have hq : q = tc * (k + 2) := by
        rw [vec_C hj0] at hq1 hq2
        omega
      rw [hq, val_end (Ne.symm hji) (by rw [hj0, rounds_C]; exact htc)]
      exact nb_RC hi hj0 (hC _ _ (by omega) hh1 hh2)
    · have hq : q = tp * (k + 2) + 1 := by
        rw [vec_P hj1] at hq1 hq2
        omega
      rw [hq, val_PR hj1 hi htp]
      exact nb_RP hi hj1 (hP _ _ (by omega) hh1 hh2)
    · rw [vec_R hj2] at hq2
      have hv := val_mono (table n cs) j i hq2
      have hW' := hW (j.val - 2)
      rw [val_end (Ne.symm hji) (by rw [rounds_R _ _ hj2]; omega)] at hv
      have hWi := hW (i.val - 2)
      exact nb_RR hi hj2 (fun _ => by omega) (fun _ => by omega)

/-- P runs from one step into round `tp` to one step into round `tp'` while C and the counter
threads stand. -/
theorem move_P {tc tp tp' : ℕ} {tr : ℕ → ℕ} (htc : tc ≤ meet n cs.length + 2) (hle : tp ≤ tp')
    (htp : tp' < wallP n cs.length + 2) (htr : ∀ a, tr a ≤ wall n cs.length + 2)
    (hC : ∀ h, tp + 1 ≤ h → h ≤ tp' → LegalP n cs.length tc (h + 1))
    (hR : ∀ a h, a ≤ k → tp ≤ h → h < tp' → ¬BadP n cs a (h + 1) (tr a)) :
    Relation.ReflTransGen (CStep (table n cs)) (vec tc tp tr) (vec tc tp' tr) := by
  apply run_all (robin n cs)
  · intro i
    unfold vec
    split_ifs
    · exact le_rfl
    · have := Nat.mul_le_mul_right (k + 2) hle
      omega
    · exact le_rfl
  · exact vec_le htc htp htr
  · intro i j hji h h1 h2 q hq1 hq2
    have hjv := j.isLt
    have hr := rank_cases hji
    have hne := ne_val hji
    rcases (by omega : i.val = 1 ∨ i.val ≠ 1) with hi1 | hi1
    swap
    · refine (stands ?_ h1 h2).elim
      unfold vec
      split_ifs <;> rfl
    rw [vec_P hi1] at h1 h2
    rcases (by omega : j.val = 0 ∨ 2 ≤ j.val) with hj0 | hj2
    · have hh1 : tp + 1 ≤ h := by
        rcases le_cases (by omega : rank i j < k + 2) h1 with h3 | h3 <;> omega
      have hh2 : h ≤ tp' := by
        rcases lt_cases (by omega : 1 ≤ k + 2) h2 with h4 | h4 <;> omega
      have hq : q = tc * (k + 2) := by
        rw [vec_C hj0] at hq1 hq2
        omega
      rw [hq, val_end (Ne.symm hji) (by rw [hj0, rounds_C]; exact htc)]
      exact nb_PC hi1 hj0 (hC h hh1 hh2)
    · have hh1 : tp ≤ h := by
        rcases le_cases (by omega : rank i j < k + 2) h1 with h3 | h3 <;> omega
      have hh2 : h < tp' := by
        rcases lt_cases (by omega : 1 ≤ k + 2) h2 with h4 | h4 <;> omega
      have hq : q = tr (j.val - 2) * (k + 2) := by
        rw [vec_R hj2] at hq1 hq2
        omega
      rw [hq, val_end (Ne.symm hji) (by rw [rounds_R _ _ hj2]; exact htr _)]
      exact nb_PR hi1 hj2 (hR _ h (by omega) hh1 hh2)

/-- From the origin every counter thread takes one round and P one step. -/
theorem start :
    Relation.ReflTransGen (CStep (table n cs)) (fun _ => 0) (vec 0 0 fun _ => 1) := by
  have hv0 : ∀ i : Fin (k + 3), vec (k := k) 0 0 (fun _ => 0) i = if i.val = 1 then 1 else 0 := by
    intro i
    unfold vec
    split_ifs <;> simp_all
  have hW := wall_eq n cs.length
  have hWP := wallP_eq n cs.length
  have hM := meet_eq n cs.length
  refine (run_all (robin n cs) (σ' := vec 0 0 fun _ => 0) ?_ ?_ ?_).trans ?_
  · intro i
    exact Nat.zero_le _
  · exact vec_le (by omega) (by omega) fun _ => by omega
  · intro i j hji h h1 h2 q hq1 hq2 hb
    have hpos := hb.2.2.1
    rcases (by omega : j.val = 1 ∨ j.val ≠ 1) with hj1 | hj1
    · have hi1 : i.val ≠ 1 := fun h => hji (Fin.ext (by rw [hj1, h]))
      rw [hv0, if_neg hi1] at h2
      omega
    · rw [hv0, if_neg hj1] at hq2
      have hq : q = 0 := by omega
      subst hq
      simp [val] at hpos
  · apply move_R (by omega) (by omega) (fun _ => by omega) (fun _ => by omega)
    · intro a h _ h1 h2
      have : h = 0 := by omega
      subst this
      unfold LegalR
      rw [if_pos (by rw [tailStart_eq]; omega)]
      exact Or.inl ⟨0, Nat.zero_le _, Or.inr rfl⟩
    · intro a h _ h1 h2
      have : h = 0 := by omega
      subst this
      rintro (hb | ⟨-, hx, -⟩)
      · obtain ⟨q, hq, s, v, -, -, hx, -⟩ := box_unpack hb
        rw [col_eq] at hx
        omega
      · omega

end Minerva.Process.Deadlock.Token.Run

/-- info: 'Minerva.Process.Deadlock.Token.Run.vec_C' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Run.vec_C

/-- info: 'Minerva.Process.Deadlock.Token.Run.vec_P' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Run.vec_P

/-- info: 'Minerva.Process.Deadlock.Token.Run.vec_R' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Run.vec_R

/-- info: 'Minerva.Process.Deadlock.Token.Run.val_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Run.val_end

/-- info: 'Minerva.Process.Deadlock.Token.Run.val_PC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Run.val_PC

/-- info: 'Minerva.Process.Deadlock.Token.Run.val_PR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Run.val_PR

/-- info: 'Minerva.Process.Deadlock.Token.Run.rank_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Run.rank_cases

/-- info: 'Minerva.Process.Deadlock.Token.Run.move_C' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Run.move_C

/-- info: 'Minerva.Process.Deadlock.Token.Run.move_R' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Run.move_R

/-- info: 'Minerva.Process.Deadlock.Token.Run.move_P' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Run.move_P

/-- info: 'Minerva.Process.Deadlock.Token.Run.start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Run.start
