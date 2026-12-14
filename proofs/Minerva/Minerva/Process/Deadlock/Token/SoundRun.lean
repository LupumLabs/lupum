import Minerva.Process.Deadlock.Token.SoundArith

/-!
# A clock, a token and one thread per counter: runs towards the target

## The question

What does a vector know about its counters if it is reached and still reaches `target`?

## What the module owns

* `tC`, `tP`, `tR`, `cv`: the clock, the token thread, the thread of a counter; the counter of
  one thread against another.
* `rank_C_P`, `rank_P_C`, `rank_R_C`, `rank_R_P`, `val_zero`: places in the rounds; counters
  at the origin.
* `one_le_val`, `val_skew`, `start_P`: a counter against the first partner is positive once
  the thread moved; below the target two counters of a thread differ by at most one; P stepping
  against C stands at a round end.
* `target_C`, `target_P`: the target positions of C and P.
* `stall`: a thread whose next cell stays excluded while its partner moves never steps.
* `clock_held`, `absent_held`: the clock at 0 with P at 3 or more, or a counter thread at 0
  with the clock at 2 or more, never reaches the target.
* `legalP_ok`, `legalR_ok`, `badP_ok`: positive cells of a reached vector below the target obey
  the cells of `Defs`; below the target every counter is below its last value (private
  `cv_lt`).

## Non-claims

`stall` is stated for any maze; the rest only for `table`.
-/

namespace Minerva.Process.Deadlock.Token

namespace Sound

open Minerva.Process.Deadlock.Exclusion
open Minerva.Process.Deadlock.Clock (Check le_of_steps legal_of_cReach)

variable {k n : ℕ} {cs : List (Check (k + 1))}

/-- The clock. -/
def tC : Fin (k + 3) := ⟨0, by omega⟩

/-- The token thread. -/
def tP : Fin (k + 3) := ⟨1, by omega⟩

/-- The thread of counter `a`. -/
def tR (a : Fin (k + 1)) : Fin (k + 3) := ⟨a.val + 2, by omega⟩

theorem tP_ne_tC : (tP : Fin (k + 3)) ≠ tC := fun h => by
  have := congrArg Fin.val h
  simp [tP, tC] at this

theorem tR_ne_tC (a : Fin (k + 1)) : tR a ≠ tC := fun h => by
  have := congrArg Fin.val h
  simp [tR, tC] at this

theorem tR_ne_tP (a : Fin (k + 1)) : tR a ≠ tP := fun h => by
  have := congrArg Fin.val h
  simp [tR, tP] at this

/-- The counter of `i` against `j` in `σ`. -/
def cv (n : ℕ) (cs : List (Check (k + 1))) (σ : Fin (k + 3) → ℕ) (i j : Fin (k + 3)) : ℕ :=
  val (table n cs) i j (σ i)

theorem rank_C_P : RoundRobin.rank (tC : Fin (k + 3)) tP = 0 := by
  simp [RoundRobin.rank, tC, tP]

theorem rank_P_C : RoundRobin.rank (tP : Fin (k + 3)) tC = 0 := by
  simp [RoundRobin.rank, tC, tP]

theorem rank_R_C (a : Fin (k + 1)) : RoundRobin.rank (tR a) tC = 0 := by
  simp [RoundRobin.rank, tC, tR]

theorem rank_R_P (a : Fin (k + 1)) : RoundRobin.rank (tR a) tP = 1 := by
  simp [RoundRobin.rank, tP, tR]

private theorem rounds_pos (r t : ℕ) : 0 < rounds n r t := by
  unfold rounds
  split_ifs <;> omega

private theorem val_le_val (i j : Fin (k + 3)) {s s' : ℕ} (h : s ≤ s') :
    val (table n cs) i j s ≤ val (table n cs) i j s' :=
  (List.take_sublist_take_left h).count_le j

theorem val_zero (i j : Fin (k + 3)) : val (table n cs) i j 0 = 0 := by
  simp [val]

private theorem step_C_zero : ((table n cs).steps tC)[0]? = some tP := by
  have := RoundRobin.step_mid (robin n cs) tC (h := 0) (e := 0) (rounds_pos _ _) (by omega)
  rw [Nat.zero_mul, Nat.zero_add] at this
  rw [this]
  congr 1

private theorem step_R_zero (a : Fin (k + 1)) : ((table n cs).steps (tR a))[0]? = some tC := by
  have := RoundRobin.step_mid (robin n cs) (tR a) (h := 0) (e := 0) (rounds_pos _ _) (by omega)
  rw [Nat.zero_mul, Nat.zero_add] at this
  rw [this]
  congr 1

private theorem target_le (i : Fin (k + 3)) :
    target n cs i ≤ (rounds n cs.length i.val - 1) * (k + 2) := by
  have hW : 1 ≤ wall n cs.length := by unfold wall; omega
  have hWP : 1 ≤ wallP n cs.length := by unfold wallP meet; omega
  have hi := i.isLt
  unfold target rounds
  split_ifs with h0 h1 h2
  · exact Nat.mul_le_mul_right _ (by omega)
  · rw [show wallP n cs.length + 2 - 1 = (wallP n cs.length - 1) + 2 by omega, Nat.add_mul]
    omega
  · exact Nat.mul_le_mul_right _ (by unfold wall; omega)
  · rw [show wall n cs.length + 2 - 1 = (wall n cs.length - 1) + 2 by omega, Nat.add_mul]
    omega

private theorem pos_le {σ : Fin (k + 3) → ℕ}
    (hg : Relation.ReflTransGen (CStep (table n cs)) σ (target n cs)) (i : Fin (k + 3)) :
    σ i ≤ (rounds n cs.length i.val - 1) * (k + 2) :=
  (le_of_steps _ hg i).trans (target_le i)

/-- Below the target every counter is below its last value. -/
private theorem cv_lt {σ : Fin (k + 3) → ℕ}
    (hg : Relation.ReflTransGen (CStep (table n cs)) σ (target n cs)) {i j : Fin (k + 3)}
    (hij : j ≠ i) : cv n cs σ i j < rounds n cs.length i.val := by
  have h1 := val_le_val (n := n) (cs := cs) i j (pos_le hg i)
  have h2 := RoundRobin.val_round (robin n cs) hij
    (h := rounds n cs.length i.val - 1) (Nat.sub_le _ _)
  have h3 := rounds_pos (n := n) cs.length i.val
  unfold cv
  omega

/-- A thread that moved has a positive counter against its first partner. -/
theorem one_le_val {i j : Fin (k + 3)} (hij : j ≠ i) (hr : RoundRobin.rank i j = 0) {pos : ℕ}
    (hpos : 1 ≤ pos) : 1 ≤ val (table n cs) i j pos := by
  have h1 := RoundRobin.val_mid (robin n cs) hij (h := 0) (e := 1) (rounds_pos _ _) (by omega)
  rw [hr, if_pos Nat.zero_lt_one, Nat.zero_mul, Nat.zero_add] at h1
  have h2 := val_le_val (n := n) (cs := cs) i j hpos
  omega

/-- Two counters of one thread differ by at most one, the earlier partner ahead. -/
theorem val_skew {σ : Fin (k + 3) → ℕ}
    (hg : Relation.ReflTransGen (CStep (table n cs)) σ (target n cs)) {i j j' : Fin (k + 3)}
    (hj : j ≠ i) (hj' : j' ≠ i) (hr : RoundRobin.rank i j ≤ RoundRobin.rank i j') :
    cv n cs σ i j' ≤ cv n cs σ i j ∧ cv n cs σ i j ≤ cv n cs σ i j' + 1 := by
  have hpos : σ i ≤ roundsOf n cs.length i * (k + 2) :=
    (pos_le hg i).trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  unfold cv
  rcases RoundRobin.pos_cases (R := roundsOf n cs.length) i hpos with hp | ⟨h, e, hh, he, hp⟩
  · rw [hp, RoundRobin.val_round (robin n cs) hj le_rfl,
      RoundRobin.val_round (robin n cs) hj' le_rfl]
    omega
  · rw [hp, RoundRobin.val_mid (robin n cs) hj hh he.le,
      RoundRobin.val_mid (robin n cs) hj' hh he.le]
    split_ifs <;> omega

/-- P about to step against C stands at a round end: all its counters agree. -/
theorem start_P {pos : ℕ} (hs : ((table n cs).steps tP)[pos]? = some tC) {j : Fin (k + 3)}
    (hjP : j ≠ tP) : val (table n cs) tP j pos = val (table n cs) tP tC pos := by
  have hlt : pos < roundsOf n cs.length (tP : Fin (k + 3)) * (k + 2) := by
    have := (List.getElem?_eq_some_iff.mp hs).1
    rw [RoundRobin.length_steps (robin n cs)] at this
    exact this
  rcases RoundRobin.pos_cases (R := roundsOf n cs.length) tP hlt.le with hp | ⟨h, e, hh, he, hp⟩
  · omega
  · have hm := RoundRobin.step_mid (robin n cs) tP hh he
    rw [← hp, hs] at hm
    have h1 := RoundRobin.rank_nth tP he
    rw [← Option.some_inj.mp hm, rank_P_C] at h1
    subst h1
    rw [hp, RoundRobin.val_mid (robin n cs) hjP hh (Nat.zero_le _),
      RoundRobin.val_mid (robin n cs) tP_ne_tC.symm hh (Nat.zero_le _)]
    simp

private theorem le_update {Θ : Type*} [DecidableEq Θ] (τ : Θ → ℕ) (t x : Θ) :
    τ x ≤ Function.update τ t (τ t + 1) x := by
  by_cases hx : x = t
  · subst hx
    rw [Function.update_self]
    omega
  · rw [Function.update_of_ne hx]

/-- A thread whose next cell stays excluded while its partner moves never steps. -/
theorem stall {Θ : Type*} [LinearOrder Θ] (M : Maze Θ) {τ τ' : Θ → ℕ}
    (hrun : Relation.ReflTransGen (CStep M) τ τ') {i j : Θ} {B : ℕ}
    (hj : (M.steps i)[τ i]? = some j)
    (hbad : ∀ q, val M j i (τ j) ≤ q → q < B → M.bad i j (val M i j (τ i) + 1) q)
    (hB : val M j i (τ' j) < B) : τ' i = τ i := by
  revert hj hbad
  induction hrun using Relation.ReflTransGen.head_induction_on with
  | refl => intro _ _; rfl
  | @head τ0 τ1 hs hrest ih =>
    intro hj hbad
    have hrun := Relation.ReflTransGen.head hs hrest
    obtain ⟨t, ⟨j', hj', hen⟩, rfl⟩ := hs
    by_cases hti : t = i
    · subst hti
      rw [hj] at hj'
      obtain rfl := Option.some_inj.mp hj'
      exfalso
      refine hen (hbad _ le_rfl (lt_of_le_of_lt ?_ hB))
      exact (List.take_sublist_take_left (le_of_steps M hrun j)).count_le t
    · have e : Function.update τ0 t (τ0 t + 1) i = τ0 i :=
        Function.update_of_ne (Ne.symm hti) ..
      rw [← e]
      apply ih
      · rw [e]
        exact hj
      · intro q hq hqB
        rw [e]
        refine hbad q (le_trans ?_ hq) hqB
        exact (List.take_sublist_take_left (le_update τ0 t j)).count_le i

theorem target_C : target n cs tC = meet n cs.length * (k + 2) := by
  simp [target, tC]

theorem target_P : target n cs tP = (wallP n cs.length - 1) * (k + 2) + 1 := by
  simp [target, tP]

/-- The clock at 0 with P at 3 or more against it never reaches the target. -/
theorem clock_held {σ : Fin (k + 3) → ℕ}
    (hg : Relation.ReflTransGen (CStep (table n cs)) σ (target n cs)) (h0 : σ tC = 0)
    (h3 : 3 ≤ cv n cs σ tP tC) : False := by
  have hB := cv_lt (σ := target n cs) Relation.ReflTransGen.refl (i := tP) (j := tC)
    tP_ne_tC.symm
  have hs := stall (table n cs) hg (i := tC) (j := tP) (B := rounds n cs.length 1)
    (by rw [h0]; exact step_C_zero) (fun q hq hqB => by
      rw [h0, val_zero]
      have hC : 2 ≤ rounds n cs.length 0 := by unfold rounds; simp
      show 0 < 1 ∧ 1 < rounds n cs.length 0 ∧ 0 < q ∧ q < rounds n cs.length 1 ∧
        Core n cs 0 1 1 q
      refine ⟨Nat.one_pos, by omega, by unfold cv at h3; omega, hqB, ?_⟩
      unfold Core
      rw [if_neg (by decide), if_pos rfl, if_pos rfl]
      exact not_legalP_one _ (by unfold cv at h3; omega)) hB
  rw [h0, target_C] at hs
  have : 0 < meet n cs.length * (k + 2) :=
    Nat.mul_pos (by unfold meet tailStart; omega) (by omega)
  omega

private theorem target_R_pos (a : Fin (k + 1)) : 0 < target n cs (tR a) := by
  show 0 < (if a.val + 2 = 0 then _ else if a.val + 2 = 1 then _ else
    if a.val + 2 = k + 2 then _ else _)
  rw [if_neg (by omega), if_neg (by omega)]
  split_ifs
  · exact Nat.mul_pos (by omega) (by omega)
  · have : (tR a).val = a.val + 2 := rfl
    omega

/-- A counter thread at 0 with the clock at 2 or more against it never reaches the target. -/
theorem absent_held {σ : Fin (k + 3) → ℕ}
    (hg : Relation.ReflTransGen (CStep (table n cs)) σ (target n cs)) (a : Fin (k + 1))
    (h0 : σ (tR a) = 0) (h2 : 2 ≤ cv n cs σ tC (tR a)) : False := by
  have hB := cv_lt (σ := target n cs) Relation.ReflTransGen.refl (i := tC) (j := tR a)
    (tR_ne_tC a)
  have hs := stall (table n cs) hg (i := tR a) (j := tC) (B := rounds n cs.length 0)
    (by rw [h0]; exact step_R_zero a) (fun q hq hqB => by
      rw [h0, val_zero]
      have hR : 2 ≤ rounds n cs.length (a.val + 2) := by unfold rounds; simp
      show 0 < 1 ∧ 1 < rounds n cs.length (a.val + 2) ∧ 0 < q ∧ q < rounds n cs.length 0 ∧
        Core n cs (a.val + 2) 0 1 q
      refine ⟨Nat.one_pos, by omega, by unfold cv at h2; omega, hqB, ?_⟩
      unfold Core
      rw [if_neg (by omega), if_neg (by omega), if_pos rfl, if_neg (by omega),
        Nat.add_sub_cancel]
      exact not_legalR_one _ (by unfold cv at h2; omega)) hB
  rw [h0] at hs
  have hpos := target_R_pos (n := n) (cs := cs) a
  omega

private theorem bad_self (i : Fin (k + 3)) (p q : ℕ) : ¬(table n cs).bad i i p q := by
  rintro ⟨-, -, -, -, h⟩
  unfold Core at h
  simp at h

/-- Positive cells of a reached vector below the target are not excluded. -/
private theorem core_ok {σ : Fin (k + 3) → ℕ} (hr : CReach (table n cs) σ)
    (hg : Relation.ReflTransGen (CStep (table n cs)) σ (target n cs)) {i j : Fin (k + 3)}
    (hij : j ≠ i) (hp : 0 < cv n cs σ i j) (hq : 0 < cv n cs σ j i) :
    ¬Core n cs i.val j.val (cv n cs σ i j) (cv n cs σ j i) := fun hc =>
  legal_of_cReach (table n cs) bad_self hr i j
    ⟨hp, cv_lt hg hij, hq, cv_lt hg (Ne.symm hij), hc⟩

theorem legalP_ok {σ : Fin (k + 3) → ℕ} (hr : CReach (table n cs) σ)
    (hg : Relation.ReflTransGen (CStep (table n cs)) σ (target n cs))
    (hp : 0 < cv n cs σ tC tP) (hq : 0 < cv n cs σ tP tC) :
    LegalP n cs.length (cv n cs σ tC tP) (cv n cs σ tP tC) := by
  have h := core_ok hr hg tP_ne_tC hp hq
  change ¬Core n cs 0 1 _ _ at h
  unfold Core at h
  rw [if_neg (by decide), if_pos rfl, if_pos rfl] at h
  exact not_not.mp h

theorem legalR_ok {σ : Fin (k + 3) → ℕ} (hr : CReach (table n cs) σ)
    (hg : Relation.ReflTransGen (CStep (table n cs)) σ (target n cs)) (a : Fin (k + 1))
    (hp : 0 < cv n cs σ tC (tR a)) (hq : 0 < cv n cs σ (tR a) tC) :
    LegalR n cs.length k a.val (cv n cs σ tC (tR a)) (cv n cs σ (tR a) tC) := by
  have h := core_ok hr hg (tR_ne_tC a) hp hq
  change ¬Core n cs 0 (a.val + 2) _ _ at h
  unfold Core at h
  rw [if_neg (by omega), if_pos rfl, if_neg (by omega), Nat.add_sub_cancel] at h
  exact not_not.mp h

theorem badP_ok {σ : Fin (k + 3) → ℕ} (hr : CReach (table n cs) σ)
    (hg : Relation.ReflTransGen (CStep (table n cs)) σ (target n cs)) (a : Fin (k + 1))
    (hp : 0 < cv n cs σ tP (tR a)) (hq : 0 < cv n cs σ (tR a) tP) :
    ¬BadP n cs a.val (cv n cs σ tP (tR a)) (cv n cs σ (tR a) tP) := by
  have h := core_ok hr hg (tR_ne_tP a) hp hq
  change ¬Core n cs 1 (a.val + 2) _ _ at h
  unfold Core at h
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl,
    Nat.add_sub_cancel] at h
  exact h

end Sound

end Minerva.Process.Deadlock.Token

/-- info: 'Minerva.Process.Deadlock.Token.Sound.tP_ne_tC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Sound.tP_ne_tC

/-- info: 'Minerva.Process.Deadlock.Token.Sound.tR_ne_tC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Sound.tR_ne_tC

/-- info: 'Minerva.Process.Deadlock.Token.Sound.tR_ne_tP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Sound.tR_ne_tP

/-- info: 'Minerva.Process.Deadlock.Token.Sound.rank_C_P' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Sound.rank_C_P

/-- info: 'Minerva.Process.Deadlock.Token.Sound.rank_P_C' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Sound.rank_P_C

/-- info: 'Minerva.Process.Deadlock.Token.Sound.rank_R_C' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Sound.rank_R_C

/-- info: 'Minerva.Process.Deadlock.Token.Sound.rank_R_P' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Sound.rank_R_P

/-- info: 'Minerva.Process.Deadlock.Token.Sound.val_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Sound.val_zero

/-- info: 'Minerva.Process.Deadlock.Token.Sound.one_le_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Sound.one_le_val

/-- info: 'Minerva.Process.Deadlock.Token.Sound.val_skew' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Sound.val_skew

/-- info: 'Minerva.Process.Deadlock.Token.Sound.start_P' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Sound.start_P

/-- info: 'Minerva.Process.Deadlock.Token.Sound.stall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Sound.stall

/-- info: 'Minerva.Process.Deadlock.Token.Sound.target_C' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Sound.target_C

/-- info: 'Minerva.Process.Deadlock.Token.Sound.target_P' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Sound.target_P

/-- info: 'Minerva.Process.Deadlock.Token.Sound.clock_held' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Sound.clock_held

/-- info: 'Minerva.Process.Deadlock.Token.Sound.absent_held' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Sound.absent_held

/-- info: 'Minerva.Process.Deadlock.Token.Sound.legalP_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Sound.legalP_ok

/-- info: 'Minerva.Process.Deadlock.Token.Sound.legalR_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Sound.legalR_ok

/-- info: 'Minerva.Process.Deadlock.Token.Sound.badP_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Sound.badP_ok
