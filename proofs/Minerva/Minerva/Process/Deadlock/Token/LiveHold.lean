import Minerva.Process.Deadlock.Token.LiveShape

/-!
# A clock, a token and one thread per counter: chains of holds

## The question

Following "is held by" from a thread other than C, which threads come next? In a dead end every
unfinished thread is held by its next partner; does every such chain reach C?

## What the module owns

* `ne_of_val`: threads with distinct indices differ.
* `p_of_rp`: a counter thread held by P makes P held by C.
* `c_of_pr_box`: P held by a counter thread at a box makes that thread held by C.
* `c_of_rr_down`: a counter thread held by the one below it makes the lower one held by C.
* `held_by_c`: in a legal dead end some thread is held by C (else a rank decreases along every
  hold: C, then P, then the counter threads upwards).
* `up_chain`: from a counter thread not held by the one below it, the holds climb through the
  counter threads by walls until one is held by C or P.

## Non-claims

`p_of_rp`, `c_of_pr_box`, `c_of_rr_down` assume no dead end, only a vector without excluded
pairs; `held_by_c` and `up_chain` need the dead end.
-/

namespace Minerva.Process.Deadlock.Token.Liveness

open Minerva.Process.Deadlock.Exclusion
open Minerva.Process.Deadlock.Token
open Minerva.Process.Deadlock.Clock (Check Blocked blocked_of_deadEnd unfinished_of_blocked
  not_deadEnd_of_rank)

variable {k n : ℕ} {cs : List (Check (k + 1))} {σ : Fin (k + 3) → ℕ}

theorem ne_of_val {a b : Fin (k + 3)} (h : a.val ≠ b.val) : a ≠ b := fun e => h (e ▸ rfl)

/-- A counter thread held by P makes P held by C. -/
theorem p_of_rp (hl : Legal n cs σ) {i j l : Fin (k + 3)} (hi : 2 ≤ i.val) (hj : j.val = 1)
    (h1 : Blocked (table n cs) σ i j) (h2 : Blocked (table n cs) σ j l) : l.val = 0 := by
  obtain ⟨hbox, hrp⟩ := rp_block hl hi hj h1
  by_contra hl0
  obtain ⟨hP, -, -, hlj, hcnt⟩ := shape h2
  have hl2 : 2 ≤ l.val := by
    have : l.val ≠ 1 := fun h => hlj (Fin.ext (h.trans hj.symm))
    omega
  have hbad := pr_block hj hl2 h2
  have hX := hcnt i (ne_of_val (by omega))
  have hL := hcnt l hlj
  rw [if_neg (lt_irrefl _)] at hL
  rw [hL] at hbad
  rcases hrp with ⟨q, hq, s, hs, v, hv, hxc, -⟩ | ⟨ha, hxw, -⟩
  · have hcw := col_lt_wallP (n := n) hq hs
    rcases hbad with hb2 | ⟨-, hw, -⟩
    · obtain ⟨q', hq', s', hs', -, -, hc', -⟩ := box_unpack hb2
      by_cases hil : i.val < l.val
      · rw [if_pos hil] at hX
        rcases hbox with hb | ⟨-, hw, -⟩
        · rw [hX] at hb
          have := box_guard hb hb2
          omega
        · omega
      · rw [if_neg hil] at hX
        exact col_succ_ne (n := n) (q := q) (q' := q') hs hs' (by omega)
    · split at hX <;> omega
  · rcases hbad with hb2 | ⟨hl0', hw, -⟩
    · obtain ⟨q', hq', s', hs', -, -, hc', -⟩ := box_unpack hb2
      have := col_lt_wallP (n := n) hq' hs'
      split at hX <;> omega
    · rw [if_neg (by omega)] at hX
      omega

/-- P held by a counter thread at a box makes that thread held by C. -/
theorem c_of_pr_box (hl : Legal n cs σ) {i j l : Fin (k + 3)} (hi : i.val = 1) (hj : 2 ≤ j.val)
    (h1 : Blocked (table n cs) σ i j)
    (hbox : Box n cs (j.val - 2) (val (table n cs) i j (σ i) + 1) (val (table n cs) j i (σ j)))
    (h2 : Blocked (table n cs) σ j l) : l.val = 0 := by
  by_contra hl0
  obtain ⟨q, hq, s, hs, v, hv, -, hlo, hhi⟩ := box_unpack hbox
  have h6 := six_le_time (n := n) q s
  have hw := row_lt_wall (n := n) hq hs hv
  obtain ⟨hR, -, -, hlj, hcnt⟩ := shape h2
  have hY := hcnt i (ne_of_val (by omega))
  have hL := hcnt l hlj
  rw [if_neg (lt_irrefl _)] at hL
  rcases Nat.lt_or_ge l.val 2 with hl2 | hl2
  · have : l = i := Fin.ext (by omega)
    subst this
    exact two hl h1 h2
  · rcases rr_block hl hj hl2 h2 with ⟨-, e, -⟩ | ⟨-, -, e⟩ <;> split at hY <;> omega

/-- A counter thread held by the one below it makes the lower one held by C. -/
private theorem c_of_rr_down (hl : Legal n cs σ) {i j l : Fin (k + 3)} (hi : 2 ≤ i.val)
    (hj : 2 ≤ j.val) (hij : i.val = j.val + 1) (h1 : Blocked (table n cs) σ i j)
    (h2 : Blocked (table n cs) σ j l) : l.val = 0 := by
  have hW : val (table n cs) j i (σ j) = wall n cs.length := by
    rcases rr_block hl hi hj h1 with ⟨e, -⟩ | ⟨-, e, -⟩
    · omega
    · exact e
  have hw11 := wall_eq n cs.length
  by_contra hl0
  obtain ⟨hR, -, -, hlj, hcnt⟩ := shape h2
  have hY := hcnt i (ne_of_val (by omega))
  have hL := hcnt l hlj
  rw [if_neg (lt_irrefl _)] at hL
  rcases Nat.lt_or_ge l.val 2 with hl2 | hl2
  · obtain ⟨-, hrp⟩ := rp_block hl hj (by omega) h2
    rcases hrp with ⟨q, hq, s, hs, v, hv, -, e⟩ | ⟨-, -, e⟩
    · have := row_lt_wall (n := n) hq hs hv
      split at hY <;> omega
    · split at hY <;> omega
  · rcases rr_block hl hj hl2 h2 with ⟨e1, -⟩ | ⟨-, -, e3⟩
    · have : l = i := Fin.ext (by omega)
      subst this
      exact two hl h1 h2
    · split at hY <;> omega

/-- In a legal dead end some thread is held by C. -/
theorem held_by_c (hl : Legal n cs σ) (hd : DeadEnd (table n cs) σ) :
    ∃ i c : Fin (k + 3), c.val = 0 ∧ Blocked (table n cs) σ i c := by
  by_contra hno
  have hno' : ∀ i c : Fin (k + 3), c.val = 0 → ¬Blocked (table n cs) σ i c :=
    fun i c hc hb => hno ⟨i, c, hc, hb⟩
  refine not_deadEnd_of_rank
    (fun i : Fin (k + 3) => if i.val = 0 then k + 4 else if i.val = 1 then k + 3 else k + 4 - i.val)
    ?_ hd
  intro i j hb
  have hj0 : j.val ≠ 0 := fun h => hno' i j h hb
  obtain ⟨-, -, -, hji, -⟩ := shape hb
  have hjv : j.val ≠ i.val := fun h => hji (Fin.ext h)
  have hjk := j.isLt
  have hik := i.isLt
  show (if j.val = 0 then k + 4 else if j.val = 1 then k + 3 else k + 4 - j.val) <
    (if i.val = 0 then k + 4 else if i.val = 1 then k + 3 else k + 4 - i.val)
  rcases Nat.lt_or_ge i.val 2 with hi2 | hi2
  · split_ifs <;> omega
  · rcases Nat.lt_or_ge j.val 2 with hj2 | hj2
    · exfalso
      obtain ⟨l, hl'⟩ := blocked_of_deadEnd hd (unfinished_of_blocked hb)
      exact hno' j l (p_of_rp hl hi2 (by omega) hb hl') hl'
    · rcases rr_block hl hi2 hj2 hb with ⟨e, -⟩ | ⟨e, -⟩
      · split_ifs <;> omega
      · exfalso
        obtain ⟨l, hl'⟩ := blocked_of_deadEnd hd (unfinished_of_blocked hb)
        exact hno' j l (c_of_rr_down hl hi2 hj2 e hb hl') hl'

/-- From a counter thread not held by the one below it, the holds climb by walls until a counter
thread is held by C or P. -/
theorem up_chain (hl : Legal n cs σ) (hd : DeadEnd (table n cs) σ) :
    ∀ d : ℕ, ∀ i : Fin (k + 3), i.val + d = k + 2 → 2 ≤ i.val →
      σ i < ((table n cs).steps i).length →
      (∀ j : Fin (k + 3), 2 ≤ j.val → j.val + 1 = i.val → ¬Blocked (table n cs) σ i j) →
      ∃ b : Fin (k + 3), i.val ≤ b.val ∧
        (∃ c : Fin (k + 3), c.val ≤ 1 ∧ Blocked (table n cs) σ b c) ∧
        ∀ c c' : Fin (k + 3), i.val ≤ c.val → c.val < b.val → c'.val = c.val + 1 →
          Blocked (table n cs) σ c c' := by
  intro d
  induction d with
  | zero =>
    intro i hi h2 hu hdown
    obtain ⟨j, hj⟩ := blocked_of_deadEnd hd hu
    rcases Nat.lt_or_ge j.val 2 with hj1 | hj1
    · exact ⟨i, le_rfl, ⟨j, by omega, hj⟩, fun c c' h1 h2 _ => absurd h2 (by omega)⟩
    · exfalso
      have := j.isLt
      rcases rr_block hl h2 hj1 hj with ⟨e, -⟩ | ⟨e, -⟩
      · omega
      · exact hdown j hj1 e.symm hj
  | succ d ih =>
    intro i hi h2 hu hdown
    obtain ⟨j, hj⟩ := blocked_of_deadEnd hd hu
    rcases Nat.lt_or_ge j.val 2 with hj1 | hj1
    · exact ⟨i, le_rfl, ⟨j, by omega, hj⟩, fun c c' h1 h2 _ => absurd h2 (by omega)⟩
    · rcases rr_block hl h2 hj1 hj with ⟨e, -⟩ | ⟨e, -⟩
      · have hdown' : ∀ j' : Fin (k + 3), 2 ≤ j'.val → j'.val + 1 = j.val →
            ¬Blocked (table n cs) σ j j' := by
          intro j' _ hj' hb'
          have : j' = i := Fin.ext (by omega)
          subst this
          exact two hl hj hb'
        obtain ⟨b, hb1, hb2, hb3⟩ := ih j (by omega) (by omega) (unfinished_of_blocked hj) hdown'
        refine ⟨b, by omega, hb2, fun c c' hc1 hc2 hc3 => ?_⟩
        by_cases hci : c.val = i.val
        · have e1 : c = i := Fin.ext hci
          have e2 : c' = j := Fin.ext (by omega)
          rw [e1, e2]
          exact hj
        · exact hb3 c c' (by omega) hc2 hc3
      · exact absurd hj (hdown j hj1 e.symm)

end Minerva.Process.Deadlock.Token.Liveness

/-- info: 'Minerva.Process.Deadlock.Token.Liveness.ne_of_val' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Liveness.ne_of_val

/-- info: 'Minerva.Process.Deadlock.Token.Liveness.p_of_rp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Liveness.p_of_rp

/-- info: 'Minerva.Process.Deadlock.Token.Liveness.c_of_pr_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Liveness.c_of_pr_box

/-- info: 'Minerva.Process.Deadlock.Token.Liveness.held_by_c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Liveness.held_by_c

/-- info: 'Minerva.Process.Deadlock.Token.Liveness.up_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Liveness.up_chain
