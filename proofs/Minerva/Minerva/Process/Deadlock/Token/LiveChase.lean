import Minerva.Process.Deadlock.Token.LiveHold

/-!
# A clock, a token and one thread per counter: the chase from the clock

## The question

In a legal dead end C is held by P or by a counter thread. Which of the two, and where does
everything stand then?

## What the module owns

* `chase_r`: C is not held by a counter thread. By the thread `a` that holds C: `a` held by C
  is a two-cycle; held by P, then P is held by C (`p_of_rp`) and the three cells contradict
  (`hold_cr_p`); held by the one above it at the wall, then C is at 0 (`hold_cr_wall`), the
  climb `up_chain` ends at a thread held by C (C's counter 0) or by P (P at 2 or below, not a
  box column or the wall); held by the one below it, then C is at 1 and the lower thread, near
  the wall, has an illegal cell with C at 2.
* `chase_p`: C held by P is the target. P is held by a counter thread: at a box it holds the
  guard, the guard is held by C (`c_of_pr_box`) and the cells contradict (`hold_cp_box`); at the
  wall C stands at `meet` (`hold_cp_wall`) and `up_chain` from R_0 reaches the last counter
  thread, held by C at the tail's upper edge.
* `rank_val`: the place of a partner, unfolded.

## Non-claims

Nothing about reachability.
-/

namespace Minerva.Process.Deadlock.Token.Liveness

open Minerva.Process.Deadlock.Exclusion
open Minerva.Process.Deadlock.Token
open Minerva.Process.Deadlock.Clock (Check Blocked blocked_of_deadEnd unfinished_of_blocked)

variable {k n : ℕ} {cs : List (Check (k + 1))} {σ : Fin (k + 3) → ℕ}

private theorem rank_val {m : ℕ} (i j : Fin (m + 1)) :
    RoundRobin.rank i j = if j.val < i.val then j.val else j.val - 1 := rfl

/-- C is not held by a counter thread. -/
theorem chase_r (hl : Legal n cs σ) (hd : DeadEnd (table n cs) σ) {c a : Fin (k + 3)}
    (hc : c.val = 0) (ha : 2 ≤ a.val) (hca : Blocked (table n cs) σ c a) : False := by
  obtain ⟨hC, -, -, hac, hcC⟩ := shape hca
  have hx : val (table n cs) c a (σ c) = hC := by rw [hcC a hac, if_neg (lt_irrefl _)]; rfl
  obtain ⟨hhold, hxm⟩ := cr_block hl hc ha hca
  rw [hx] at hhold hxm
  obtain ⟨j, haj⟩ := blocked_of_deadEnd hd (unfinished_of_blocked hca)
  obtain ⟨hA, -, -, hja, hcA⟩ := shape haj
  have hy := hcA c (ne_of_val (by omega))
  rw [hy] at hhold
  have hAj : val (table n cs) a j (σ a) = hA := by
    have := hcA j hja
    rw [if_neg (lt_irrefl _)] at this
    omega
  rcases Nat.lt_or_ge j.val 2 with hj2 | hj2
  · rcases Nat.lt_or_ge j.val 1 with hj1 | hj1
    · have : j = c := Fin.ext (by omega)
      rw [this] at haj
      exact two hl hca haj
    · -- held by P
      have hj1 : j.val = 1 := by omega
      rw [if_pos (by omega)] at hhold
      obtain ⟨-, hrp⟩ := rp_block hl ha hj1 haj
      rw [hAj] at hrp
      obtain ⟨l, hjl⟩ := blocked_of_deadEnd hd (unfinished_of_blocked haj)
      have hl0 := p_of_rp hl ha hj1 haj hjl
      have hlc : l = c := Fin.ext (by omega)
      rw [hlc] at hjl
      have hpc := pc_block hl hj1 hc hjl
      obtain ⟨hP, -, -, hcj, hcP⟩ := shape hjl
      have hPc := hcP c hcj
      have hPa := hcP a (ne_of_val (by omega))
      rw [if_neg (lt_irrefl _)] at hPc
      rw [if_neg (by omega)] at hPa
      have hCj := hcC j (ne_of_val (by omega))
      rw [if_pos (by omega)] at hCj
      rw [hCj, hPc] at hpc
      rw [hPa] at hrp
      refine hold_cr_p hhold hxm hpc ?_
      rcases hrp with ⟨q, hq, s, hs, v, hv, e1, e2⟩ | ⟨-, e1, e2⟩
      · exact Or.inl ⟨q, hq, s, hs, v, hv, by omega, by omega⟩
      · exact Or.inr ⟨by omega, by omega⟩
  · rw [if_pos (by omega)] at hhold
    rcases rr_block hl ha hj2 haj with ⟨e, e1, -⟩ | ⟨e, e1, e2⟩
    · -- held by the thread above at the wall: C at 0
      have hw : hA + 1 = wall n cs.length := by omega
      rw [hw] at hhold
      have hx0 : hC = 0 := hold_cr_wall hhold hxm
      have hdown : ∀ j' : Fin (k + 3), 2 ≤ j'.val → j'.val + 1 = j.val →
          ¬Blocked (table n cs) σ j j' := by
        intro j' _ hj' hb'
        have : j' = a := Fin.ext (by omega)
        rw [this] at hb'
        exact two hl haj hb'
      have hjk := j.isLt
      obtain ⟨b, hb1, ⟨c', hc', hbc⟩, -⟩ :=
        up_chain hl hd (k + 2 - j.val) j (by omega) hj2 (unfinished_of_blocked haj) hdown
      rcases Nat.lt_or_ge c'.val 1 with h0 | h1
      · have : c' = c := Fin.ext (by omega)
        rw [this] at hbc
        have := (blocker_pos hbc).1
        rw [hcC b (ne_of_val (by omega)), if_neg (by omega), hx0] at this
        omega
      · have hc1 : c'.val = 1 := by omega
        obtain ⟨-, hrp⟩ := rp_block hl (by omega) hc1 hbc
        obtain ⟨l, hcl⟩ := blocked_of_deadEnd hd (unfinished_of_blocked hbc)
        have := p_of_rp hl (by omega) hc1 hbc hcl
        have hlc : l = c := Fin.ext (by omega)
        rw [hlc] at hcl
        have hpc := pc_block hl hc1 hc hcl
        obtain ⟨hP, -, -, hcp', hcP⟩ := shape hcl
        have hCp := hcC c' (ne_of_val (by omega))
        rw [if_pos (by omega), hx0] at hCp
        rw [hCp] at hpc
        have h2 := held_pc_one hpc
        have hPc := hcP c hcp'
        rw [if_neg (lt_irrefl _)] at hPc
        have hPb := hcP b (ne_of_val (by omega))
        rw [if_neg (by omega)] at hPb
        rcases hrp with ⟨q, -, s, -, v, -, e1, -⟩ | ⟨-, e1, -⟩
        · have := eight_le_col (n := n) q s
          omega
        · have := eight_le_wallP n cs.length
          omega
    · -- held by the thread below: C at 1, the lower thread near the wall
      have hA0 : hA = 0 := by omega
      rw [hA0] at hhold
      have hx1 : hC = 1 := hold_cr_one hhold
      have hCj := hcC j (ne_of_val (by omega))
      rw [if_pos (by omega), hx1] at hCj
      obtain ⟨l, hjl⟩ := blocked_of_deadEnd hd (unfinished_of_blocked haj)
      obtain ⟨hJ, -, hJr, hlj, hcJ⟩ := shape hjl
      have hJa := hcJ a (ne_of_val (by omega))
      have hJc := hcJ c (ne_of_val (by omega))
      rw [rounds_R _ hj2] at hJr
      have hleg := hl c j
      rw [bad_CR hc hj2, hCj] at hleg
      have hW := wall_eq n cs.length
      have hM := meet_eq n cs.length
      apply hleg
      refine ⟨by omega, by omega, ?_, ?_, fun h => ?_⟩
      · split at hJc <;> split at hJa <;> omega
      · split at hJc <;> omega
      · have := legalR_two h
        split at hJc <;> split at hJa <;> omega

/-- C held by P: the target. -/
theorem chase_p (hl : Legal n cs σ) (hd : DeadEnd (table n cs) σ)
    (hC0 : ∃ i c : Fin (k + 3), c.val = 0 ∧ Blocked (table n cs) σ i c) {c p : Fin (k + 3)}
    (hc : c.val = 0) (hp : p.val = 1) (hcp : Blocked (table n cs) σ c p) : σ = target n cs := by
  obtain ⟨hC, hposC, -, hpc, hcC⟩ := shape hcp
  have hCall : ∀ l, l ≠ c → val (table n cs) c l (σ c) = hC := by
    intro l hl'
    have : l.val ≠ 0 := fun h => hl' (Fin.ext (h.trans hc.symm))
    rw [hcC l hl', if_neg (by omega)]
    rfl
  obtain ⟨hhold, hxm⟩ := cp_block hl hc hp hcp
  rw [hCall p hpc] at hhold hxm
  have hC1 : hC ≠ 0 := by
    obtain ⟨i, c', hc', hb⟩ := hC0
    have : c' = c := Fin.ext (by omega)
    rw [this] at hb
    obtain ⟨-, -, -, hic, -⟩ := shape hb
    have := (blocker_pos hb).1
    rw [hCall i (Ne.symm hic)] at this
    omega
  have hhold' := hhold.resolve_left hC1
  obtain ⟨j, hpj⟩ := blocked_of_deadEnd hd (unfinished_of_blocked hcp)
  obtain ⟨hP, hposP, -, hjp, hcP⟩ := shape hpj
  rcases Nat.lt_or_ge j.val 2 with hj2 | hj2
  · exfalso
    have : j.val ≠ 1 := fun h => hjp (Fin.ext (h.trans hp.symm))
    have : j = c := Fin.ext (by omega)
    rw [this] at hpj
    exact two hl hcp hpj
  have hPc := hcP c (ne_of_val (by omega))
  rw [if_pos (by omega)] at hPc
  have hPj : val (table n cs) p j (σ p) = hP := by
    have := hcP j hjp
    rw [if_neg (lt_irrefl _)] at this
    omega
  have hbad := pr_block hp hj2 hpj
  rw [hPj] at hbad
  rw [hPc] at hhold'
  rcases hbad with hbox | ⟨ha0, hw, hw1, hw2⟩
  · -- P at a box: the guard is held by C
    exfalso
    obtain ⟨l, hjl⟩ := blocked_of_deadEnd hd (unfinished_of_blocked hpj)
    have hl0 := c_of_pr_box hl hp hj2 hpj (by rw [hPj]; exact hbox) hjl
    have hlc : l = c := Fin.ext (by omega)
    rw [hlc] at hjl
    have hrc := rc_block hl hj2 hc hjl
    obtain ⟨hR, -, -, hcj, hcR⟩ := shape hjl
    have hRc := hcR c hcj
    rw [if_neg (lt_irrefl _)] at hRc
    have hRp := hcR p (ne_of_val (by omega))
    rw [if_neg (by omega)] at hRp
    rw [hCall j (ne_of_val (by omega)), hRc] at hrc
    obtain ⟨q, hq, s, hs, v, hv, hxc, hlo, hhi⟩ := box_unpack hbox
    rw [hRp] at hlo hhi
    exact hold_cp_box hhold' hq hs hxc hv (by omega) (by omega) hrc
  · -- P at its wall: C at meet, the counter threads climb to the last one
    have hxm' : hC = meet n cs.length := hold_cp_wall hhold' hw hxm
    have hjk := j.isLt
    obtain ⟨b, hb1, ⟨c', hc', hbc⟩, hchain⟩ :=
      up_chain hl hd (k + 2 - j.val) j (by omega) hj2 (unfinished_of_blocked hpj)
        (fun j' h1 h2 _ => by omega)
    obtain ⟨hB, hposB, -, hcb, hcB⟩ := shape hbc
    rcases Nat.lt_or_ge c'.val 1 with h0 | h1
    swap
    · exfalso
      have hc1 : c'.val = 1 := by omega
      have : c' = p := Fin.ext (by omega)
      rw [this] at hbc
      obtain ⟨-, hrp⟩ := rp_block hl (by omega) hp hbc
      have hPb := hcP b (ne_of_val (by omega))
      rw [if_neg (by omega)] at hPb
      rw [hPb] at hrp
      rcases hrp with ⟨q, hq, s, hs, -, -, e, -⟩ | ⟨-, e, -⟩
      · have := col_lt_wallP (n := n) hq hs
        omega
      · omega
    have hcc : c' = c := Fin.ext (by omega)
    rw [hcc] at hbc hposB hcb
    have hrc := rc_block hl (by omega) hc hbc
    have hBc := hcB c hcb
    rw [hcc, if_neg (lt_irrefl _)] at hBc
    rw [hCall b (ne_of_val (by omega)), hBc, hxm'] at hrc
    have hBpos : 0 < hB := by
      by_cases hbj : b.val = j.val
      · have hbj' : b = j := Fin.ext hbj
        have := (blocker_pos hpj).1
        rw [← hbj', hcB p (ne_of_val (by omega)), hcc, if_neg (by omega)] at this
        exact this
      · have ht := hchain ⟨b.val - 1, by omega⟩ b (by show j.val ≤ b.val - 1; omega)
          (by show b.val - 1 < b.val; omega) (by show b.val = b.val - 1 + 1; omega)
        have := (blocker_pos ht).1
        rw [hcB _ (ne_of_val (by show b.val - 1 ≠ b.val; omega)), hcc,
          if_neg (by rw [hc]; omega)] at this
        exact this
    have hM := meet_eq n cs.length
    have hT := tail_eq n cs.length
    rcases hrc with h0 | ⟨hT', -⟩ | ⟨-, hbk, hBv⟩
    · omega
    · omega
    have hbv : b.val = k + 2 := by omega
    funext t
    simp only [target]
    have htk := t.isLt
    by_cases ht0 : t.val = 0
    · rw [if_pos ht0, show t = c from Fin.ext (by omega), hposC, rank_val, if_neg (by omega), hp,
        hxm']
      omega
    rw [if_neg ht0]
    by_cases ht1 : t.val = 1
    · rw [if_pos ht1, show t = p from Fin.ext (by omega), hposP, rank_val, if_neg (by omega),
        show hP = wallP n cs.length - 1 by omega]
      omega
    rw [if_neg ht1]
    by_cases htk2 : t.val = k + 2
    · rw [if_pos htk2, show t = b from Fin.ext (by omega), hposB, rank_val, if_pos (by omega), hc,
        show hB = meet n cs.length + top n + 1 by rw [top_eq]; omega]
      omega
    rw [if_neg htk2]
    have hchain_t := hchain t ⟨t.val + 1, by omega⟩ (by omega) (by omega) rfl
    obtain ⟨hT1, hposT, -, hnt, hcT⟩ := shape hchain_t
    have hTt := hcT ⟨t.val + 1, by omega⟩ hnt
    rw [if_neg (lt_irrefl _)] at hTt
    rcases rr_block hl (by omega) (by show 2 ≤ t.val + 1; omega) hchain_t with
      ⟨-, e, -⟩ | ⟨e, -⟩
    · rw [hposT, rank_val, if_neg (by show ¬(t.val + 1 < t.val); omega),
        show hT1 = wall n cs.length - 1 by omega]
      show (wall n cs.length - 1) * (k + 2) + (t.val + 1 - 1) = _
      omega
    · exact absurd e (by show ¬(t.val = t.val + 1 + 1); omega)

end Minerva.Process.Deadlock.Token.Liveness

/-- info: 'Minerva.Process.Deadlock.Token.Liveness.chase_r' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Liveness.chase_r

/-- info: 'Minerva.Process.Deadlock.Token.Liveness.chase_p' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Liveness.chase_p
