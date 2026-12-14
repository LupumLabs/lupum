import Minerva.Process.Deadlock.Token.LiveArith

/-!
# A clock, a token and one thread per counter: hold families of the planes

## The question

In one plane, from a legal current cell and an excluded next cell, where do the two counters
stand? This is the blocking list of the note, read off the cells.

## What the module owns

* `BCP`, `BCR`, `BPR`, `BRR`: excluded cells of the planes (C, P), (C, counter thread),
  (P, counter thread), (counter thread, counter thread), counters strictly inside.
* `cp_c`, `cp_p`, `cp_two`: plane (C, P). C held by P is at 0 or in `HoldCP`, P held by C is in
  `HeldPC`, and the two never hold each other.
* `cr_c`, `cr_r`, `cr_two`: plane (C, counter thread), families `HoldCR`, `HeldRC`.
* `idx_lt`, `box_unpack`, `box_guard`, `badP_col`, `pr_r`, `pr_two`: plane (P, counter thread). A
  box is at a column of a rule, a column has one guard, a counter thread held by P stands just
  under a box or at 0 under the wall, and the two never hold each other.

## Non-claims

No thread, word or position appears; `LiveShape` reads counters off positions.
-/

namespace Minerva.Process.Deadlock.Token.Liveness

open Minerva.Process.Deadlock.Token
open Minerva.Process.Deadlock.Clock (Check)

variable {k n r : ℕ}

/-- An excluded cell of plane (C, P). -/
def BCP (n r x y : ℕ) : Prop :=
  0 < x ∧ x < meet n r + 2 ∧ 0 < y ∧ y < wallP n r + 2 ∧ ¬LegalP n r x y

/-- An excluded cell of plane (C, counter thread `a`). -/
def BCR (n r k a x y : ℕ) : Prop :=
  0 < x ∧ x < meet n r + 2 ∧ 0 < y ∧ y < wall n r + 2 ∧ ¬LegalR n r k a x y

/-- An excluded cell of plane (P, counter thread `a`). -/
def BPR (n : ℕ) (cs : List (Check (k + 1))) (a x y : ℕ) : Prop :=
  0 < x ∧ x < wallP n cs.length + 2 ∧ 0 < y ∧ y < wall n cs.length + 2 ∧ BadP n cs a x y

/-- An excluded cell of plane (counter thread `a`, counter thread `b`), `a < b`. -/
def BRR (n r a b x y : ℕ) : Prop :=
  0 < x ∧ x < wall n r + 2 ∧ 0 < y ∧ y < wall n r + 2 ∧ BadR n r a b x y

/-! ## Plane (C, P) -/

/-- C held by P. -/
theorem cp_c {x y : ℕ} (h0 : ¬BCP n r x y) (h1 : BCP n r (x + 1) y) : x = 0 ∨ HoldCP n r x y := by
  rcases Nat.eq_zero_or_pos x with hx | hx
  · exact Or.inl hx
  right
  obtain ⟨-, hx1, hy0, hy1, hnl⟩ := h1
  have hl : LegalP n r x y := by
    by_contra hc
    exact h0 ⟨hx, by omega, hy0, hy1, hc⟩
  rcases hl with ⟨j, hj, hy | hy, hjl⟩ | ⟨q, hq, s, hs, hxq, hlo, hhi⟩
  · exact Or.inl ⟨j, hj, hy, hjl⟩
  · exact absurd (Or.inl ⟨j, hj, Or.inl (by omega), hjl.imp_right fun h => by omega⟩) hnl
  · rw [Nat.succ_mul] at hhi
    have tp := time_pred_le (n := n) q s
    have tz := time_zero_le (n := n) q s
    by_cases e1 : y = x + q * stride n + 1
    · exact absurd (Or.inl ⟨q, hq.le, Or.inl (by omega), Or.inr (by omega)⟩) hnl
    by_cases e2 : y = x + q * stride n + 2
    · exact absurd (Or.inl ⟨q, hq.le, Or.inr (by omega), Or.inr (by omega)⟩) hnl
    by_cases e3 : y = x + q * stride n + stride n + 1
    · refine absurd (Or.inl ⟨q + 1, hq, Or.inl (by rw [Nat.succ_mul]; omega), Or.inr ?_⟩) hnl
      rw [Nat.add_sub_cancel]
      omega
    exact Or.inr ⟨q, hq, s, hs, hxq, hlo, by omega, e2⟩

/-- P held by C. -/
theorem cp_p {c y : ℕ} (h0 : ¬BCP n r c y) (h1 : BCP n r c (y + 1)) : HeldPC n r c y := by
  rcases Nat.eq_zero_or_pos y with hy | hy
  · exact Or.inl hy
  right
  obtain ⟨hc0, hc1, -, hy1, hnl⟩ := h1
  have hl : LegalP n r c y := by
    by_contra hcon
    exact h0 ⟨hc0, hc1, hy, by omega, hcon⟩
  rcases hl with ⟨j, hj, hyj | hyj, hjl⟩ | ⟨q, hq, s, hs, hxq, hlo, hhi⟩
  · exact absurd (Or.inl ⟨j, hj, Or.inr (by omega), hjl⟩) hnl
  · exact ⟨j, hj, hyj, hjl⟩
  · rw [Nat.succ_mul] at hhi
    by_cases e : y = c + q * stride n + stride n + 1
    · refine ⟨q + 1, hq, by rw [Nat.succ_mul]; omega, Or.inr ?_⟩
      rw [Nat.add_sub_cancel]
      have := time_zero_le (n := n) q s
      omega
    · exact absurd (Or.inr ⟨q, hq, s, hs, hxq, by omega, by rw [Nat.succ_mul]; omega⟩) hnl

/-- C and P never hold each other. -/
theorem cp_two {x y : ℕ} (h0 : ¬BCP n r x y) (h1 : BCP n r (x + 1) y) (h2 : BCP n r x (y + 1)) :
    False := by
  rcases cp_c h0 h1 with hx | hc
  · exact absurd h2.1 (by omega)
  obtain ⟨-, -, -, -, hnl⟩ := h2
  rcases hc with ⟨j, hj, hyj, hjl⟩ | ⟨q, hq, s, hs, hxq, hlo, hhi, -⟩
  · exact hnl (Or.inl ⟨j, hj, Or.inr (by omega), hjl⟩)
  · exact hnl (Or.inr ⟨q, hq, s, hs, hxq, by omega, by rw [Nat.succ_mul]; omega⟩)

/-! ## Plane (C, counter thread) -/

/-- C held by a counter thread. -/
theorem cr_c {a x y : ℕ} (h0 : ¬BCR n r k a x y) (h1 : BCR n r k a (x + 1) y) : HoldCR n r x y := by
  obtain ⟨-, hx1, hy0, hy1, hnl⟩ := h1
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · refine Or.inl ⟨rfl, fun e => hnl ?_⟩
    subst e
    unfold LegalR
    rw [if_pos (by rw [tail_eq]; omega)]
    exact Or.inl ⟨0, Nat.zero_le _, Or.inl (by rw [g_mul])⟩
  have hl : LegalR n r k a x y := by
    by_contra hc
    exact h0 ⟨hx, by omega, hy0, hy1, hc⟩
  unfold LegalR at hl hnl
  rw [top_eq] at hl hnl
  have ht := top_eq n
  by_cases hT : x < tailStart n r
  · rw [if_pos hT] at hl
    rcases hl with ⟨w, hw, e | e⟩ | ⟨q, hq, hxq, hlo, hhi⟩
    · rw [g_mul] at e
      by_cases hT1 : x + 1 < tailStart n r
      · exact Or.inr (Or.inl ⟨hx, hT1, w, hw, e⟩)
      · rw [if_neg hT1] at hnl
        exact absurd ⟨by omega, fun _ => by omega⟩ hnl
    · rw [g_mul] at e
      by_cases hT1 : x + 1 < tailStart n r
      · rw [if_pos hT1] at hnl
        exact absurd (Or.inl ⟨w, hw, Or.inl (by rw [g_mul]; omega)⟩) hnl
      · rw [if_neg hT1] at hnl
        exact absurd ⟨by omega, fun _ => by omega⟩ hnl
    · exact Or.inr (Or.inr (Or.inl ⟨hx, q, hq, hxq, hlo, hhi⟩))
  · rw [if_neg hT] at hl
    rw [if_neg (by omega)] at hnl
    refine Or.inr (Or.inr (Or.inr ⟨by omega, ?_⟩))
    by_contra hne
    exact hnl ⟨by omega, fun hak => by have := hl.2 hak; omega⟩

/-- A counter thread held by C. -/
theorem cr_r {a c y : ℕ} (h0 : ¬BCR n r k a c y) (h1 : BCR n r k a c (y + 1)) :
    HeldRC n r k a c y := by
  rcases Nat.eq_zero_or_pos y with hy | hy
  · exact Or.inl hy
  obtain ⟨hc0, hc1, -, hy1, hnl⟩ := h1
  have hl : LegalR n r k a c y := by
    by_contra hcon
    exact h0 ⟨hc0, hc1, hy, by omega, hcon⟩
  unfold LegalR at hl hnl
  rw [top_eq] at hl hnl
  have ht := top_eq n
  by_cases hT : c < tailStart n r
  · rw [if_pos hT] at hl hnl
    rcases hl with ⟨w, hw, e | e⟩ | ⟨q, hq, hxq, hlo, hhi⟩
    · exact absurd (Or.inl ⟨w, hw, Or.inr (by omega)⟩) hnl
    · rw [g_mul] at e
      exact Or.inr (Or.inl ⟨hT, w, hw, e⟩)
    · by_cases e : y = c + 10 * n + 1
      · exact Or.inr (Or.inl ⟨hT, n, le_rfl, e⟩)
      · exact absurd (Or.inr ⟨q, hq, hxq, by omega, by omega⟩) hnl
  · rw [if_neg hT] at hl hnl
    by_cases hak : a = k
    · refine Or.inr (Or.inr ⟨by omega, hak, ?_⟩)
      have := hl.2 hak
      by_contra hne
      exact hnl ⟨by omega, fun _ => by omega⟩
    · exact absurd ⟨by omega, fun h => absurd h hak⟩ hnl

/-- C and a counter thread never hold each other. -/
theorem cr_two {a x y : ℕ} (h0 : ¬BCR n r k a x y) (h1 : BCR n r k a (x + 1) y)
    (h2 : BCR n r k a x (y + 1)) : False := by
  have hc := cr_c h0 h1
  obtain ⟨hx0, -, -, -, hnl⟩ := h2
  obtain ⟨-, -, -, -, hnl1⟩ := h1
  unfold LegalR at hnl hnl1
  rw [top_eq] at hnl hnl1
  have ht := top_eq n
  rcases hc with ⟨hx, -⟩ | ⟨-, hT1, w, hw, e⟩ | ⟨-, q, hq, hxq, hlo, hhi⟩ | ⟨hT, e⟩
  · omega
  · rw [if_pos (by omega)] at hnl
    exact hnl (Or.inl ⟨w, hw, Or.inr (by rw [g_mul]; omega)⟩)
  · have hT : x + 1 < tailStart n r := by
      have := mul_sep (period n) hq
      rw [free_eq] at hxq
      rw [tail_eq]
      omega
    rw [if_pos (by omega)] at hnl
    rw [if_pos hT] at hnl1
    by_cases e : y = x + 10 * n + 1
    · exact hnl1 (Or.inl ⟨n, le_rfl, Or.inl (by rw [g_mul]; omega)⟩)
    · exact hnl (Or.inr ⟨q, hq, hxq, by omega, by omega⟩)
  · rw [if_neg (by omega)] at hnl
    exact hnl ⟨by omega, fun _ => by omega⟩

/-! ## Plane (P, counter thread) -/

private theorem idx_lt {cs : List (Check (k + 1))} {ci : Check (k + 1) × ℕ} (h : ci ∈ cs.zipIdx) :
    ci.2 < cs.length :=
  (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp h)).1

/-- A box lies at the column of a rule. -/
theorem box_unpack {cs : List (Check (k + 1))} {a x y : ℕ} (h : Box n cs a x y) :
    ∃ q, q < cs.length ∧ ∃ s, s ≤ 1 ∧ ∃ v, v ≤ n ∧ x = col n q s ∧
      time n q s + 10 * v ≤ y + 2 ∧ y ≤ time n q s + 10 * v + 2 := by
  obtain ⟨ci, hci, ⟨-, hv, hx, hlo, hhi⟩ | ⟨-, hv, hx, hlo, hhi⟩⟩ := h
  · exact ⟨ci.2, idx_lt hci, 0, by omega, _, hv, hx, hlo, hhi⟩
  · exact ⟨ci.2, idx_lt hci, 1, le_rfl, _, hv, hx, hlo, hhi⟩

/-- A column has one guard. -/
theorem box_guard {cs : List (Check (k + 1))} {a b x y y' : ℕ} (ha : Box n cs a x y)
    (hb : Box n cs b x y') : a = b := by
  have key : ∀ {ci cj : Check (k + 1) × ℕ}, ci ∈ cs.zipIdx → cj ∈ cs.zipIdx → ci.2 = cj.2 →
      ci.1 = cj.1 := by
    intro ci cj hci hcj e
    have h1 := List.mem_zipIdx_iff_getElem?.mp hci
    have h2 := List.mem_zipIdx_iff_getElem?.mp hcj
    rw [e, h2] at h1
    exact (Option.some_inj.mp h1).symm
  obtain ⟨ci, hci, ⟨ga, -, hx, -⟩ | ⟨ga, -, hx, -⟩⟩ := ha <;>
    obtain ⟨cj, hcj, ⟨gb, -, hx', -⟩ | ⟨gb, -, hx', -⟩⟩ := hb
  · have e := col_inj (n := n) (Nat.zero_le 1) (Nat.zero_le 1) (hx.symm.trans hx')
    rw [← ga, ← gb, key hci hcj e.1]
  · exact absurd (col_inj (n := n) (Nat.zero_le 1) le_rfl (hx.symm.trans hx')).2 (by omega)
  · exact absurd (col_inj (n := n) le_rfl (Nat.zero_le 1) (hx.symm.trans hx')).2 (by omega)
  · have e := col_inj (n := n) le_rfl le_rfl (hx.symm.trans hx')
    rw [← ga, ← gb, key hci hcj e.1]

/-- An excluded cell of plane (P, counter thread) is at a box column or at the wall. -/
private theorem badP_col {cs : List (Check (k + 1))} {a x y : ℕ} (h : BadP n cs a x y) :
    (∃ q, q < cs.length ∧ ∃ s, s ≤ 1 ∧ x = col n q s) ∨ (a = 0 ∧ x = wallP n cs.length) := by
  rcases h with hb | ⟨ha, hx, -⟩
  · obtain ⟨q, hq, s, hs, -, -, hx, -⟩ := box_unpack hb
    exact Or.inl ⟨q, hq, s, hs, hx⟩
  · exact Or.inr ⟨ha, hx⟩

/-- A counter thread held by P. -/
theorem pr_r {cs : List (Check (k + 1))} {a x y : ℕ} (h0 : ¬BPR n cs a x y)
    (h1 : BPR n cs a x (y + 1)) : HeldRP n cs.length a x y := by
  obtain ⟨hx0, hx1, -, hy1, hb⟩ := h1
  rcases hb with ⟨ci, hci, hb⟩ | ⟨ha, hxw, -, hyw⟩
  · left
    rcases hb with ⟨hg, hv, hxc, hlo, hhi⟩ | ⟨hg, hv, hxc, hlo, hhi⟩
    · refine ⟨ci.2, idx_lt hci, 0, Nat.zero_le 1, _, hv, hxc, ?_⟩
      have h6 := six_le_time (n := n) ci.2 0
      rw [g_mul] at hlo hhi
      by_contra hne
      refine h0 ⟨hx0, hx1, by omega, by omega, Or.inl ⟨ci, hci, Or.inl ⟨hg, hv, hxc, ?_, ?_⟩⟩⟩ <;>
        rw [g_mul] <;> omega
    · refine ⟨ci.2, idx_lt hci, 1, le_rfl, _, hv, hxc, ?_⟩
      have h6 := six_le_time (n := n) ci.2 1
      rw [g_mul] at hlo hhi
      by_contra hne
      refine h0 ⟨hx0, hx1, by omega, by omega, Or.inl ⟨ci, hci, Or.inr ⟨hg, hv, hxc, ?_, ?_⟩⟩⟩ <;>
        rw [g_mul] <;> omega
  · right
    refine ⟨ha, hxw, ?_⟩
    by_contra hne
    exact h0 ⟨hx0, hx1, by omega, by omega, Or.inr ⟨ha, hxw, by omega, by omega⟩⟩

/-- P and a counter thread never hold each other. -/
theorem pr_two {cs : List (Check (k + 1))} {a x y : ℕ} (h1 : BPR n cs a (x + 1) y)
    (h2 : BPR n cs a x (y + 1)) : False := by
  rcases badP_col h1.2.2.2.2 with ⟨q, hq, s, hs, e⟩ | ⟨-, e⟩ <;>
    rcases badP_col h2.2.2.2.2 with ⟨q', hq', s', hs', e'⟩ | ⟨-, e'⟩
  · exact col_succ_ne (n := n) (q := q') (q' := q) hs' hs (by omega)
  · have := col_lt_wallP (n := n) hq hs; omega
  · have := col_lt_wallP (n := n) hq' hs'; omega
  · omega

end Minerva.Process.Deadlock.Token.Liveness

/-- info: 'Minerva.Process.Deadlock.Token.Liveness.cp_c' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Liveness.cp_c

/-- info: 'Minerva.Process.Deadlock.Token.Liveness.cp_p' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Liveness.cp_p

/-- info: 'Minerva.Process.Deadlock.Token.Liveness.cp_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Liveness.cp_two

/-- info: 'Minerva.Process.Deadlock.Token.Liveness.cr_c' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Liveness.cr_c

/-- info: 'Minerva.Process.Deadlock.Token.Liveness.cr_r' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Liveness.cr_r

/-- info: 'Minerva.Process.Deadlock.Token.Liveness.cr_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Liveness.cr_two

/-- info: 'Minerva.Process.Deadlock.Token.Liveness.box_unpack' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Liveness.box_unpack

/-- info: 'Minerva.Process.Deadlock.Token.Liveness.box_guard' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Liveness.box_guard

/-- info: 'Minerva.Process.Deadlock.Token.Liveness.pr_r' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Liveness.pr_r

/-- info: 'Minerva.Process.Deadlock.Token.Liveness.pr_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Liveness.pr_two
