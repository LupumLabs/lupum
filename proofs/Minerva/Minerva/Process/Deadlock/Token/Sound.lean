import Minerva.Process.Deadlock.Token.SoundRun

/-!
# A clock, a token and one thread per counter: soundness

## The question

If the table reaches its dead end, does the machine accept?

## What the module owns

* `Sound.tok`, `Sound.lab`: the band of P and the counter values read off a vector.
* `Sound.lab_step`: along a run to the target no value falls.
* `Sound.tok_step`, `Sound.up_passes`, `Sound.passes_of_rule`, `Sound.lab_ne`: the band rises
  by at most one, and only when P leaves the first cell of the row of a rule whose guard does not
  hold the forbidden value; then the check passes the values.
* `Sound.key`: a reached vector that reaches the target accepts the checks from its band on,
  from its values.
* `sound`: a run to `target` gives an accepting computation.

## Proof

Backwards along the run, as `Clock.Sound`. At the origin band and values are 0, at the target
the band is `r`. A step keeps the claim because values only grow (`AcceptsFrom` is antitone in
the start), and the step that raises the band takes the values of the vector before it.

## Non-claims

Nothing about other vectors; `Live` shows that no other dead end exists.
-/

namespace Minerva.Process.Deadlock.Token

open Minerva.Process.Deadlock.Exclusion
open Minerva.Process.Deadlock.Clock (Check AcceptsFrom Accepts val_step_self val_step_ne)

variable {k : ℕ} {n : ℕ} {cs : List (Check (k + 1))}

namespace Sound

/-- The band of P, read off plane (C, P). -/
def tok (n : ℕ) (cs : List (Check (k + 1))) (σ : Fin (k + 3) → ℕ) : ℕ :=
  tokv n (cv n cs σ tC tP) (cv n cs σ tP tC)

/-- The value of counter `a`, read off plane (C, R_a). -/
def lab (n : ℕ) (cs : List (Check (k + 1))) (σ : Fin (k + 3) → ℕ) (a : Fin (k + 1)) : ℕ :=
  labv n cs.length (cv n cs σ tC (tR a)) (cv n cs σ (tR a) tC)

/-- One step changes one counter, by one. -/
private theorem cv_step {σ : Fin (k + 3) → ℕ} {i j : Fin (k + 3)}
    (hj : ((table n cs).steps i)[σ i]? = some j) (u v : Fin (k + 3)) :
    cv n cs (Function.update σ i (σ i + 1)) u v =
      if u = i ∧ v = j then cv n cs σ u v + 1 else cv n cs σ u v := by
  unfold cv
  by_cases hu : u = i
  · subst hu
    rw [Function.update_self]
    by_cases hv : v = j
    · subst hv
      rw [if_pos ⟨rfl, rfl⟩]
      exact val_step_self _ hj
    · rw [if_neg fun h => hv h.2]
      exact val_step_ne _ hj hv
  · rw [if_neg fun h => hu h.1, Function.update_of_ne hu]

/-- Along a run to the target no value falls. -/
theorem lab_step {σ : Fin (k + 3) → ℕ} {i j : Fin (k + 3)} (hr : CReach (table n cs) σ)
    (hg0 : Relation.ReflTransGen (CStep (table n cs)) σ (target n cs))
    (hr' : CReach (table n cs) (Function.update σ i (σ i + 1)))
    (hg : Relation.ReflTransGen (CStep (table n cs)) (Function.update σ i (σ i + 1))
      (target n cs))
    (hj : ((table n cs).steps i)[σ i]? = some j) (a : Fin (k + 1)) :
    lab n cs σ a ≤ lab n cs (Function.update σ i (σ i + 1)) a := by
  have hx := cv_step hj tC (tR a)
  have hy := cv_step hj (tR a) tC
  have l1 := fun h1 h2 => legalR_ok hr' hg a h1 h2
  unfold lab
  by_cases h1 : tC = i ∧ tR a = j
  · have h2 : ¬(tR a = i ∧ tC = j) := fun h => tR_ne_tC a (h.1.trans h1.1.symm)
    rw [if_pos h1] at hx
    rw [if_neg h2] at hy
    rw [hx, hy] at l1 ⊢
    exact labv_x _ (fun h0 h0' => legalR_ok hr hg0 a h0 h0') (fun h0 => l1 (by omega) h0)
  · rw [if_neg h1] at hx
    rw [hx]
    by_cases h2 : tR a = i ∧ tC = j
    · rw [if_pos h2] at hy
      rw [hy]
      exact labv_y _ _ _
    · rw [if_neg h2] at hy
      rw [hy]

/-- At the first cell of the row of rule `(q, s)` the guard does not hold the forbidden value
`v`, as its box would hold P. -/
theorem lab_ne {σ : Fin (k + 3) → ℕ} (hr : CReach (table n cs) σ)
    (hg : Relation.ReflTransGen (CStep (table n cs)) σ (target n cs)) (a : Fin (k + 1))
    {q s v : ℕ} (hq : q < cs.length) (hs : s ≤ 1) (hx : cv n cs σ tC tP = time n q s)
    (hz : cv n cs σ tP (tR a) = col n q s)
    (hbox : ∀ y, time n q s + g * v ≤ y + 2 → y ≤ time n q s + g * v + 2 →
      Box n cs a.val (col n q s) y) :
    lab n cs σ a ≠ v := by
  obtain ⟨sk1, sk2⟩ := val_skew hg (i := tC) (j := tP) (j' := tR a) tP_ne_tC (tR_ne_tC a)
    (by rw [rank_C_P]; exact Nat.zero_le _)
  have h6 := six_le_time n q s
  have hT := time_tail n hq hs
  rcases Nat.eq_zero_or_pos (cv n cs σ (tR a) tC) with hy0 | hy0
  · exfalso
    have hσ : σ (tR a) = 0 := by
      by_contra hne
      have := one_le_val (n := n) (cs := cs) (tR_ne_tC a).symm (rank_R_C a)
        (pos := σ (tR a)) (by omega)
      unfold cv at hy0
      omega
    exact absent_held hg a hσ (by omega)
  · have hl := legalR_ok hr hg a (by omega) hy0
    unfold LegalR at hl
    rw [if_pos (by omega)] at hl
    rcases hl with ⟨w, -, hb⟩ | ⟨q', -, hxq, -, -⟩
    · rw [show lab n cs σ a = w from labv_band cs.length (by omega) hb]
      rintro rfl
      obtain ⟨sk3, sk4⟩ := val_skew hg (i := tR a) (j := tC) (j' := tP) (tR_ne_tC a).symm
        (tR_ne_tP a).symm (by rw [rank_R_C, rank_R_P]; omega)
      have hbx := hbox (cv n cs σ (tR a) tP) (by omega) (by omega)
      have hcol : col n q s = time n q s + q * stride n + 2 := rfl
      have := badP_ok hr hg a (by omega) (by omega)
      rw [hz] at this
      exact this (Or.inl hbx)
    · have := free_ne_time n (q := q) (q' := q') hs
      omega

private theorem lab_le_pos {σ : Fin (k + 3) → ℕ} (hr : CReach (table n cs) σ)
    (hg : Relation.ReflTransGen (CStep (table n cs)) σ (target n cs)) (a : Fin (k + 1))
    (hx : 0 < cv n cs σ tC (tR a)) : lab n cs σ a ≤ n :=
  labv_le cs.length hx fun hy => legalR_ok hr hg a hx hy

/-- With the clock at the time of rule `(q, s)` and P at its column, check `q` passes. -/
theorem passes_of_rule {σ : Fin (k + 3) → ℕ} (hr : CReach (table n cs) σ)
    (hg : Relation.ReflTransGen (CStep (table n cs)) σ (target n cs)) {q s : ℕ}
    (hq : q < cs.length) (hs : s ≤ 1) (hx : cv n cs σ tC tP = time n q s)
    (hz : ∀ a, cv n cs σ tP (tR a) = col n q s) : cs[q].Passes (lab n cs σ) := by
  have hmem : (cs[q], q) ∈ cs.zipIdx :=
    List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hq)
  have hle : ∀ a, lab n cs σ a ≤ n := fun a => by
    obtain ⟨-, sk2⟩ := val_skew hg (i := tC) (j := tP) (j' := tR a) tP_ne_tC (tR_ne_tC a)
      (by rw [rank_C_P]; exact Nat.zero_le _)
    have := six_le_time n q s
    exact lab_le_pos hr hg a (by omega)
  rintro ⟨h1, h2⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs with rfl | rfl
  · refine lab_ne hr hg cs[q].c1 (v := cs[q].r1) hq hs hx (hz _) (fun y hlo hhi => ?_) h1
    refine ⟨(cs[q], q), hmem, Or.inl ⟨rfl, ?_, rfl, hlo, hhi⟩⟩
    rw [← h1]
    exact hle _
  · refine lab_ne hr hg cs[q].c2 (v := cs[q].r2) hq hs hx (hz _) (fun y hlo hhi => ?_) h2
    refine ⟨(cs[q], q), hmem, Or.inr ⟨rfl, ?_, rfl, hlo, hhi⟩⟩
    rw [← h2]
    exact hle _

/-- P leaving offset `q U + 2` against C: the cell is the first one of a row of check `q`, and
check `q` passes the values. -/
theorem up_passes {σ : Fin (k + 3) → ℕ} (hr : CReach (table n cs) σ)
    (hg0 : Relation.ReflTransGen (CStep (table n cs)) σ (target n cs))
    (hr' : CReach (table n cs) (Function.update σ tP (σ tP + 1)))
    (hg : Relation.ReflTransGen (CStep (table n cs)) (Function.update σ tP (σ tP + 1))
      (target n cs))
    (hj : ((table n cs).steps tP)[σ tP]? = some tC) {q : ℕ}
    (hup : cv n cs σ tP tC + 1 = cv n cs σ tC tP + q * stride n + 3) :
    ∃ hq : q < cs.length, cs[q].Passes (lab n cs σ) ∧ ∀ a, lab n cs σ a ≤ n := by
  have hx := cv_step hj tC tP
  rw [if_neg fun h => tP_ne_tC h.1.symm] at hx
  have hy := cv_step hj tP tC
  rw [if_pos ⟨rfl, rfl⟩] at hy
  rcases Nat.eq_zero_or_pos (cv n cs σ tC tP) with h0 | hx0
  · exfalso
    have hσ : Function.update σ tP (σ tP + 1) tC = 0 := by
      by_contra hne
      have := one_le_val (n := n) (cs := cs) tP_ne_tC rank_C_P
        (pos := Function.update σ tP (σ tP + 1) tC) (by omega)
      unfold cv at hx h0
      omega
    exact clock_held hg hσ (by omega)
  · have hl := legalP_ok hr' hg (by omega) (by omega)
    rw [hx, hy] at hl
    obtain ⟨hq, s, hs, hxt⟩ := row_of_up cs.length hl hup
    have hz : ∀ a, cv n cs σ tP (tR a) = col n q s := fun a => by
      have := start_P hj (tR_ne_tP a)
      have hcol : col n q s = time n q s + q * stride n + 2 := rfl
      unfold cv at hup hxt ⊢
      omega
    refine ⟨hq, passes_of_rule hr hg0 hq hs hxt hz, fun a => ?_⟩
    obtain ⟨-, sk2⟩ := val_skew hg0 (i := tC) (j := tP) (j' := tR a) tP_ne_tC (tR_ne_tC a)
      (by rw [rank_C_P]; exact Nat.zero_le _)
    have := six_le_time n q s
    exact lab_le_pos hr hg0 a (by omega)

/-- Along a run to the target the band rises by at most one; when it rises, the check of the
old band passes the values. -/
theorem tok_step {σ : Fin (k + 3) → ℕ} {i j : Fin (k + 3)} (hr : CReach (table n cs) σ)
    (hg0 : Relation.ReflTransGen (CStep (table n cs)) σ (target n cs))
    (hr' : CReach (table n cs) (Function.update σ i (σ i + 1)))
    (hg : Relation.ReflTransGen (CStep (table n cs)) (Function.update σ i (σ i + 1))
      (target n cs))
    (hj : ((table n cs).steps i)[σ i]? = some j) :
    tok n cs (Function.update σ i (σ i + 1)) = tok n cs σ ∨
      (tok n cs (Function.update σ i (σ i + 1)) = tok n cs σ + 1 ∧
        ∃ hq : tok n cs σ < cs.length, cs[tok n cs σ].Passes (lab n cs σ) ∧
          ∀ a, lab n cs σ a ≤ n) := by
  have hx := cv_step hj tC tP
  have hy := cv_step hj tP tC
  unfold tok
  by_cases h1 : tC = i ∧ tP = j
  · have h2 : ¬(tP = i ∧ tC = j) := fun h => tP_ne_tC (h.1.trans h1.1.symm)
    rw [if_pos h1] at hx
    rw [if_neg h2] at hy
    rw [hx, hy]
    refine Or.inl (tokv_x cs.length (fun h0 h0' => legalP_ok hr hg0 h0 h0') fun h0 => ?_)
    have := legalP_ok hr' hg (by omega) (by omega)
    rw [hx, hy] at this
    exact this
  · rw [if_neg h1] at hx
    rw [hx]
    by_cases h2 : tP = i ∧ tC = j
    · rw [if_pos h2] at hy
      rw [hy]
      rcases tokv_y (n := n) (cv n cs σ tC tP) (cv n cs σ tP tC) with e | ⟨e, hup⟩
      · exact Or.inl e
      · obtain ⟨rfl, rfl⟩ := h2
        exact Or.inr ⟨e, up_passes hr hg0 hr' hg hj hup⟩
    · rw [if_neg h2] at hy
      rw [hy]
      exact Or.inl rfl

private theorem step_facts {σ σ' : Fin (k + 3) → ℕ} (hr : CReach (table n cs) σ)
    (hs : CStep (table n cs) σ σ')
    (hg : Relation.ReflTransGen (CStep (table n cs)) σ' (target n cs)) :
    (∀ a, lab n cs σ a ≤ lab n cs σ' a) ∧
      (tok n cs σ' = tok n cs σ ∨
        (tok n cs σ' = tok n cs σ + 1 ∧
          ∃ hq : tok n cs σ < cs.length, cs[tok n cs σ].Passes (lab n cs σ) ∧
            ∀ a, lab n cs σ a ≤ n)) := by
  have hr' := hr.tail hs
  have hg0 := Relation.ReflTransGen.head hs hg
  obtain ⟨i, ⟨j, hj, -⟩, rfl⟩ := hs
  exact ⟨lab_step hr hg0 hr' hg hj, tok_step hr hg0 hr' hg hj⟩

private theorem anti {l : List (Check (k + 1))} {v w : Fin (k + 1) → ℕ} (h : ∀ a, v a ≤ w a)
    (hw : AcceptsFrom n l w) : AcceptsFrom n l v := by
  cases l with
  | nil => trivial
  | cons c l =>
    obtain ⟨v', h1, h2, h3, h4⟩ := hw
    exact ⟨v', fun a => (h a).trans (h1 a), h2, h3, h4⟩

private theorem tok_origin : tok n cs (fun _ => 0) = 0 := by
  show tokv n (val (table n cs) tC tP 0) (val (table n cs) tP tC 0) = 0
  rw [val_zero, val_zero]
  exact tokv_zero n

private theorem lab_origin : lab n cs (fun _ => 0) = fun _ => 0 := by
  funext a
  show labv n cs.length (val (table n cs) tC (tR a) 0) (val (table n cs) (tR a) tC 0) = 0
  rw [val_zero, val_zero]
  unfold labv
  rw [if_pos (by unfold tailStart free; omega)]
  simp [g]

private theorem tok_target : tok n cs (target n cs) = cs.length := by
  have hWP : 1 ≤ wallP n cs.length := by unfold wallP meet; omega
  have hR0 : rounds n cs.length 0 = meet n cs.length + 2 := by simp [rounds]
  have hR1 : rounds n cs.length 1 = wallP n cs.length + 2 := by simp [rounds]
  have e1 : cv n cs (target n cs) tC tP = meet n cs.length := by
    unfold cv
    rw [target_C]
    exact RoundRobin.val_round (robin n cs) tP_ne_tC
      (by show meet n cs.length ≤ rounds n cs.length 0; omega)
  have e2 : cv n cs (target n cs) tP tC = wallP n cs.length := by
    unfold cv
    rw [target_P, RoundRobin.val_mid (robin n cs) tP_ne_tC.symm (h := wallP n cs.length - 1)
      (e := 1) (by show wallP n cs.length - 1 < rounds n cs.length 1; omega) (by omega),
      rank_P_C, if_pos Nat.zero_lt_one]
    omega
  unfold tok
  rw [e1, e2]
  exact tokv_target n cs.length

/-- A reached vector that reaches the target accepts the checks from its band on, starting
from its values. -/
theorem key {σ : Fin (k + 3) → ℕ}
    (hg : Relation.ReflTransGen (CStep (table n cs)) σ (target n cs)) :
    CReach (table n cs) σ → AcceptsFrom n (cs.drop (tok n cs σ)) (lab n cs σ) := by
  induction hg using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro _
    rw [tok_target, List.drop_length]
    trivial
  | head hs hg ih =>
    intro hr
    obtain ⟨hmono, htok⟩ := step_facts hr hs hg
    have ih' := ih (hr.tail hs)
    rcases htok with e | ⟨e, hq, hpass, hle⟩
    · rw [e] at ih'
      exact anti hmono ih'
    · rw [e] at ih'
      rw [List.drop_eq_getElem_cons hq]
      exact ⟨_, fun _ => le_rfl, hle, hpass, anti hmono ih'⟩

end Sound

/-- A run to the dead end gives an accepting computation. -/
theorem sound (h : CReach (table n cs) (target n cs)) : Accepts n cs := by
  have h0 := Sound.key h Relation.ReflTransGen.refl
  rw [Sound.tok_origin, List.drop_zero, Sound.lab_origin] at h0
  exact h0

end Minerva.Process.Deadlock.Token

/-- info: 'Minerva.Process.Deadlock.Token.Sound.lab_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Sound.lab_step

/-- info: 'Minerva.Process.Deadlock.Token.Sound.lab_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Sound.lab_ne

/-- info: 'Minerva.Process.Deadlock.Token.Sound.passes_of_rule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Sound.passes_of_rule

/-- info: 'Minerva.Process.Deadlock.Token.Sound.up_passes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Sound.up_passes

/-- info: 'Minerva.Process.Deadlock.Token.Sound.tok_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Sound.tok_step

/-- info: 'Minerva.Process.Deadlock.Token.Sound.key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Sound.key

/-- info: 'Minerva.Process.Deadlock.Token.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.sound
