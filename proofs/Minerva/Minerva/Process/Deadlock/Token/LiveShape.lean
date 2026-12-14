import Minerva.Process.Deadlock.Token.LiveCells
import Minerva.Process.Deadlock.Clock.Wait

/-!
# A clock, a token and one thread per counter: blocked threads

## The question

If thread `i` of `table` is blocked by `j` in a vector with no excluded pair, where do the
counters of `i` stand, and which hold family of the plane `(i, j)` holds?

## What the module owns

* `bad_iff`, `rounds_C`, `rounds_P`, `rounds_R`, `bad_CP`, `bad_CR`, `bad_PR`, `bad_RR`: the cells
  of `table` by thread kind. This is the only place where `table` and `Core` are unfolded.
* `rank_lt_iff`, `shape`: a blocked thread stands at `h * (k + 2) + rank i j`, has `h + 2` at most
  its rounds, and is at `h + 1` against the partners before `j`, at `h` against the others.
* `blocker_pos`, `symm_bad`: the blocker is inside its range; the excluded cell, mirrored.
* `cp_block`, `pc_block`, `cr_block`, `rc_block`, `pr_block`, `rp_block`, `rr_block`: the hold
  families of `LiveCells` for each ordered pair of kinds, stated on the counters.
* `two`: no two threads hold each other.

## Non-claims

No dead end is assumed here: every statement holds in any vector without excluded pairs.
-/

namespace Minerva.Process.Deadlock.Token.Liveness

open Minerva.Process.Deadlock.Exclusion
open Minerva.Process.Deadlock.Token
open Minerva.Process.Deadlock.Clock (Check Blocked)

variable {k n : ℕ} {cs : List (Check (k + 1))}

private theorem bad_iff (i j : Fin (k + 3)) (p q : ℕ) :
    (table n cs).bad i j p q ↔ 0 < p ∧ p < rounds n cs.length i.val ∧ 0 < q ∧
      q < rounds n cs.length j.val ∧ Core n cs i.val j.val p q := Iff.rfl

private theorem rounds_C (r : ℕ) : rounds n r 0 = meet n r + 2 := rfl

private theorem rounds_P (r : ℕ) : rounds n r 1 = wallP n r + 2 := rfl

theorem rounds_R (r : ℕ) {t : ℕ} (h : 2 ≤ t) : rounds n r t = wall n r + 2 := by
  unfold rounds
  rw [if_neg (by omega), if_neg (by omega)]

private theorem bad_CP {i j : Fin (k + 3)} (hi : i.val = 0) (hj : j.val = 1) (p q : ℕ) :
    (table n cs).bad i j p q ↔ BCP n cs.length p q := by
  rw [bad_iff, hi, hj, rounds_C, rounds_P]
  unfold Core BCP
  rw [if_neg (by omega), if_pos rfl, if_pos rfl]

theorem bad_CR {i j : Fin (k + 3)} (hi : i.val = 0) (hj : 2 ≤ j.val) (p q : ℕ) :
    (table n cs).bad i j p q ↔ BCR n cs.length k (j.val - 2) p q := by
  rw [bad_iff, hi, rounds_C, rounds_R _ hj]
  unfold Core BCR
  rw [if_neg (by omega), if_pos rfl, if_neg (by omega)]

private theorem bad_PR {i j : Fin (k + 3)} (hi : i.val = 1) (hj : 2 ≤ j.val) (p q : ℕ) :
    (table n cs).bad i j p q ↔ BPR n cs (j.val - 2) p q := by
  rw [bad_iff, hi, rounds_P, rounds_R _ hj]
  unfold Core BPR
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]

private theorem bad_RR {i j : Fin (k + 3)} (hi : 2 ≤ i.val) (hj : 2 ≤ j.val) (hij : i.val < j.val)
    (p q : ℕ) :
    (table n cs).bad i j p q ↔ BRR n cs.length (i.val - 2) (j.val - 2) p q := by
  rw [bad_iff, rounds_R _ hi, rounds_R _ hj]
  unfold Core BRR
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_pos hij]

private theorem rank_lt_iff {m : ℕ} {i j l : Fin (m + 1)} (hl : l ≠ i) (hj : j ≠ i) :
    RoundRobin.rank i l < RoundRobin.rank i j ↔ l.val < j.val := by
  have h1 : l.val ≠ i.val := fun h => hl (Fin.ext h)
  have h2 : j.val ≠ i.val := fun h => hj (Fin.ext h)
  unfold RoundRobin.rank
  split_ifs <;> omega

/-- A blocked thread: its round `h`, its place, and all its counters. -/
theorem shape {σ : Fin (k + 3) → ℕ} {i j : Fin (k + 3)} (hb : Blocked (table n cs) σ i j) :
    ∃ h, σ i = h * (k + 2) + RoundRobin.rank i j ∧ h + 2 ≤ rounds n cs.length i.val ∧ j ≠ i ∧
      ∀ l, l ≠ i → val (table n cs) i l (σ i) = h + if l.val < j.val then 1 else 0 := by
  obtain ⟨h1, h2⟩ := hb
  have hlt : σ i < ((table n cs).steps i).length := (List.getElem?_eq_some_iff.mp h1).1
  rw [RoundRobin.length_steps (robin n cs)] at hlt
  rcases RoundRobin.pos_cases (R := roundsOf n cs.length) i hlt.le with he | ⟨h, e, hh, he, hpos⟩
  · omega
  rw [hpos, RoundRobin.step_mid (robin n cs) i hh he] at h1
  have hj : j = RoundRobin.nth i e he := (Option.some_inj.mp h1).symm
  have hji : j ≠ i := hj ▸ RoundRobin.nth_ne i he
  have hr : RoundRobin.rank i j = e := hj ▸ RoundRobin.rank_nth i he
  have hval : ∀ l, l ≠ i → val (table n cs) i l (σ i) = h + if l.val < j.val then 1 else 0 := by
    intro l hl
    rw [hpos, RoundRobin.val_mid (robin n cs) hl hh he.le, ← hr,
      if_congr (rank_lt_iff hl hji) rfl rfl]
  refine ⟨h, by rw [hpos, hr], ?_, hji, hval⟩
  have := h2.2.1
  rw [hval j hji, if_neg (lt_irrefl _)] at this
  exact this

/-- The counter of a blocker against the blocked thread is inside its range. -/
theorem blocker_pos {σ : Fin (k + 3) → ℕ} {i j : Fin (k + 3)} (hb : Blocked (table n cs) σ i j) :
    0 < val (table n cs) j i (σ j) ∧ val (table n cs) j i (σ j) < rounds n cs.length j.val :=
  ⟨hb.2.2.2.1, hb.2.2.2.2.1⟩

private theorem symm_bad {σ : Fin (k + 3) → ℕ} {i j : Fin (k + 3)}
    (hb : Blocked (table n cs) σ i j) :
    (table n cs).bad j i (val (table n cs) j i (σ j)) (val (table n cs) i j (σ i) + 1) :=
  ((table n cs).symm _ _ _ _).mp hb.2

variable {σ : Fin (k + 3) → ℕ}

/-- C held by P. -/
theorem cp_block (hl : Legal n cs σ) {i j : Fin (k + 3)} (hi : i.val = 0) (hj : j.val = 1)
    (hb : Blocked (table n cs) σ i j) :
    (val (table n cs) i j (σ i) = 0 ∨
      HoldCP n cs.length (val (table n cs) i j (σ i)) (val (table n cs) j i (σ j))) ∧
      val (table n cs) i j (σ i) ≤ meet n cs.length := by
  have h1 := (bad_CP hi hj _ _).mp hb.2
  have h0 : ¬BCP n cs.length (val (table n cs) i j (σ i)) (val (table n cs) j i (σ j)) :=
    fun h => hl i j ((bad_CP hi hj _ _).mpr h)
  exact ⟨cp_c h0 h1, by have := h1.2.1; omega⟩

/-- P held by C. -/
theorem pc_block (hl : Legal n cs σ) {i j : Fin (k + 3)} (hi : i.val = 1) (hj : j.val = 0)
    (hb : Blocked (table n cs) σ i j) :
    HeldPC n cs.length (val (table n cs) j i (σ j)) (val (table n cs) i j (σ i)) := by
  have h1 := (bad_CP hj hi _ _).mp (symm_bad hb)
  have h0 : ¬BCP n cs.length (val (table n cs) j i (σ j)) (val (table n cs) i j (σ i)) :=
    fun h => hl j i ((bad_CP hj hi _ _).mpr h)
  exact cp_p h0 h1

/-- C held by a counter thread. -/
theorem cr_block (hl : Legal n cs σ) {i j : Fin (k + 3)} (hi : i.val = 0) (hj : 2 ≤ j.val)
    (hb : Blocked (table n cs) σ i j) :
    HoldCR n cs.length (val (table n cs) i j (σ i)) (val (table n cs) j i (σ j)) ∧
      val (table n cs) i j (σ i) ≤ meet n cs.length := by
  have h1 := (bad_CR hi hj _ _).mp hb.2
  have h0 : ¬BCR n cs.length k (j.val - 2) (val (table n cs) i j (σ i))
      (val (table n cs) j i (σ j)) :=
    fun h => hl i j ((bad_CR hi hj _ _).mpr h)
  exact ⟨cr_c h0 h1, by have := h1.2.1; omega⟩

/-- A counter thread held by C. -/
theorem rc_block (hl : Legal n cs σ) {i j : Fin (k + 3)} (hi : 2 ≤ i.val) (hj : j.val = 0)
    (hb : Blocked (table n cs) σ i j) :
    HeldRC n cs.length k (i.val - 2) (val (table n cs) j i (σ j)) (val (table n cs) i j (σ i)) := by
  have h1 := (bad_CR hj hi _ _).mp (symm_bad hb)
  have h0 : ¬BCR n cs.length k (i.val - 2) (val (table n cs) j i (σ j))
      (val (table n cs) i j (σ i)) :=
    fun h => hl j i ((bad_CR hj hi _ _).mpr h)
  exact cr_r h0 h1

/-- P held by a counter thread. -/
theorem pr_block {i j : Fin (k + 3)} (hi : i.val = 1) (hj : 2 ≤ j.val)
    (hb : Blocked (table n cs) σ i j) :
    BadP n cs (j.val - 2) (val (table n cs) i j (σ i) + 1) (val (table n cs) j i (σ j)) :=
  ((bad_PR hi hj _ _).mp hb.2).2.2.2.2

/-- A counter thread held by P. -/
theorem rp_block (hl : Legal n cs σ) {i j : Fin (k + 3)} (hi : 2 ≤ i.val) (hj : j.val = 1)
    (hb : Blocked (table n cs) σ i j) :
    BadP n cs (i.val - 2) (val (table n cs) j i (σ j)) (val (table n cs) i j (σ i) + 1) ∧
      HeldRP n cs.length (i.val - 2) (val (table n cs) j i (σ j)) (val (table n cs) i j (σ i)) := by
  have h1 := (bad_PR hj hi _ _).mp (symm_bad hb)
  have h0 : ¬BPR n cs (i.val - 2) (val (table n cs) j i (σ j)) (val (table n cs) i j (σ i)) :=
    fun h => hl j i ((bad_PR hj hi _ _).mpr h)
  exact ⟨h1.2.2.2.2, pr_r h0 h1⟩

/-- Two counter threads: the lower one at the wall, or the upper one at 0 with the lower one
at the wall. -/
theorem rr_block (hl : Legal n cs σ) {i j : Fin (k + 3)} (hi : 2 ≤ i.val) (hj : 2 ≤ j.val)
    (hb : Blocked (table n cs) σ i j) :
    (j.val = i.val + 1 ∧ val (table n cs) i j (σ i) + 1 = wall n cs.length ∧
        1 ≤ val (table n cs) j i (σ j) ∧ val (table n cs) j i (σ j) ≤ wall n cs.length) ∨
      (i.val = j.val + 1 ∧ val (table n cs) j i (σ j) = wall n cs.length ∧
        val (table n cs) i j (σ i) = 0) := by
  obtain ⟨-, -, -, hji, -⟩ := shape hb
  have hne : i.val ≠ j.val := fun h => hji (Fin.ext h).symm
  rcases Nat.lt_or_gt_of_ne hne with hij | hij
  · obtain ⟨-, -, -, -, hab, hx, hy1, hy2⟩ := (bad_RR hi hj hij _ _).mp hb.2
    exact Or.inl ⟨by omega, hx, hy1, hy2⟩
  · obtain ⟨hx0, hx1, hy0, hy1, hab, hx, hy, hy'⟩ := (bad_RR hj hi hij _ _).mp (symm_bad hb)
    refine Or.inr ⟨by omega, hx, ?_⟩
    by_contra hc
    exact hl j i ((bad_RR hj hi hij _ _).mpr ⟨hx0, hx1, by omega, by omega, hab, hx, by omega,
      by omega⟩)

/-- No two threads hold each other. -/
theorem two (hl : Legal n cs σ) {i j : Fin (k + 3)} (h1 : Blocked (table n cs) σ i j)
    (h2 : Blocked (table n cs) σ j i) : False := by
  obtain ⟨-, -, -, hji, -⟩ := shape h1
  have hne : i.val ≠ j.val := fun h => hji (Fin.ext h).symm
  have key : ∀ {a b : Fin (k + 3)}, a.val < b.val → Blocked (table n cs) σ a b →
      Blocked (table n cs) σ b a → False := by
    intro a b hab ha hb
    have l0 := hl a b
    have b1 := ha.2
    have b2 := symm_bad hb
    rcases Nat.lt_or_ge a.val 1 with ha0 | ha1
    · have ha0 : a.val = 0 := by omega
      rcases Nat.lt_or_ge b.val 2 with hb1 | hb2
      · have hb1 : b.val = 1 := by omega
        rw [bad_CP ha0 hb1] at l0 b1 b2
        exact cp_two l0 b1 b2
      · rw [bad_CR ha0 hb2] at l0 b1 b2
        exact cr_two l0 b1 b2
    · rcases Nat.lt_or_ge a.val 2 with ha2 | ha2
      · have ha1 : a.val = 1 := by omega
        rw [bad_PR ha1 (by omega)] at b1 b2
        exact pr_two b1 b2
      · rcases rr_block hl ha2 (by omega) ha with ⟨-, e1, -⟩ | ⟨e, -⟩
        · rcases rr_block hl (by omega) ha2 hb with ⟨e, -⟩ | ⟨-, e2, -⟩
          · omega
          · omega
        · omega
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact key h h1 h2
  · exact key h h2 h1

end Minerva.Process.Deadlock.Token.Liveness

/-- info: 'Minerva.Process.Deadlock.Token.Liveness.rounds_R' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Liveness.rounds_R

/-- info: 'Minerva.Process.Deadlock.Token.Liveness.bad_CR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Liveness.bad_CR

/-- info: 'Minerva.Process.Deadlock.Token.Liveness.shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Liveness.shape

/-- info: 'Minerva.Process.Deadlock.Token.Liveness.blocker_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Liveness.blocker_pos

/-- info: 'Minerva.Process.Deadlock.Token.Liveness.cp_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Liveness.cp_block

/-- info: 'Minerva.Process.Deadlock.Token.Liveness.pc_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Liveness.pc_block

/-- info: 'Minerva.Process.Deadlock.Token.Liveness.cr_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Liveness.cr_block

/-- info: 'Minerva.Process.Deadlock.Token.Liveness.rc_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Liveness.rc_block

/-- info: 'Minerva.Process.Deadlock.Token.Liveness.pr_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Liveness.pr_block

/-- info: 'Minerva.Process.Deadlock.Token.Liveness.rp_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Liveness.rp_block

/-- info: 'Minerva.Process.Deadlock.Token.Liveness.rr_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Liveness.rr_block

/-- info: 'Minerva.Process.Deadlock.Token.Liveness.two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Liveness.two
