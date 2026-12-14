import Minerva.Process.Deadlock.EntrySelection.SoundDetourLocal

/-!
# Entry selection: steps from `detour k w`

Helpers of `SoundDetour`, in `Detour`: the two parts of the family on plain counters (`D01`,
`D2`), the numbers of slot `k` and band `w` that every step uses (`Ctx`, `ctx_mk`), and one lemma
per step kind (`step02` .. `step20`, `lane_top`): where the moved counter lands, or that the step
is not enabled.
-/

namespace Minerva.Process.Deadlock.EntrySelection

variable (n : ℕ) (es : List (ℕ × ℕ)) {sh : Bool}

namespace Detour

/-- Plane 01 part of `detour k w`: lead within one of `12 w`, the over-run along row 01, or the
bump. -/
def D01 (k w : ℕ) (x01 x10 : ℤ) : Prop :=
  (x01 - x10 = 12 * (w : ℤ) - 1 ∨ x01 - x10 = 12 * (w : ℤ) ∨ x01 - x10 = 12 * (w : ℤ) + 1) ∨
    (x10 = Y n k + 1 ∧ Y n k + 12 * (w : ℤ) ≤ x01 ∧ x01 ≤ Y n k + 12 * (w : ℤ) + 5) ∨
    (x01 = Y n k + 12 * (w : ℤ) + 5 ∧ (x10 = Y n k + 2 ∨ x10 = Y n k + 3))

/-- Thread 2 part of `detour k w`: the detour row, or the detour column. -/
def D2 (k w : ℕ) (x02 x12 x21 x20 : ℤ) : Prop :=
  (x20 = Y n k - 4 ∧ Y n k - 4 + 12 * (w : ℤ) ≤ x02 ∧ x02 ≤ Y n k + 12 * (w : ℤ) + 5) ∨
    (x02 = Y n k + 12 * (w : ℤ) + 5 ∧ Y n k - 3 ≤ x20 ∧ x20 ≤ Y n k + 4 ∧
      (x21 ≤ Y n k - 3 ∨ Y n k + 2 ≤ x12))

theorem famDetour_iff (s : Cfg) :
    FamDetour n es s ↔ ∃ k, k < es.length ∧ ∃ w, w < n ∧ w ≠ U es k ∧ Tok es k w ∧
      D01 n k w s.x01 s.x10 ∧ D2 n k w s.x02 s.x12 s.x21 s.x20 :=
  Iff.rfl

/-- The numbers of slot `k` and band `w` used by every step. -/
structure Ctx (k w : ℕ) : Prop where
  hk : k < es.length
  hw : w < n
  hu : U es k ≠ w
  hY : 14 ≤ Y n k
  hG : 12 * (w : ℤ) ≤ span n
  hS : 12 ≤ span n
  hH : Y n k + 2 * span n + 16 ≤ horizon n es
  h0 : w = 0 ∨ 50 ≤ Y n k
  hR0 : R0 n es = horizon n es + span n + 12
  hR1 : R1 n es = horizon n es + 9
  hR2 : R2 n es = horizon n es + 6

theorem ctx_mk (hn : 2 ≤ n) {k w : ℕ} (hk : k < es.length) (hw : w < n)
    (hu : w ≠ U es k) (htok : Tok es k w) : Ctx n es k w where
  hk := hk
  hw := hw
  hu := Ne.symm hu
  hY := Y_ge n k
  hG := le_span n hw
  hS := by
    have := le_span n (show 1 < n by omega)
    omega
  hH := by
    have := Y_le_horizon n es hk
    have := period_eq n
    omega
  h0 := tok_pos n es hn htok
  hR0 := rfl
  hR1 := rfl
  hR2 := rfl

section Steps

variable {n es} {k w : ℕ} {x02 x01 x10 x12 x21 x20 : ℤ}

/-- Rounds of a detour state. -/
private theorem bounds (h1 : D01 n k w x01 x10) (h2 : D2 n k w x02 x12 x21 x20) (hw1 : x01 ≤ x02)
    (hw2 : x02 ≤ x01 + 1) :
    Y n k + 12 * (w : ℤ) - 4 ≤ x02 ∧ x02 ≤ Y n k + 12 * (w : ℤ) + 5 ∧
      Y n k - 6 ≤ x10 ∧ x10 ≤ Y n k + 6 ∧ Y n k - 4 ≤ x20 ∧ x20 ≤ Y n k + 4 := by
  unfold D01 at h1
  unfold D2 at h2
  omega

/-- Raise `x02`: along the detour row; at its end and on the column no cell. -/
theorem step02 (hs : Sorted n es) (hc : Ctx n es k w) (h2 : D2 n k w x02 x12 x21 x20)
    (ho : Open02 n es (x02 + 1) x20) : D2 n k w (x02 + 1) x12 x21 x20 := by
  obtain ⟨hk, -, -, hY, hG, hS, hH, -, hR0, -, hR2⟩ := hc
  have hb : Y n k - 4 ≤ x20 ∧ x20 ≤ Y n k + 4 ∧ Y n k - 4 + 12 * (w : ℤ) ≤ x02 ∧
      x02 ≤ Y n k + 12 * (w : ℤ) + 5 := by
    unfold D2 at h2
    omega
  have hend : x02 ≠ Y n k + 12 * (w : ℤ) + 5 := by
    intro he
    have hcell := cell02_of_open ho (by omega) (by omega) (by omega) (by omega)
    rcases cell02_near n es hs hk (by omega) (by omega) (by omega) hcell with
      ⟨w2, -, hoff, -⟩ | ⟨w2, -, -, h⟩
    · omega
    · omega
  unfold D2 at h2 ⊢
  omega

/-- Raise `x01`: within one of the band, onto the over-run, or onto the bump. -/
theorem step01 (hc : Ctx n es k w) (h1 : D01 n k w x01 x10) (h2 : D2 n k w x02 x12 x21 x20)
    (hp : x02 = x01 + 1) (ho : Open01 n es sh (x01 + 1) x10) : D01 n k w (x01 + 1) x10 := by
  obtain ⟨hk, -, -, hY, hG, hS, hH, -, hR0, hR1, -⟩ := hc
  have hb : Y n k + 12 * (w : ℤ) - 4 ≤ x02 ∧ x02 ≤ Y n k + 12 * (w : ℤ) + 5 := by
    unfold D2 at h2
    omega
  unfold D01 at h1 ⊢
  by_cases hx : x01 - x10 = 12 * (w : ℤ) + 1
  · have hcell := cell01_of_open ho (by omega) (by omega) (by omega) (by omega)
    rcases cell01_near n es hk (by omega) (by omega) (by omega) hcell with
      ⟨w2, -, -, hoff⟩ | ⟨hr, -, -⟩ | ⟨w2, -, -, -, ha, hb3⟩
    · omega
    · omega
    · omega
  · omega

/-- Raise `x10`: within one of the band, or onto the bump; below the band no cell. -/
theorem step10 (hc : Ctx n es k w) (h1 : D01 n k w x01 x10) (h2 : D2 n k w x02 x12 x21 x20)
    (hw1 : x01 ≤ x02) (hw2 : x02 ≤ x01 + 1) (hl : Open01 n es sh x01 x10)
    (ho : Open01 n es sh x01 (x10 + 1)) : D01 n k w x01 (x10 + 1) := by
  obtain ⟨hk, -, -, hY, hG, hS, hH, -, hR0, hR1, -⟩ := hc
  have hb : Y n k + 12 * (w : ℤ) - 4 ≤ x02 ∧ x02 ≤ Y n k + 12 * (w : ℤ) + 5 := by
    unfold D2 at h2
    omega
  unfold D01 at h1 ⊢
  by_cases hm : x01 - x10 = 12 * (w : ℤ) - 1
  · exfalso
    have hcell := cell01_of_open hl (by omega) (by omega) (by omega) (by omega)
    rcases cell01_near n es hk (by omega) (by omega) (by omega) hcell with
      ⟨w2, -, -, hoff⟩ | ⟨hr, -, -⟩ | ⟨w2, -, -, -, ha, hb3⟩
    · omega
    · have hcell2 := cell01_of_open ho (by omega) (by omega) (by omega) (by omega)
      rcases cell01_near n es hk (by omega) (by omega) (by omega) hcell2 with
        ⟨w2, -, -, hoff⟩ | ⟨hr3, -, -⟩ | ⟨w2, -, -, -, ha, hb3⟩
      · omega
      · omega
      · omega
    · omega
  · by_cases hr : x10 = Y n k + 1 ∧ x01 = Y n k + 12 * (w : ℤ) + 4
    · exfalso
      have hcell2 := cell01_of_open ho (by omega) (by omega) (by omega) (by omega)
      rcases cell01_near n es hk (by omega) (by omega) (by omega) hcell2 with
        ⟨w2, -, -, hoff⟩ | ⟨hr3, -, -⟩ | ⟨w2, -, -, -, ha, hb3⟩
      · omega
      · omega
      · omega
    · omega

/-- Raise `x12`: only helps the column condition. -/
theorem step12 (h2 : D2 n k w x02 x12 x21 x20) : D2 n k w x02 (x12 + 1) x21 x20 := by
  unfold D2 at h2 ⊢
  omega

/-- Raise `x21`: thread 2 cannot come up to `Y - 2` while thread 1 stands on `Y` or `Y + 1`. -/
theorem step21 (hs : Sorted n es) (hc : Ctx n es k w) (h1 : D01 n k w x01 x10)
    (h2 : D2 n k w x02 x12 x21 x20) (hw1 : x01 ≤ x02) (hw2 : x02 ≤ x01 + 1) (hw3 : x12 ≤ x10)
    (hw4 : x10 ≤ x12 + 1) (hp : x21 = x20) (ho : Open12 n es x12 (x21 + 1)) :
    D2 n k w x02 x12 (x21 + 1) x20 := by
  obtain ⟨hk, -, -, hY, hG, hS, hH, -, -, hR1, hR2⟩ := hc
  have hb := bounds h1 h2 hw1 hw2
  by_cases hbad : x02 = Y n k + 12 * (w : ℤ) + 5 ∧ x20 = Y n k - 3 ∧ x12 ≤ Y n k + 1
  · exfalso
    have hx10 : Y n k + 1 ≤ x10 := by
      unfold D01 at h1
      omega
    have hcell := cell12_of_open ho (by omega) (by omega) (by omega) (by omega)
    rcases cell12_near n es hs hk (c := x21 + 1) (by omega) (by omega) hcell with
      h | ⟨h, h5⟩ | ⟨-, -, h⟩
    · unfold Band12 at h
      omega
    · omega
    · omega
  · unfold D2 at h2 ⊢
    omega

/-- Raise `x20`: from the row only onto the column; on the column up to `Y + 4`, then out. -/
theorem step20 (hs : Sorted n es) (hc : Ctx n es k w) (h2 : D2 n k w x02 x12 x21 x20)
    (hp : x21 = x20 + 1) (ho : Open02 n es x02 (x20 + 1)) :
    D2 n k w x02 x12 x21 (x20 + 1) ∨
      (x02 = Y n k + 12 * (w : ℤ) + 5 ∧ x20 = Y n k + 4 ∧ Y n k + 2 ≤ x12) := by
  obtain ⟨hk, -, hu, hY, hG, hS, hH, -, hR0, -, hR2⟩ := hc
  unfold D2 at h2 ⊢
  rcases h2 with ⟨h3, h4, h5⟩ | ⟨h3, h4, h5, h6⟩
  · have hcell := cell02_of_open ho (by omega) (by omega) (by omega) (by omega)
    rcases cell02_near n es hs hk (by omega) (by omega) (by omega) hcell with
      ⟨w2, -, hoff, hnb⟩ | ⟨w2, -, -, h⟩
    · obtain rfl : w2 = w := by omega
      exact absurd (blocked_of n es hk hu (by omega) (by omega) (by omega)) hnb
    · omega
  · omega

/-- Leaving the top of the column: the state is in lockstep within one of band `w`. -/
theorem lane_top (hs : Sorted n es) (hc : Ctx n es k w) (h1 : D01 n k w x01 x10)
    (hw1 : x01 ≤ x02) (hw2 : x02 ≤ x01 + 1) (hw3 : x12 ≤ x10) (hw4 : x10 ≤ x12 + 1)
    (hx02 : x02 = Y n k + 12 * (w : ℤ) + 5) (hx21 : x21 = Y n k + 5) (hb : Y n k + 2 ≤ x12)
    (hl : Open12 n es x12 x21) :
    (x01 - x10 = 12 * (w : ℤ) - 1 ∨ x01 - x10 = 12 * (w : ℤ) ∨ x01 - x10 = 12 * (w : ℤ) + 1) ∧
      -1 ≤ x12 - x21 ∧ x12 - x21 ≤ 1 := by
  obtain ⟨hk, -, -, hY, hG, hS, hH, -, -, hR1, hR2⟩ := hc
  unfold D01 at h1
  have hx10 : x10 ≤ Y n k + 6 := by omega
  have hcell := cell12_of_open hl (by omega) (by omega) (by omega) (by omega)
  rcases cell12_near n es hs hk (c := x21) (by omega) (by omega) hcell with
    h | ⟨h, -⟩ | ⟨-, h, -⟩
  · unfold Band12 at h
    omega
  · omega
  · omega

end Steps

end Detour

end Minerva.Process.Deadlock.EntrySelection

/-- info: 'Minerva.Process.Deadlock.EntrySelection.Detour.famDetour_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.Detour.famDetour_iff

/-- info: 'Minerva.Process.Deadlock.EntrySelection.Detour.ctx_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.Detour.ctx_mk

/-- info: 'Minerva.Process.Deadlock.EntrySelection.Detour.step02' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.Detour.step02

/-- info: 'Minerva.Process.Deadlock.EntrySelection.Detour.step01' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.Detour.step01

/-- info: 'Minerva.Process.Deadlock.EntrySelection.Detour.step10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.Detour.step10

/-- info: 'Minerva.Process.Deadlock.EntrySelection.Detour.step12' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.Detour.step12

/-- info: 'Minerva.Process.Deadlock.EntrySelection.Detour.step21' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.Detour.step21

/-- info: 'Minerva.Process.Deadlock.EntrySelection.Detour.step20' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.Detour.step20

/-- info: 'Minerva.Process.Deadlock.EntrySelection.Detour.lane_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.Detour.lane_top
