import Minerva.Process.Deadlock.EntrySelection.SoundDetourStep

/-!
# Entry selection: an open step from every `detour` state

Helpers of `SoundDetour`, in `Detour`: `live_row` and `live_col`, with the plane 12 facts
`p12_low` and `p12_col`.

## Proof

On the detour row (`x20 = Y - 4`): thread 0 moves along the row, or thread 2 goes up the column at
its end, or thread 2 catches up to `Y - 3`; otherwise thread 0 or 1 moves in plane 01. On the
column: thread 2 moves unless it stands level with thread 1, or at `Y - 3` below thread 1 on `Y`
or `Y + 1`; then thread 1 or thread 0 moves.
-/

namespace Minerva.Process.Deadlock.EntrySelection

variable (n : ℕ) (es : List (ℕ × ℕ)) {sh : Bool}

namespace Detour

section Live

variable {n es} {k w : ℕ} {x02 x01 x10 x12 x21 x20 : ℤ}

/-- Plane 12 below the entry: band or lag, so `c ≤ b ≤ Y + 5`. -/
private theorem p12_low (hs : Sorted n es) (hc : Ctx n es k w) {b c : ℤ} (h1 : Y n k - 4 ≤ c)
    (h2 : c ≤ Y n k - 1) (h3 : 0 < b) (h4 : b < R1 n es) (hl : Open12 n es b c) :
    c ≤ b ∧ b ≤ Y n k + 5 := by
  obtain ⟨hk, -, -, hY, -, hS, hH, -, -, hR1, hR2⟩ := hc
  have hcell := cell12_of_open hl h3 (by omega) h4 (by omega)
  rcases cell12_near n es hs hk h1 (by omega) hcell with h | ⟨-, h⟩ | ⟨h, h5, -⟩
  · unfold Band12 at h
    omega
  · omega
  · omega

/-- Plane 12 beside the column: band or lag (row 12 is excluded by the column condition). -/
private theorem p12_col (hs : Sorted n es) (hc : Ctx n es k w) {b c : ℤ} (h1 : Y n k - 3 ≤ c)
    (h2 : c ≤ Y n k + 4) (hcd : c ≤ Y n k - 3 ∨ Y n k + 2 ≤ b) (h3 : 0 < b)
    (h4 : b < R1 n es) (hl : Open12 n es b c) :
    (b - c = 0 ∨ b - c = 1) ∨ (b ≤ Y n k + 5 ∧ 2 ≤ b - c ∧ (Y n k + 1 < b ∨ c ≤ Y n k - 3)) := by
  obtain ⟨hk, -, -, hY, -, hS, hH, -, -, hR1, hR2⟩ := hc
  have hcell := cell12_of_open hl h3 (by omega) h4 (by omega)
  rcases cell12_near n es hs hk (by omega) (by omega) hcell with h | ⟨h, h5⟩ | h
  · exact Or.inl h
  · omega
  · exact Or.inr h

/-- A state on the detour row can step. -/
theorem live_row (hs : Sorted n es) (hc : Ctx n es k w) (h1 : D01 n k w x01 x10)
    (hA : x20 = Y n k - 4 ∧ Y n k - 4 + 12 * (w : ℤ) ≤ x02 ∧ x02 ≤ Y n k + 12 * (w : ℤ) + 5)
    (hw1 : x01 ≤ x02) (hw2 : x02 ≤ x01 + 1) (hw3 : x12 ≤ x10) (hw4 : x10 ≤ x12 + 1)
    (hw5 : x20 ≤ x21) (hw6 : x21 ≤ x20 + 1) (hl1 : Open01 n es sh x01 x10)
    (hl2 : Open12 n es x12 x21) : ∃ t, MStep n es sh ⟨x02, x01, x10, x12, x21, x20⟩ t := by
  have hc0 := hc
  obtain ⟨hk, hwn, hu, hY, hG, hS, hH, h0, hR0, hR1, hR2⟩ := hc0
  obtain ⟨hA1, hA2, hA3⟩ := hA
  have hb10 : Y n k - 6 ≤ x10 ∧ x10 ≤ Y n k + 6 := by
    unfold D01 at h1
    omega
  have hn01 : x10 ≤ Y n k → 12 * (w : ℤ) - 1 ≤ x01 - x10 ∧ x01 - x10 ≤ 12 * (w : ℤ) + 1 := by
    unfold D01 at h1
    omega
  -- thread 0 along the detour row
  by_cases L1 : x02 = x01 ∧ x02 ≤ Y n k + 12 * (w : ℤ) + 4
  · exact go02 L1.1 (by omega)
      (open02_detour hk hwn hu (Or.inl ⟨hA1, by omega, by omega⟩))
  -- thread 2 up the column at the end of the row
  by_cases L2 : x21 = x20 + 1 ∧ x02 = Y n k + 12 * (w : ℤ) + 5
  · exact go20 L2.1 (open02_detour hk hwn hu (Or.inr ⟨L2.2, by omega, by omega⟩))
  have h12 := p12_low hs hc (b := x12) (c := x21) (by omega) (by omega) (by omega) (by omega) hl2
  -- thread 2 catches up to `Y - 3`
  by_cases L3 : x21 = x20 ∧ Y n k - 3 ≤ x12
  · apply go21 L3.1 (by omega)
    by_cases hb : x12 ≤ Y n k - 2
    · exact open12_band (by omega)
    · exact open12_lag hk (by omega) (by omega) (by omega) (by omega)
  have p1 : x02 = x01 + 1 := by omega
  -- thread 0 in plane 01, within the band
  by_cases o : 12 * (w : ℤ) - 1 ≤ x01 - x10 ∧ x01 - x10 ≤ 12 * (w : ℤ)
  · exact go01 p1 (open01_band hwn (by omega) (by omega) (by omega))
  -- thread 1 at the top of the band
  by_cases o1 : x01 - x10 = 12 * (w : ℤ) + 1
  · by_cases p2 : x10 = x12
    · exact go10 p2 (by omega) (open01_band hwn (by omega) (by omega) (by omega))
    · apply go12 (by omega)
      by_cases hb : x12 = x21
      · exact open12_band (by omega)
      · exact open12_lag hk (by omega) (by omega) (by omega) (by omega)
  -- the over-run at `x01 = Y + 12 w + 3`: thread 0 along row 01
  have hr : x10 = Y n k + 1 ∧ x01 = Y n k + 12 * (w : ℤ) + 3 := by
    unfold D01 at h1
    omega
  have hcell := cell01_of_open hl1 (by omega) (by omega) (by omega) (by omega)
  obtain ⟨hU, hV⟩ : 12 * (U es k : ℤ) ≤ 12 * (w : ℤ) + 2 ∧
      12 * (w : ℤ) + 1 ≤ 12 * (V es k : ℤ) := by
    rcases cell01_near n es hk (by omega) (by omega) (by omega) hcell with
      ⟨w2, -, -, h⟩ | ⟨-, h, h5⟩ | ⟨w2, -, -, -, -, h5⟩
    · omega
    · omega
    · omega
  exact go01 p1 (open01_row hk hr.1 (by omega) (by omega))

/-- A state on the detour column can step. -/
theorem live_col (hs : Sorted n es) (hc : Ctx n es k w) (h1 : D01 n k w x01 x10)
    (hC : x02 = Y n k + 12 * (w : ℤ) + 5 ∧ Y n k - 3 ≤ x20 ∧ x20 ≤ Y n k + 4 ∧
      (x21 ≤ Y n k - 3 ∨ Y n k + 2 ≤ x12))
    (hw1 : x01 ≤ x02) (hw2 : x02 ≤ x01 + 1) (hw3 : x12 ≤ x10) (hw4 : x10 ≤ x12 + 1)
    (hw5 : x20 ≤ x21) (hw6 : x21 ≤ x20 + 1) (hl1 : Open01 n es sh x01 x10)
    (hl2 : Open12 n es x12 x21) : ∃ t, MStep n es sh ⟨x02, x01, x10, x12, x21, x20⟩ t := by
  have hc0 := hc
  obtain ⟨hk, hwn, hu, hY, hG, hS, hH, h0, hR0, hR1, hR2⟩ := hc0
  obtain ⟨hC1, hC2, hC3, hC4⟩ := hC
  have hb10 : Y n k + 1 ≤ x10 ∧ x10 ≤ Y n k + 6 := by
    unfold D01 at h1
    omega
  -- thread 2 up the column
  by_cases p3 : x21 = x20 + 1
  · exact go20 p3 (open02_detour hk hwn hu (Or.inr ⟨hC1, by omega, by omega⟩))
  have p3e : x21 = x20 := by omega
  have h12 := p12_col hs hc (b := x12) (c := x21) (by omega) (by omega) (by omega) (by omega)
    (by omega) hl2
  -- thread 2 up in plane 12
  by_cases m2 : x12 - x21 = 1 ∨ x12 - x21 = 2 ∨ (3 ≤ x12 - x21 ∧ Y n k + 2 ≤ x12)
  · apply go21 p3e (by omega)
    rcases m2 with m | m | m
    · exact open12_band (by omega)
    · exact open12_band (by omega)
    · exact open12_lag hk (by omega) (by omega) (by omega) (by omega)
  -- thread 1 in plane 12
  by_cases p2 : x10 = x12 + 1
  · apply go12 p2
    by_cases hx : x12 = x21
    · exact open12_band (by omega)
    · exact open12_lag hk (by omega) (by omega) (by omega) (by omega)
  have p2e : x10 = x12 := by omega
  have hcell := cell01_of_open hl1 (by omega) (by omega) (by omega) (by omega)
  have hnear := cell01_near n es hk (by omega) (by omega) (by omega) hcell
  clear hcell
  by_cases hx : x12 = x21
  · -- thread 2 level with thread 1
    unfold D01 at h1
    by_cases o1 : x01 - x10 = 12 * (w : ℤ) + 1
    · clear hnear
      exact go10 p2e (by omega) (open01_band hwn (by omega) (by omega) (by omega))
    by_cases o0 : x01 - x10 = 12 * (w : ℤ)
    · clear hnear
      exact go01 (by omega) (open01_band hwn (by omega) (by omega) (by omega))
    have hbump : x01 = Y n k + 12 * (w : ℤ) + 5 ∧ (x10 = Y n k + 2 ∨ x10 = Y n k + 3) := by
      rcases hnear with ⟨w2, -, -, h⟩ | ⟨h, -, -⟩ | ⟨w2, -, -, -, h, h5⟩ <;> omega
    rcases hbump.2 with hb | hb
    · obtain ⟨hU, hV⟩ : U es k < w ∧ w < V es k := by
        rcases hnear with ⟨w2, -, -, h⟩ | ⟨h, -, -⟩ | ⟨w2, -, h3, h4, h, h5⟩
        · omega
        · omega
        · obtain rfl : w2 = w := by omega
          exact ⟨h3, h4⟩
      clear hnear
      exact go10 p2e (by omega) (open01_bump hk hwn hU hV (by omega) (by omega))
    · clear hnear
      exact go10 p2e (by omega) (open01_band hwn (by omega) (by omega) (by omega))
  · -- thread 2 at `Y - 3` below thread 1 on `Y + 1`, thread 0 on row 01
    unfold D01 at h1
    have hr : x10 = Y n k + 1 ∧ Y n k + 12 * (w : ℤ) + 4 ≤ x01 := by
      clear hnear
      omega
    obtain ⟨hU, hV⟩ : 12 * (U es k : ℤ) ≤ x01 - Y n k - 1 ∧
        x01 ≤ Y n k + 2 + 12 * (V es k : ℤ) := by
      rcases hnear with ⟨w2, -, -, h⟩ | ⟨-, h, h5⟩ | ⟨w2, -, -, -, -, h5⟩
      · omega
      · omega
      · omega
    clear hnear
    by_cases a5 : x01 = Y n k + 12 * (w : ℤ) + 5
    · exact go10 p2e (by omega)
        (open01_bump hk hwn (by omega) (by omega) (by omega) (by omega))
    · exact go01 (by omega) (open01_row hk hr.1 (by omega) (by omega))

end Live

end Detour

end Minerva.Process.Deadlock.EntrySelection

/-- info: 'Minerva.Process.Deadlock.EntrySelection.Detour.live_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.Detour.live_row

/-- info: 'Minerva.Process.Deadlock.EntrySelection.Detour.live_col' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.Detour.live_col
