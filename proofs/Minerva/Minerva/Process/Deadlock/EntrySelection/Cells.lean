import Minerva.Process.Deadlock.EntrySelection.Slots

/-!
# Entry selection: open cells by shape

The cells of the three planes are disjunctions of named shapes (`Machine`). This module owns the
two directions used by every family: away from the free lines an open cell is a cell, and each
shape, given its witnesses, is an open cell.

## What the module owns

* `cell01_of_open`, `cell12_of_open`, `cell02_of_open`: with both counters strictly between zero
  and their last values, an open cell is a cell.
* Plane 01: `open01_off` (band cells off the shifted part), `open01_band` (off the last band or
  before the shift round, for either flag `sh`), `open01_shift`, `open01_row`, `open01_bump`.
* Plane 12: `open12_band`, `open12_row`, `open12_col`, `open12_lag`.
* Plane 02: `open02_band`, `open02_row`, `open02_detour`, `open02_ladder`.

Leads are written `12 * w`; the definitions write `g * w`.
-/

namespace Minerva.Process.Deadlock.EntrySelection

variable {n : ℕ} {es : List (ℕ × ℕ)} {sh : Bool}

/-! ## Away from the free lines -/

theorem cell01_of_open {a b : ℤ} (h : Open01 n es sh a b) (h1 : 0 < a) (h2 : 0 < b)
    (h3 : a < R0 n es) (h4 : b < R1 n es) : Cell01 n es sh a b := by
  rcases h with h | h | h | h | h
  all_goals first | exact h | omega

theorem cell12_of_open {b c : ℤ} (h : Open12 n es b c) (h1 : 0 < b) (h2 : 0 < c)
    (h3 : b < R1 n es) (h4 : c < R2 n es) : Cell12 n es b c := by
  rcases h with h | h | h | h | h
  all_goals first | exact h | omega

theorem cell02_of_open {a c : ℤ} (h : Open02 n es a c) (h1 : 0 < a) (h2 : 0 < c)
    (h3 : a < R0 n es) (h4 : c < R2 n es) : Cell02 n es a c := by
  rcases h with h | h | h | h | h
  all_goals first | exact h | omega

/-! ## Plane 01 -/

/-- Band `w` of plane 01, off its shifted part. -/
theorem open01_off {w : ℕ} (hw : w < n) {a b : ℤ} (h0 : w = 0 ∨ 10 ≤ b)
    (hsh : ¬Shifted n es sh w a)
    (h : a - b = 12 * (w : ℤ) ∨ a - b = 12 * (w : ℤ) + 1) : Open01 n es sh a b :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨w, hw, h0, Or.inl ⟨hsh, by simpa only [g_eq]⟩⟩))))

/-- Band `w` of plane 01, off the last band or before the shift round, in either table. -/
theorem open01_band {w : ℕ} (hw : w < n) {a b : ℤ} (h0 : w = 0 ∨ 10 ≤ b)
    (hsh : ¬(w + 1 = n ∧ horizon n es + span n + 1 ≤ a))
    (h : a - b = 12 * (w : ℤ) ∨ a - b = 12 * (w : ℤ) + 1) : Open01 n es sh a b :=
  open01_off hw h0 (fun h => hsh h.2) h

/-- The shifted part of the last band of plane 01. -/
theorem open01_shift {w : ℕ} (hw : w < n) {a b : ℤ} (h0 : w = 0 ∨ 10 ≤ b)
    (hsh : Shifted n es sh w a)
    (h : a - b = 12 * (w : ℤ) + 1 ∨ a - b = 12 * (w : ℤ) + 2) : Open01 n es sh a b :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨w, hw, h0, Or.inr ⟨hsh, by simpa only [g_eq]⟩⟩))))

/-- Row 01 of slot `k`. -/
theorem open01_row {k : ℕ} (hk : k < es.length) {a b : ℤ} (hb : b = Y n k + 1)
    (h1 : Y n k + 1 + 12 * (U es k : ℤ) ≤ a) (h2 : a ≤ Y n k + 2 + 12 * (V es k : ℤ)) :
    Open01 n es sh a b :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, hk, hb, h1, h2⟩)))))

/-- The bump of slot `k` at band `w`. -/
theorem open01_bump {k : ℕ} (hk : k < es.length) {w : ℕ} (hw : w < n) (h1 : U es k < w)
    (h2 : w < V es k) {a b : ℤ} (ha : a = Y n k + 12 * (w : ℤ) + 5)
    (hb : b = Y n k + 2 ∨ b = Y n k + 3) : Open01 n es sh a b :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨k, hk, w, hw, h1, h2, ha, hb⟩))))))

/-! ## Plane 12 -/

/-- The band of plane 12. -/
theorem open12_band {b c : ℤ} (h : b - c = 0 ∨ b - c = 1) : Open12 n es b c :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))

/-- Row 12 of slot `k`. -/
theorem open12_row {k : ℕ} (hk : k < es.length) {b c : ℤ} (hb : b = Y n k) (h1 : Y n k ≤ c)
    (h2 : c ≤ Z n es k) : Open12 n es b c :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, hk, hb, h1, h2⟩)))))

/-- Column 12 of slot `k`. -/
theorem open12_col {k : ℕ} (hk : k < es.length) {b c : ℤ} (hc : c = Z n es k) (h1 : Y n k ≤ b)
    (h2 : b ≤ Z n es k + 1) : Open12 n es b c :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, hk, hc, h1, h2⟩))))))

/-- The lag cells of slot `k`. -/
theorem open12_lag {k : ℕ} (hk : k < es.length) {b c : ℤ} (h1 : Y n k - 4 ≤ c)
    (h2 : b ≤ Y n k + 5) (h3 : 2 ≤ b - c) (h4 : Y n k + 1 < b ∨ c ≤ Y n k - 3) :
    Open12 n es b c :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨k, hk, h1, h2, h3, h4⟩)))))))

/-! ## Plane 02 -/

/-- Band `w` of plane 02 where no slot cuts it. -/
theorem open02_band {w : ℕ} (hw : w < n) {a c : ℤ} (h0 : w = 0 ∨ 10 ≤ c)
    (h : a - c = 12 * (w : ℤ) ∨ a - c = 12 * (w : ℤ) + 1) (hb : ¬Blocked02 n es w a c) :
    Open02 n es a c :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨w, hw, h0, by simpa only [g_eq], hb⟩))))

/-- Row 02 of slot `k`. -/
theorem open02_row {k : ℕ} (hk : k < es.length) {a c : ℤ} (hc : c = Z n es k)
    (h1 : Z n es k + 12 * (U es k : ℤ) + 1 ≤ a) (h2 : a ≤ Z n es k + 12 * (V es k : ℤ) + 1) :
    Open02 n es a c :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, hk, hc, h1, h2⟩)))))

/-- The detour row and column of slot `k` at a band `w` other than its source. -/
theorem open02_detour {k : ℕ} (hk : k < es.length) {w : ℕ} (hw : w < n) (hu : U es k ≠ w)
    {a c : ℤ}
    (h : (c = Y n k - 4 ∧ Y n k - 4 + 12 * (w : ℤ) ≤ a ∧ a ≤ Y n k + 12 * (w : ℤ) + 5) ∨
      (a = Y n k + 12 * (w : ℤ) + 5 ∧ Y n k - 4 ≤ c ∧ c ≤ Y n k + 5)) : Open02 n es a c :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, hk, w, hw, hu, h⟩)))))))

/-- The ladder of slot `k` at a band `w` with `U k ≤ w < V k`. -/
theorem open02_ladder {k : ℕ} (hk : k < es.length) {w : ℕ} (hw : w < n) (h1 : U es k ≤ w)
    (h2 : w < V es k) {a c : ℤ} (ha : a = Z n es k + 12 * (w : ℤ) + 5)
    (hc1 : Z n es k + 1 ≤ c) (hc2 : c ≤ Z n es k + 3) : Open02 n es a c :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    ⟨k, hk, w, hw, h1, h2, ha, hc1, hc2⟩)))))))

end Minerva.Process.Deadlock.EntrySelection

/-- info: 'Minerva.Process.Deadlock.EntrySelection.cell01_of_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.cell01_of_open

/-- info: 'Minerva.Process.Deadlock.EntrySelection.cell12_of_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.cell12_of_open

/-- info: 'Minerva.Process.Deadlock.EntrySelection.cell02_of_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.cell02_of_open

/-- info: 'Minerva.Process.Deadlock.EntrySelection.open01_off' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.open01_off

/-- info: 'Minerva.Process.Deadlock.EntrySelection.open01_band' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.open01_band

/-- info: 'Minerva.Process.Deadlock.EntrySelection.open01_shift' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.open01_shift

/-- info: 'Minerva.Process.Deadlock.EntrySelection.open01_row' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.open01_row

/-- info: 'Minerva.Process.Deadlock.EntrySelection.open01_bump' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.open01_bump

/-- info: 'Minerva.Process.Deadlock.EntrySelection.open12_band' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.open12_band

/-- info: 'Minerva.Process.Deadlock.EntrySelection.open12_row' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.open12_row

/-- info: 'Minerva.Process.Deadlock.EntrySelection.open12_col' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.open12_col

/-- info: 'Minerva.Process.Deadlock.EntrySelection.open12_lag' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.open12_lag

/-- info: 'Minerva.Process.Deadlock.EntrySelection.open02_band' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.open02_band

/-- info: 'Minerva.Process.Deadlock.EntrySelection.open02_row' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.open02_row

/-- info: 'Minerva.Process.Deadlock.EntrySelection.open02_detour' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.open02_detour

/-- info: 'Minerva.Process.Deadlock.EntrySelection.open02_ladder' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.open02_ladder
