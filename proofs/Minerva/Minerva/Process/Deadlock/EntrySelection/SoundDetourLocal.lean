import Minerva.Process.Deadlock.EntrySelection.InvBasic

/-!
# Entry selection: cells near the entry of a slot

Helpers of `SoundDetour`. Near the entry round `Y k` of slot `k` the only slot cells of each
plane are cells of slot `k`, since entries are a period apart and turn rounds lie at least `13`
rounds after their entry.

## What the module owns

In `Detour`: `Z_far` (no turn round near an entry), `cell01_near`, `cell12_near`, `cell02_near`
(the shapes of the cells of each plane there) and `blocked_of` (a band of plane 02 there is cut
unless it is the source of slot `k`).
-/

namespace Minerva.Process.Deadlock.EntrySelection

variable (n : ℕ) (es : List (ℕ × ℕ)) {sh : Bool}

namespace Detour

/-! ## Turn rounds -/

/-- No turn round lies near the entry of a slot. -/
private theorem Z_far (hs : Sorted n es) {k j : ℕ} (hj : j < es.length) :
    Z n es j + 3 < Y n k - 4 ∨ Y n k + 12 < Z n es j := by
  have hz := Z_bounds n es hs hj
  have := span_nonneg n
  have := period_eq n
  rcases lt_trichotomy j k with h | rfl | h
  · have := Y_sep n h
    omega
  · omega
  · have := Y_sep n h
    omega

/-! ## Localisation -/

/-- Plane 01 near the entry of slot `k`: a band cell, row 01 of slot `k`, or a bump cell of
slot `k`. -/
theorem cell01_near {k : ℕ} (hk : k < es.length) {a b : ℤ}
    (hb1 : Y n k - 8 ≤ b) (hb2 : b ≤ Y n k + 8) (ha : a < horizon n es + span n + 1)
    (h : Cell01 n es sh a b) :
    (∃ w : ℕ, w < n ∧ (w = 0 ∨ 10 ≤ b) ∧ (a - b = 12 * (w : ℤ) ∨ a - b = 12 * (w : ℤ) + 1)) ∨
      (b = Y n k + 1 ∧ Y n k + 1 + 12 * (U es k : ℤ) ≤ a ∧ a ≤ Y n k + 2 + 12 * (V es k : ℤ)) ∨
      ∃ w : ℕ, w < n ∧ U es k < w ∧ w < V es k ∧ a = Y n k + 12 * (w : ℤ) + 5 ∧
        (b = Y n k + 2 ∨ b = Y n k + 3) := by
  have := span_nonneg n
  have := period_eq n
  have := Y_ge n k
  rcases h with ⟨w, hw, h0, ⟨-, h⟩ | ⟨⟨-, h⟩, -⟩⟩ | ⟨j, hj, hb, h1, h2⟩ | h |
      ⟨j, hj, w, hw, h1, h2, h3, h4⟩
  · exact Or.inl ⟨w, hw, h0, h⟩
  · omega
  · obtain rfl : j = k := slot_eq n (by omega) (by omega)
    exact Or.inr (Or.inl ⟨hb, h1, h2⟩)
  · unfold Fun01 at h
    omega
  · obtain rfl : j = k := slot_eq n (by omega) (by omega)
    exact Or.inr (Or.inr ⟨w, hw, h1, h2, h3, h4⟩)

/-- Plane 12 near the entry of slot `k`: a band cell, row 12 of slot `k` (where `c ≥ Y`), or a
lag cell of slot `k`. -/
theorem cell12_near (hs : Sorted n es) {k : ℕ} (hk : k < es.length) {b c : ℤ}
    (hc1 : Y n k - 4 ≤ c) (hc2 : c ≤ Y n k + 5) (h : Cell12 n es b c) :
    Band12 b c ∨ (b = Y n k ∧ Y n k ≤ c) ∨
      (b ≤ Y n k + 5 ∧ 2 ≤ b - c ∧ (Y n k + 1 < b ∨ c ≤ Y n k - 3)) := by
  have := span_nonneg n
  have := period_eq n
  have := Y_ge n k
  rcases h with h | ⟨j, hj, hb, h1, h2⟩ | ⟨j, hj, hc, -, -⟩ | h | ⟨j, hj, h1, h2, h3, h4⟩
  · exact Or.inl h
  · have hz := Z_bounds n es hs hj
    obtain rfl : j = k := slot_eq n (by omega) (by omega)
    exact Or.inr (Or.inl ⟨hb, h1⟩)
  · have := Z_far n es hs (k := k) hj
    omega
  · unfold Fun12 at h
    omega
  · obtain rfl : j = k := slot_eq n (by omega) (by omega)
    exact Or.inr (Or.inr ⟨h2, h3, h4⟩)

/-- Plane 02 near the entry of slot `k`: a band cell, or a detour cell of slot `k`. -/
theorem cell02_near (hs : Sorted n es) {k : ℕ} (hk : k < es.length) {a c : ℤ}
    (hc1 : Y n k - 4 ≤ c) (hc2 : c ≤ Y n k + 5) (ha : 6 < a) (h : Cell02 n es a c) :
    (∃ w : ℕ, w < n ∧ (a - c = 12 * (w : ℤ) ∨ a - c = 12 * (w : ℤ) + 1) ∧ ¬Blocked02 n es w a c) ∨
      ∃ w : ℕ, w < n ∧ U es k ≠ w ∧
      ((c = Y n k - 4 ∧ Y n k - 4 + 12 * (w : ℤ) ≤ a ∧ a ≤ Y n k + 12 * (w : ℤ) + 5) ∨
        (a = Y n k + 12 * (w : ℤ) + 5 ∧ Y n k - 4 ≤ c ∧ c ≤ Y n k + 5)) := by
  have := span_nonneg n
  have := period_eq n
  rcases h with ⟨w, hw, -, hoff, hnb⟩ | ⟨j, hj, hc, -, -⟩ | h | ⟨j, hj, w, hw, hu, h⟩ |
      ⟨j, hj, w, -, -, -, -, h1, h2⟩
  · exact Or.inl ⟨w, hw, hoff, hnb⟩
  · have := Z_far n es hs (k := k) hj
    omega
  · unfold Fun02 at h
    omega
  · have hc : Y n j - 4 ≤ c ∧ c ≤ Y n j + 5 := by
      rcases h with ⟨h1, -⟩ | ⟨-, h1, h2⟩ <;> omega
    obtain rfl : j = k := slot_eq n (by omega) (by omega)
    exact Or.inr ⟨w, hw, hu, h⟩
  · have := Z_far n es hs (k := k) hj
    omega

/-- A band cell of plane 02 near the entry of slot `k` is cut when `w` is not the source. -/
theorem blocked_of {k : ℕ} (hk : k < es.length) {w : ℕ} (hu : U es k ≠ w) {a c : ℤ}
    (h1 : Y n k - 3 ≤ c) (h2 : a ≤ Y n k + 12 * (w : ℤ) + 4) (h3 : Y n k - 4 + 12 * (w : ℤ) ≤ a) :
    Blocked02 n es w a c :=
  ⟨k, hk, hu, h1, h2, h3⟩

end Detour

end Minerva.Process.Deadlock.EntrySelection

/-- info: 'Minerva.Process.Deadlock.EntrySelection.Detour.cell01_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.Detour.cell01_near

/-- info: 'Minerva.Process.Deadlock.EntrySelection.Detour.cell12_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.Detour.cell12_near

/-- info: 'Minerva.Process.Deadlock.EntrySelection.Detour.cell02_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.Detour.cell02_near

/-- info: 'Minerva.Process.Deadlock.EntrySelection.Detour.blocked_of' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.Detour.blocked_of
