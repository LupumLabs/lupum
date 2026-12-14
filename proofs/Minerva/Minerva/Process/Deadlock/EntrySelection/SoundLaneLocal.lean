import Minerva.Process.Deadlock.EntrySelection.InvBasic

/-!
# Entry selection: cells near a band offset

Helpers of `SoundLane`. In a `lane` state the three leads lie within one of band `w`; a step that
pushes a lead one further meets only a few shapes of cell.

## What the module owns

In `Lane`: `tok_before`, `tok_round` (where tokens can be), `shift_edge` (where the shifted part
starts), and `p01_lo`, `p01_hi`, `p12_neg`, `p02_lo`, `p02_blk`, `p02_hi`, `p02_entry` (the open
cells of each plane just below or above a band offset).
-/

namespace Minerva.Process.Deadlock.EntrySelection

variable (n : ℕ) (es : List (ℕ × ℕ)) {sh : Bool}

attribute [local irreducible] g span period horizon Y Z R0 R1 R2

namespace Lane

/-! ## Tokens -/

/-- After the turn of slot `k`, a token other than its target was there before. -/
theorem tok_before (hs : Sorted n es) {k w : ℕ} (hk : k < es.length) (ht : Tok es (k + 1) w)
    (hw : w ≠ V es k) : Tok es k w := by
  rcases (tok_succ n es hs hk w).1 ht with h | ⟨-, h⟩
  · exact h
  · exact absurd h hw

/-- A token other than `0` needs a passed slot, so the round is past the first turn. -/
theorem tok_round (hs : Sorted n es) {c : ℤ} {j w : ℕ} (hp : Passed n es c j)
    (hj : j ≤ es.length) (ht : Tok es j w) : w = 0 ∨ 27 ≤ c := by
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · exact Or.inl ((tok_zero es w).1 ht)
  · right
    have h := hp.1 0 hj0
    obtain ⟨h14, -, hZ, hUV, -⟩ := slot_facts n es hs (show 0 < es.length by omega)
    rw [Y_zero] at hZ
    omega

/-! ## The shifted part -/

/-- The shifted part starts at `a = horizon + span + 1`: a step into it starts from
`a = horizon + span` on the last band. -/
theorem shift_edge {w : ℕ} {a : ℤ} (h1 : Shifted n es sh w (a + 1)) (h0 : ¬Shifted n es sh w a) :
    w + 1 = n ∧ a = horizon n es + span n := by
  obtain ⟨hs, hw, ha⟩ := h1
  refine ⟨hw, ?_⟩
  by_contra hne
  exact h0 ⟨hs, hw, by omega⟩

/-! ## Open cells near a band offset -/

/-- An open cell of plane 01 one or two below band `w` is a fun cell or lies on the row of a
slot `k` with `U k < w ≤ V k`, at `b = Y k + 1`. -/
theorem p01_lo (hn : 2 ≤ n) {w : ℕ} (hw : w < n) {a b : ℤ} (ho : Open01 n es sh a b)
    (hoff : a - b = 12 * (w : ℤ) - 1 ∨ a - b = 12 * (w : ℤ) - 2) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hbR : b < R1 n es) :
    Fun01 a b ∨ ∃ k, k < es.length ∧ b = Y n k + 1 ∧ U es k < w ∧ w ≤ V es k := by
  obtain ⟨hsp, -, -, hR0, hR1, -⟩ := nums n es (by omega)
  unfold Open01 Cell01 at ho
  rcases ho with h | h | h | h | ⟨w', hw', -, h⟩ | ⟨k, hk, h1, h2, h3⟩ | h |
      ⟨k, hk, w', hw', -, -, h1, h2⟩
  · omega
  · omega
  · omega
  · omega
  · simp only [g_eq] at h; omega
  · simp only [g_eq] at h2 h3
    exact Or.inr ⟨k, hk, h1, by omega, by omega⟩
  · exact Or.inl h
  · simp only [g_eq] at h1; omega

/-- An open cell of plane 01 two above band `w`: the shifted last band, or the row or the bump of
a slot, at `b = Y k + 1` or `b = Y k + 3`. -/
theorem p01_hi (hn : 2 ≤ n) {w : ℕ} (hw : w < n) {a b : ℤ} (ho : Open01 n es sh a b)
    (hoff : a - b = 12 * (w : ℤ) + 2) (hb : 1 ≤ b) (hbR : b < R1 n es) :
    Shifted n es sh w a ∨ ∃ k, k < es.length ∧ (b = Y n k + 1 ∨ b = Y n k + 3) := by
  obtain ⟨hsp, -, -, hR0, hR1, -⟩ := nums n es (by omega)
  unfold Open01 Cell01 Fun01 at ho
  rcases ho with h | h | h | h | ⟨w', hw', -, h⟩ | ⟨k, hk, h1, -, -⟩ | h |
      ⟨k, hk, w', hw', -, -, h1, h2⟩
  · omega
  · omega
  · omega
  · omega
  · rcases h with ⟨-, h⟩ | ⟨hsh, h⟩
    · simp only [g_eq] at h; omega
    · simp only [g_eq] at h
      obtain rfl : w' = w := by omega
      exact Or.inl hsh
  · exact Or.inr ⟨k, hk, Or.inl h1⟩
  · omega
  · simp only [g_eq] at h1
    exact Or.inr ⟨k, hk, Or.inr (by omega)⟩

/-- An open cell of plane 12 below the band is a fun cell, or lies on the row or the column of
a slot. -/
theorem p12_neg {b c : ℤ} (ho : Open12 n es b c) (hoff : b < c) (hb : 1 ≤ b)
    (hcR : c < R2 n es) :
    Fun12 b c ∨ (∃ k, k < es.length ∧ b = Y n k ∧ c ≤ Z n es k) ∨
      ∃ k, k < es.length ∧ c = Z n es k ∧ Y n k ≤ b := by
  have h1 := R1_eq n es
  have h2 := R2_eq n es
  unfold Open12 Cell12 Band12 Lag12 at ho
  rcases ho with h | h | h | h | h | ⟨k, hk, h1, -, h3⟩ | ⟨k, hk, h1, h2, -⟩ | h |
      ⟨k, hk, -, -, h, -⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact Or.inr (Or.inl ⟨k, hk, h1, h3⟩)
  · exact Or.inr (Or.inr ⟨k, hk, h1, h2⟩)
  · exact Or.inl h
  · omega

/-- An open cell of plane 02 one or two below band `w` lies on the row of a slot `k` with
`U k < w ≤ V k`. -/
theorem p02_lo (hn : 2 ≤ n) {w : ℕ} (hw : w < n) {a c : ℤ} (ho : Open02 n es a c)
    (hoff : a - c = 12 * (w : ℤ) - 1 ∨ a - c = 12 * (w : ℤ) - 2) (ha : 1 ≤ a) (hc : 1 ≤ c)
    (hcR : c < R2 n es) : ∃ k, k < es.length ∧ c = Z n es k ∧ U es k < w ∧ w ≤ V es k := by
  obtain ⟨hsp, -, -, hR0, -, hR2⟩ := nums n es (by omega)
  unfold Open02 Cell02 Fun02 at ho
  rcases ho with h | h | h | h | ⟨w', hw', -, h, -⟩ | ⟨k, hk, h1, h2, h3⟩ | h |
      ⟨k, hk, w', hw', -, h⟩ | ⟨k, hk, w', hw', -, -, h1, h2, h3⟩
  · omega
  · omega
  · omega
  · omega
  · simp only [g_eq] at h; omega
  · simp only [g_eq] at h2 h3
    exact ⟨k, hk, h1, by omega, by omega⟩
  · omega
  · simp only [g_eq] at h; omega
  · simp only [g_eq] at h1; omega

/-- A cell of plane 02 within one of band `w`, where band `w` is blocked, is not open. -/
theorem p02_blk (hn : 2 ≤ n) (hs : Sorted n es) {w : ℕ} (hw : w < n) {a c : ℤ}
    (ho : Open02 n es a c) (h1 : 12 * (w : ℤ) - 1 ≤ a - c) (h2 : a - c ≤ 12 * (w : ℤ) + 1)
    (hb : Blocked02 n es w a c) : False := by
  obtain ⟨k, hk, hu, hb1, hb2, hb3⟩ := hb
  simp only [g_eq] at hb2 hb3
  obtain ⟨hsp, hper, -, hR0, -, hR2⟩ := nums n es (by omega)
  obtain ⟨hY, hYl, hZ, hUV, hV⟩ := slot_facts n es hs hk
  unfold Open02 Cell02 Fun02 at ho
  rcases ho with h | h | h | h | ⟨w', hw', -, h, hnb⟩ | ⟨k', hk', h3, -, -⟩ | h |
      ⟨k', hk', w', hw', -, h⟩ | ⟨k', hk', w', hw', -, -, -, h3, h4⟩
  · omega
  · omega
  · omega
  · omega
  · simp only [g_eq] at h
    obtain rfl : w' = w := by omega
    exact hnb ⟨k, hk, hu, hb1, by simp only [g_eq]; omega, by simp only [g_eq]; omega⟩
  · obtain ⟨-, -, hZ', hUV', hV'⟩ := slot_facts n es hs hk'
    rcases slot_cmp n k k' with rfl | h | h <;> omega
  · omega
  · simp only [g_eq] at h
    rcases slot_cmp n k k' with rfl | h' | h' <;> omega
  · obtain ⟨-, -, hZ', hUV', hV'⟩ := slot_facts n es hs hk'
    rcases slot_cmp n k k' with rfl | h | h <;> omega

/-- An open cell of plane 02 two above band `w`: fun, the row of a slot with `U ≤ w < V`, the
detour row or the top of the detour column of a slot with `U ≠ w`, the top of a ladder. -/
theorem p02_hi (hn : 2 ≤ n) {w : ℕ} (hw : w < n) {a c : ℤ} (ho : Open02 n es a c)
    (hoff : a - c = 12 * (w : ℤ) + 2) (hc : 1 ≤ c) (hcR : c < R2 n es) :
    Fun02 a c ∨ (∃ k, k < es.length ∧ c = Z n es k ∧ U es k ≤ w ∧ w < V es k) ∨
      (∃ k, k < es.length ∧ U es k ≠ w ∧ c = Y n k - 4) ∨
      (∃ k, k < es.length ∧ U es k ≠ w ∧ a = Y n k + 12 * (w : ℤ) + 5 ∧ c = Y n k + 3) ∨
      ∃ k, k < es.length ∧ U es k ≤ w ∧ w < V es k ∧ a = Z n es k + 12 * (w : ℤ) + 5 ∧
        c = Z n es k + 3 := by
  obtain ⟨hsp, -, -, hR0, -, hR2⟩ := nums n es (by omega)
  unfold Open02 Cell02 at ho
  rcases ho with h | h | h | h | ⟨w', hw', -, h, -⟩ | ⟨k, hk, h1, h2, h3⟩ | h |
      ⟨k, hk, w', hw', hu, h⟩ | ⟨k, hk, w', hw', h1, h2, h3, h4, h5⟩
  · omega
  · omega
  · omega
  · omega
  · simp only [g_eq] at h; omega
  · simp only [g_eq] at h2 h3
    exact Or.inr (Or.inl ⟨k, hk, h1, by omega, by omega⟩)
  · exact Or.inl h
  · simp only [g_eq] at h
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · obtain rfl : w' = w := by omega
      exact Or.inr (Or.inr (Or.inl ⟨k, hk, hu, h1⟩))
    · obtain rfl : w' = w := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k, hk, hu, h1, by omega⟩)))
  · simp only [g_eq] at h3
    obtain rfl : w' = w := by omega
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k, hk, h1, h2, h3, by omega⟩)))

/-- One round after the entry of slot `k`, an open cell of plane 02 within one of band `w` is
the band cell of `w = U k`. -/
theorem p02_entry (hn : 2 ≤ n) (hs : Sorted n es) {w k : ℕ} (hw : w < n)
    (hk : k < es.length) {a c : ℤ} (ho : Open02 n es a c) (hc : c = Y n k + 1)
    (h1 : 12 * (w : ℤ) - 1 ≤ a - c) (h2 : a - c ≤ 12 * (w : ℤ) + 1) :
    U es k = w ∧ 12 * (w : ℤ) ≤ a - c := by
  obtain ⟨hsp, hper, -, hR0, -, hR2⟩ := nums n es (by omega)
  obtain ⟨hY, hYl, hZ, hUV, hV⟩ := slot_facts n es hs hk
  have hU : U es k = w := by
    by_contra hne
    exact p02_blk n es hn hs hw ho h1 h2
      ⟨k, hk, hne, by omega, by simp only [g_eq]; omega, by simp only [g_eq]; omega⟩
  refine ⟨hU, ?_⟩
  by_contra hlt
  obtain ⟨k', hk', hc', -, -⟩ := p02_lo n es hn hw ho (by omega) (by omega) (by omega)
    (by omega)
  obtain ⟨-, -, hZ', hUV', hV'⟩ := slot_facts n es hs hk'
  rcases slot_cmp n k k' with rfl | h | h <;> omega

end Lane

end Minerva.Process.Deadlock.EntrySelection

/-- info: 'Minerva.Process.Deadlock.EntrySelection.Lane.tok_before' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.Lane.tok_before

/-- info: 'Minerva.Process.Deadlock.EntrySelection.Lane.tok_round' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.Lane.tok_round

/-- info: 'Minerva.Process.Deadlock.EntrySelection.Lane.shift_edge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.Lane.shift_edge

/-- info: 'Minerva.Process.Deadlock.EntrySelection.Lane.p01_lo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.Lane.p01_lo

/-- info: 'Minerva.Process.Deadlock.EntrySelection.Lane.p01_hi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.Lane.p01_hi

/-- info: 'Minerva.Process.Deadlock.EntrySelection.Lane.p12_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.Lane.p12_neg

/-- info: 'Minerva.Process.Deadlock.EntrySelection.Lane.p02_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.Lane.p02_lo

/-- info: 'Minerva.Process.Deadlock.EntrySelection.Lane.p02_blk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.Lane.p02_blk

/-- info: 'Minerva.Process.Deadlock.EntrySelection.Lane.p02_hi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.Lane.p02_hi

/-- info: 'Minerva.Process.Deadlock.EntrySelection.Lane.p02_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.Lane.p02_entry
