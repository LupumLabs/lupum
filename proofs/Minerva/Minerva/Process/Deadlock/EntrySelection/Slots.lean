import Minerva.Process.Deadlock.EntrySelection.Graph

/-!
# Entry selection: arithmetic of slots

Slot `k` enters at round `Y k = 14 + k * period` and turns at round `Z k`; band `w` leads by
`12 w`. This module owns the facts about these numbers that do not count passed slots.

## What the module owns

* `g_eq`, `period_eq`, `span_def`, `Z_eq`, `R0_eq`, `R1_eq`, `R2_eq`: the definitions as
  equations, for rewriting before `omega`.
* `span_nonneg`, `span_eq`, `le_span`, `Y_zero`, `Y_succ`, `Y_ge`, `Y_sep`, `horizon_eq`,
  `horizon_ge`, `Y_le_horizon`, `Z_bounds`, `Z_lt`: bounds on spans, entry and turn rounds.
* `slot_cmp`, `slot_eq`: two slots are equal or a period apart; entries less than a period apart
  belong to one slot.
* `nums`, `slot_facts`: the linear facts of the table and of one slot, as one conjunction each.
* `tok_pos`: a token other than node `0` comes after the first slot.

## Proof

Linear arithmetic once the definitions are unfolded; `Y_sep` multiplies `k + 1 ≤ k'` by the
period.
-/

namespace Minerva.Process.Deadlock.EntrySelection

variable (n : ℕ) (es : List (ℕ × ℕ))

/-! ## Definitions as equations -/

theorem g_eq : g = 12 := rfl

theorem period_eq : period n = 2 * span n + 12 := rfl

theorem span_def : span n = 12 * ((n - 1 : ℕ) : ℤ) := rfl

theorem Z_eq (k : ℕ) : Z n es k = Y n k + 12 * (V es k : ℤ) - 12 * (U es k : ℤ) + 1 := rfl

theorem R0_eq : R0 n es = horizon n es + span n + 12 := rfl

theorem R1_eq : R1 n es = horizon n es + 9 := rfl

theorem R2_eq : R2 n es = horizon n es + 6 := rfl

/-! ## Bands and entry rounds -/

theorem span_nonneg : 0 ≤ span n := by
  unfold span g
  omega

theorem span_eq (hn : 1 ≤ n) : span n = 12 * (n : ℤ) - 12 := by
  unfold span g
  omega

/-- A band index is at most the last band. -/
theorem le_span {w : ℕ} (hw : w < n) : 12 * (w : ℤ) ≤ span n := by
  unfold span g
  omega

theorem Y_zero : Y n 0 = 14 := by
  unfold Y
  simp

theorem Y_succ (k : ℕ) : Y n (k + 1) = Y n k + period n := by
  unfold Y
  push_cast
  rw [Int.add_mul, Int.one_mul]
  omega

/-- Slots are a period apart. -/
theorem Y_sep {k k' : ℕ} (h : k < k') : Y n k + period n ≤ Y n k' := by
  have hp : 0 ≤ period n := by
    have := span_nonneg n
    rw [period_eq]
    omega
  have hk : ((k : ℤ) + 1) ≤ (k' : ℤ) := by exact_mod_cast h
  have := Int.mul_le_mul_of_nonneg_right hk hp
  rw [Int.add_mul, Int.one_mul] at this
  unfold Y
  omega

/-- Every slot enters at round `14` or later. -/
theorem Y_ge (k : ℕ) : 14 ≤ Y n k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [Y_zero]
  · have := Y_sep n hk
    have := span_nonneg n
    rw [Y_zero, period_eq] at *
    omega

theorem horizon_eq : horizon n es = Y n es.length + 4 := by
  unfold horizon Y
  omega

/-- A slot in range enters a period and four rounds before the horizon. -/
theorem Y_le_horizon {k : ℕ} (hk : k < es.length) : Y n k + period n + 4 ≤ horizon n es := by
  have := Y_sep n hk
  rw [horizon_eq]
  omega

theorem horizon_ge : 18 ≤ horizon n es := by
  have := Y_ge n es.length
  rw [horizon_eq]
  omega

/-- Two slots are equal or a period apart. -/
theorem slot_cmp (k k' : ℕ) :
    k = k' ∨ Y n k + period n ≤ Y n k' ∨ Y n k' + period n ≤ Y n k := by
  rcases lt_trichotomy k k' with h | h | h
  · exact Or.inr (Or.inl (Y_sep n h))
  · exact Or.inl h
  · exact Or.inr (Or.inr (Y_sep n h))

/-- Two slots whose entry rounds are less than a period apart are the same slot. -/
theorem slot_eq {k k' : ℕ} (h1 : Y n k' < Y n k + period n) (h2 : Y n k < Y n k' + period n) :
    k' = k := by
  rcases slot_cmp n k k' with h | h | h
  · exact h.symm
  · omega
  · omega

/-! ## Turn rounds -/

/-- The turn round lies inside the slot's window. -/
theorem Z_bounds (hs : Sorted n es) {k : ℕ} (hk : k < es.length) :
    Y n k + 13 ≤ Z n es k ∧ Z n es k ≤ Y n k + span n + 1 := by
  have h := sorted_lt n es hs hk
  have hn : 1 ≤ n := by omega
  rw [Z_eq, span_eq n hn]
  omega

/-- Turn rounds increase along the slots. -/
theorem Z_lt (hs : Sorted n es) {i j : ℕ} (h : i < j) (hj : j < es.length) :
    Z n es i < Z n es j := by
  have h1 := Z_bounds n es hs (lt_trans h hj)
  have h2 := Z_bounds n es hs hj
  have h3 := Y_sep n h
  have h4 := span_nonneg n
  rw [period_eq] at h3
  omega

/-! ## Bundles -/

/-- The constants of the table in terms of `n` and the entry round past the last slot. -/
theorem nums (hn : 1 ≤ n) :
    span n = 12 * (n : ℤ) - 12 ∧ period n = 24 * (n : ℤ) - 12 ∧
      horizon n es = Y n es.length + 4 ∧ R0 n es = Y n es.length + 12 * (n : ℤ) + 4 ∧
      R1 n es = Y n es.length + 13 ∧ R2 n es = Y n es.length + 10 := by
  have h1 := span_eq n hn
  have h2 := period_eq n
  have h3 := horizon_eq n es
  refine ⟨h1, by omega, h3, ?_, ?_, ?_⟩
  · rw [R0_eq]
    omega
  · rw [R1_eq]
    omega
  · rw [R2_eq]
    omega

/-- The facts of one slot: its entry round, its distance to the end, its turn round, its edge. -/
theorem slot_facts (hs : Sorted n es) {k : ℕ} (hk : k < es.length) :
    14 ≤ Y n k ∧ Y n k + period n ≤ Y n es.length ∧
      Z n es k = Y n k + 12 * (V es k : ℤ) - 12 * (U es k : ℤ) + 1 ∧
      U es k < V es k ∧ V es k < n :=
  ⟨Y_ge n k, Y_sep n hk, Z_eq n es k, (sorted_lt n es hs hk).1, (sorted_lt n es hs hk).2⟩

/-- A token other than node `0` needs a slot before `k`, so slot `k` enters at `50` or later. -/
theorem tok_pos (hn : 2 ≤ n) {k w : ℕ} (htok : Tok es k w) : w = 0 ∨ 50 ≤ Y n k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Or.inl ((tok_zero es w).1 htok)
  · right
    have h := Y_sep n hk
    have := le_span n (show 1 < n by omega)
    rw [Y_zero, period_eq] at h
    omega

end Minerva.Process.Deadlock.EntrySelection

/-- info: 'Minerva.Process.Deadlock.EntrySelection.g_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.g_eq

/-- info: 'Minerva.Process.Deadlock.EntrySelection.period_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.period_eq

/-- info: 'Minerva.Process.Deadlock.EntrySelection.span_def' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.span_def

/-- info: 'Minerva.Process.Deadlock.EntrySelection.Z_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.Z_eq

/-- info: 'Minerva.Process.Deadlock.EntrySelection.R0_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.R0_eq

/-- info: 'Minerva.Process.Deadlock.EntrySelection.R1_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.R1_eq

/-- info: 'Minerva.Process.Deadlock.EntrySelection.R2_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.R2_eq

/-- info: 'Minerva.Process.Deadlock.EntrySelection.span_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.span_nonneg

/-- info: 'Minerva.Process.Deadlock.EntrySelection.span_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.span_eq

/-- info: 'Minerva.Process.Deadlock.EntrySelection.le_span' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.le_span

/-- info: 'Minerva.Process.Deadlock.EntrySelection.Y_zero' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.Y_zero

/-- info: 'Minerva.Process.Deadlock.EntrySelection.Y_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.Y_succ

/-- info: 'Minerva.Process.Deadlock.EntrySelection.Y_sep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.Y_sep

/-- info: 'Minerva.Process.Deadlock.EntrySelection.Y_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.Y_ge

/-- info: 'Minerva.Process.Deadlock.EntrySelection.horizon_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.horizon_eq

/-- info: 'Minerva.Process.Deadlock.EntrySelection.Y_le_horizon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.Y_le_horizon

/-- info: 'Minerva.Process.Deadlock.EntrySelection.horizon_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.horizon_ge

/-- info: 'Minerva.Process.Deadlock.EntrySelection.slot_cmp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.slot_cmp

/-- info: 'Minerva.Process.Deadlock.EntrySelection.slot_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.slot_eq

/-- info: 'Minerva.Process.Deadlock.EntrySelection.Z_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.Z_bounds

/-- info: 'Minerva.Process.Deadlock.EntrySelection.Z_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.Z_lt

/-- info: 'Minerva.Process.Deadlock.EntrySelection.nums' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.nums

/-- info: 'Minerva.Process.Deadlock.EntrySelection.slot_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.slot_facts

/-- info: 'Minerva.Process.Deadlock.EntrySelection.tok_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.tok_pos
