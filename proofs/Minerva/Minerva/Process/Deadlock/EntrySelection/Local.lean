import Minerva.Process.Deadlock.EntrySelection.Inv
import Minerva.Process.Deadlock.EntrySelection.Slots

/-!
# Entry selection: passed slots

`Passed c j` says that exactly the first `j` slots turn at or below round `c`. The family `lane`
carries this count as its witness; the other families leave `lane` at rounds where the count is
known.

## What the module owns

* `passed_exists`, `passed_unique`, `passed_mono`: every round has one count, monotone in the
  round.
* `passed_zero`: no slot before round `27`.
* `passed_before_turn`, `passed_after_turn`: from the end of the window of slot `k - 1` to the
  turn of slot `k` exactly `k` slots are passed; from that turn to the next entry, `k + 1`.

## Proof

Turn rounds increase along the slots (`Z_lt`) and lie in `[Y k + 13, Y k + span + 1]`, a window
shorter than the period.
-/

namespace Minerva.Process.Deadlock.EntrySelection

variable (n : ℕ) (es : List (ℕ × ℕ))

/-- Every round has a count of passed slots. -/
theorem passed_exists (hs : Sorted n es) (c : ℤ) : ∃ j, j ≤ es.length ∧ Passed n es c j := by
  have hP : ∃ j, j = es.length ∨ c < Z n es j := ⟨es.length, Or.inl rfl⟩
  refine ⟨Nat.find hP, ?_, ?_, ?_⟩
  · exact Nat.find_min' hP (Or.inl rfl)
  · intro i hi
    by_contra hc
    exact Nat.find_min hP hi (Or.inr (by omega))
  · intro i hi hji
    rcases Nat.find_spec hP with h | h
    · omega
    · rcases Nat.lt_or_eq_of_le hji with hlt | heq
      · exact lt_trans h (Z_lt n es hs hlt hi)
      · rw [← heq]
        exact h

/-- The count of passed slots is unique. -/
theorem passed_unique {c : ℤ} {j j' : ℕ} (hj : j ≤ es.length) (hj' : j' ≤ es.length)
    (h : Passed n es c j) (h' : Passed n es c j') : j = j' := by
  rcases lt_trichotomy j j' with hlt | heq | hgt
  · have h1 := h'.1 j hlt
    have h2 := h.2 j (by omega) le_rfl
    omega
  · exact heq
  · have h1 := h.1 j' hgt
    have h2 := h'.2 j' (by omega) le_rfl
    omega

/-- The count of passed slots grows with the round. -/
theorem passed_mono {c c' : ℤ} {j j' : ℕ} (hp : Passed n es c j) (hp' : Passed n es c' j')
    (hj : j ≤ es.length) (hc : c ≤ c') : j ≤ j' := by
  by_contra hjj
  have h1 := hp.1 j' (by omega)
  have h2 := hp'.2 j' (by omega) le_rfl
  omega

/-- No slot has passed below round `27`. -/
theorem passed_zero (hs : Sorted n es) {c : ℤ} (hc : c < 27) : Passed n es c 0 := by
  refine ⟨fun i hi => absurd hi (Nat.not_lt_zero i), fun i hi _ => ?_⟩
  have := Z_bounds n es hs hi
  have := Y_ge n i
  omega

/-- From the end of the window of slot `k - 1` to the turn of slot `k`, `k` slots are passed. -/
theorem passed_before_turn (hs : Sorted n es) {k : ℕ} (hk : k < es.length) {c : ℤ}
    (h1 : Y n k - span n - 11 ≤ c) (h2 : c < Z n es k) : Passed n es c k := by
  have := span_nonneg n
  have := period_eq n
  have := Z_bounds n es hs hk
  refine ⟨fun i hi => ?_, fun i hi hki => ?_⟩
  · have := (Z_bounds n es hs (hi.trans hk)).2
    have := Y_sep n hi
    omega
  · rcases Nat.eq_or_lt_of_le hki with rfl | hlt
    · exact h2
    · have := (Z_bounds n es hs hi).1
      have := Y_sep n hlt
      omega

/-- From the turn of slot `k` to the next entry, `k + 1` slots are passed. -/
theorem passed_after_turn (hs : Sorted n es) {k : ℕ} (hk : k < es.length) {c : ℤ}
    (h1 : Z n es k ≤ c) (h2 : c < Y n k + period n + 13) : Passed n es c (k + 1) := by
  have := span_nonneg n
  have := period_eq n
  refine ⟨fun i hi => ?_, fun i hi hki => ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · have := Y_sep n hi
      have := Z_bounds n es hs (hi.trans hk)
      have := Z_bounds n es hs hk
      omega
    · exact h1
  · have := Y_sep n (Nat.lt_of_succ_le hki)
    have := Z_bounds n es hs hi
    omega

end Minerva.Process.Deadlock.EntrySelection

/-- info: 'Minerva.Process.Deadlock.EntrySelection.passed_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.passed_exists

/-- info: 'Minerva.Process.Deadlock.EntrySelection.passed_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.passed_unique

/-- info: 'Minerva.Process.Deadlock.EntrySelection.passed_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.passed_mono

/-- info: 'Minerva.Process.Deadlock.EntrySelection.passed_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.passed_zero

/-- info: 'Minerva.Process.Deadlock.EntrySelection.passed_before_turn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.passed_before_turn

/-- info: 'Minerva.Process.Deadlock.EntrySelection.passed_after_turn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.passed_after_turn
