import Minerva.Process.Deadlock.EntrySelection.InvBasic

/-!
# Entry selection: the family `deg`

A thread has taken at most one step or has finished. The family absorbs the states where two
threads play alone, and only there does the invariant exceed the reachable set.

## What the module owns

* `closure_deg`: a step from `deg` lands in `deg` or `start`.
* `live_deg`: a state of `deg` other than the final vector can step.

## Proof

Closure: a step keeps the witness thread at zero or finished unless it is the second step of a
thread at one step; then the two cells of that thread pin the partners to the corner (`start`).
Liveness: with a thread idle (at zero or finished) its two planes are free lines and the plane of
the other two has no sink (`Deg.open01_no_sink`, `Deg.open12_no_sink`, `Deg.open02_no_sink`);
with a thread at one step all counters lie in the corner, where the cells are band 0 and the fun
cells.
-/

namespace Minerva.Process.Deadlock.EntrySelection

variable (n : ℕ) (es : List (ℕ × ℕ)) {sh : Bool}

namespace Deg

private theorem R_ge : 24 ≤ R2 n es ∧ R1 n es = R2 n es + 3 ∧ 30 ≤ R0 n es := by
  have := horizon_ge n es
  have := span_nonneg n
  rw [R0_eq, R1_eq, R2_eq]
  omega

/-! ## Cells near the corner: band 0 and the fun cells -/

private theorem cell01_small (hn : 2 ≤ n) {a b : ℤ} (hab : a ≤ 9 ∨ b ≤ 9)
    (h : Cell01 n es sh a b) : (a - b = 0 ∨ a - b = 1) ∨ (1 ≤ a ∧ a < b ∧ b ≤ 5) := by
  unfold Cell01 Band01 Shifted Row01 Fun01 Bump01 at h
  unfold g at h
  rcases h with ⟨w, hw, h0, hb⟩ | ⟨k, hk, h1, h2, h3⟩ | hf | ⟨k, hk, w, hw, h1, h2, h3, h4⟩
  · left
    omega
  · have := Y_ge n k
    omega
  · exact Or.inr hf
  · have := Y_ge n k
    omega

private theorem cell12_small (hs : Sorted n es) {b c : ℤ} (hbc : b ≤ 9 ∨ c ≤ 9)
    (h : Cell12 n es b c) : (b - c = 0 ∨ b - c = 1) ∨ (1 ≤ b ∧ b < c ∧ c ≤ 5) := by
  unfold Cell12 Band12 Row12 Col12 Fun12 Lag12 at h
  rcases h with hb | ⟨k, hk, h1, h2, h3⟩ | ⟨k, hk, h1, h2, h3⟩ | hf | ⟨k, hk, h1, h2, h3, h4⟩
  · exact Or.inl hb
  · have := Y_ge n k
    omega
  · have := Y_ge n k
    have := Z_bounds n es hs hk
    omega
  · exact Or.inr hf
  · have := Y_ge n k
    omega

private theorem cell02_small (hs : Sorted n es) {a c : ℤ} (hac : a ≤ 9 ∨ c ≤ 9)
    (h : Cell02 n es a c) : (a - c = 0 ∨ a - c = 1) ∨ (1 ≤ c ∧ 2 ≤ a - c ∧ a ≤ 6) := by
  unfold Cell02 Band02 Row02 Fun02 Detour02 Ladder02 at h
  unfold g at h
  rcases h with ⟨w, hw, h0, hb, -⟩ | ⟨k, hk, h1, h2, h3⟩ | hf |
      ⟨k, hk, w, hw, -, h1⟩ | ⟨k, hk, w, hw, h1, h2, h3, h4, h5⟩
  · left
    omega
  · have := Y_ge n k
    have := Z_bounds n es hs hk
    omega
  · exact Or.inr hf
  · have := Y_ge n k
    omega
  · have := Y_ge n k
    have := Z_bounds n es hs hk
    omega

private theorem open01_small (hn : 2 ≤ n) {a b : ℤ} (hab : a ≤ 9 ∨ b ≤ 9)
    (h : Open01 n es sh a b) :
    a ≤ 0 ∨ b ≤ 0 ∨ R0 n es ≤ a ∨ R1 n es ≤ b ∨ (a - b = 0 ∨ a - b = 1) ∨
      (1 ≤ a ∧ a < b ∧ b ≤ 5) := by
  rcases h with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (cell01_small n es hn hab h))))

private theorem open12_small (hs : Sorted n es) {b c : ℤ} (hbc : b ≤ 9 ∨ c ≤ 9)
    (h : Open12 n es b c) :
    b ≤ 0 ∨ c ≤ 0 ∨ R1 n es ≤ b ∨ R2 n es ≤ c ∨ (b - c = 0 ∨ b - c = 1) ∨
      (1 ≤ b ∧ b < c ∧ c ≤ 5) := by
  rcases h with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (cell12_small n es hs hbc h))))

private theorem open02_small (hs : Sorted n es) {a c : ℤ} (hac : a ≤ 9 ∨ c ≤ 9)
    (h : Open02 n es a c) :
    a ≤ 0 ∨ c ≤ 0 ∨ R0 n es ≤ a ∨ R2 n es ≤ c ∨ (a - c = 0 ∨ a - c = 1) ∨
      (1 ≤ c ∧ 2 ≤ a - c ∧ a ≤ 6) := by
  rcases h with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (cell02_small n es hs hac h))))

private theorem open01_of (hn : 2 ≤ n) {a b : ℤ}
    (h : a ≤ 0 ∨ b ≤ 0 ∨ R0 n es ≤ a ∨ R1 n es ≤ b ∨ (a - b = 0 ∨ a - b = 1) ∨
      (1 ≤ a ∧ a < b ∧ b ≤ 5)) : Open01 n es sh a b := by
  unfold Open01 Cell01 Band01 Shifted Fun01
  rcases h with h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, by omega, Or.inl rfl, Or.inl ⟨?_, ?_⟩⟩))))
    · omega
    · unfold g
      push_cast
      omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))

private theorem open12_of {b c : ℤ}
    (h : b ≤ 0 ∨ c ≤ 0 ∨ R1 n es ≤ b ∨ R2 n es ≤ c ∨ (b - c = 0 ∨ b - c = 1) ∨
      (1 ≤ b ∧ b < c ∧ c ≤ 5)) : Open12 n es b c := by
  unfold Open12 Cell12 Band12 Fun12
  rcases h with h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))

private theorem open02_of (hn : 2 ≤ n) {a c : ℤ}
    (h : a ≤ 0 ∨ c ≤ 0 ∨ R0 n es ≤ a ∨ R2 n es ≤ c ∨ (c ≤ 9 ∧ (a - c = 0 ∨ a - c = 1)) ∨
      (1 ≤ c ∧ 2 ≤ a - c ∧ a ≤ 6)) : Open02 n es a c := by
  unfold Open02 Cell02 Band02 Fun02
  rcases h with h | h | h | h | ⟨hc, h⟩ | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, by omega, Or.inl rfl, ?_, ?_⟩))))
    · unfold g
      push_cast
      omega
    · rintro ⟨k, hk, -, h1, -, -⟩
      have := Y_ge n k
      omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))

/-! ## No sinks: every cell has a cell to the right or above -/

private theorem cell01_next (hn : 2 ≤ n) (hs : Sorted n es) {a b : ℤ}
    (h : Cell01 n es sh a b) : Cell01 n es sh (a + 1) b ∨ Cell01 n es sh a (b + 1) := by
  unfold Cell01 Band01 Shifted Row01 Fun01 Bump01 at h ⊢
  unfold g at h ⊢
  rcases h with ⟨w, hw, h0, hb⟩ | ⟨k, hk, h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
      ⟨k, hk, w, hw, h1, h2, h3, h4⟩
  · rcases hb with ⟨hsh, hb | hb⟩ | ⟨hsh, hb | hb⟩
    · refine Or.inl (Or.inl ⟨w, hw, h0, ?_⟩)
      by_cases hs1 : sh = true ∧ w + 1 = n ∧ horizon n es + span n + 1 ≤ a + 1
      · exact Or.inr ⟨hs1, by omega⟩
      · exact Or.inl ⟨hs1, by omega⟩
    · exact Or.inr (Or.inl ⟨w, hw, by omega, Or.inl ⟨hsh, by omega⟩⟩)
    · exact Or.inl (Or.inl ⟨w, hw, h0, Or.inr ⟨⟨hsh.1, hsh.2.1, by omega⟩, by omega⟩⟩)
    · exact Or.inr (Or.inl ⟨w, hw, by omega, Or.inr ⟨hsh, by omega⟩⟩)
  · have hY := Y_ge n k
    have hUV := sorted_lt n es hs hk
    by_cases he : a + 1 ≤ Y n k + 2 + 12 * (V es k : ℤ)
    · exact Or.inl (Or.inr (Or.inl ⟨k, hk, h1, by omega, he⟩))
    · by_cases hsh : sh = true ∧ V es k + 1 = n ∧ horizon n es + span n + 1 ≤ a
      · exact Or.inl (Or.inl ⟨V es k, hUV.2, Or.inr (by omega),
          Or.inr ⟨⟨hsh.1, hsh.2.1, by omega⟩, by omega⟩⟩)
      · exact Or.inr (Or.inl ⟨V es k, hUV.2, Or.inr (by omega), Or.inl ⟨hsh, by omega⟩⟩)
  · by_cases he : a + 1 < b
    · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨by omega, he, h3⟩)))
    · refine Or.inl (Or.inl ⟨0, by omega, Or.inl rfl, Or.inl ⟨by omega, ?_⟩⟩)
      push_cast
      omega
  · have hY := Y_ge n k
    have hUV := sorted_lt n es hs hk
    rcases h4 with h4 | h4
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k, hk, w, hw, h1, h2, h3, Or.inr (by omega)⟩)))
    · exact Or.inr (Or.inl ⟨w, hw, Or.inr (by omega), Or.inl ⟨by omega, by omega⟩⟩)

private theorem cell12_next (hs : Sorted n es) {b c : ℤ}
    (h : Cell12 n es b c) : Cell12 n es (b + 1) c ∨ Cell12 n es b (c + 1) := by
  unfold Cell12 Band12 Row12 Col12 Fun12 Lag12 at h ⊢
  rcases h with h | ⟨k, hk, h1, h2, h3⟩ | ⟨k, hk, h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
      ⟨k, hk, h1, h2, h3, h4⟩
  · rcases h with h | h
    · exact Or.inl (Or.inl (by omega))
    · exact Or.inr (Or.inl (by omega))
  · by_cases he : c + 1 ≤ Z n es k
    · exact Or.inr (Or.inr (Or.inl ⟨k, hk, h1, by omega, he⟩))
    · have := Z_bounds n es hs hk
      exact Or.inl (Or.inr (Or.inr (Or.inl ⟨k, hk, by omega, by omega, by omega⟩)))
  · by_cases he : b + 1 ≤ Z n es k + 1
    · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨k, hk, h1, by omega, he⟩)))
    · exact Or.inr (Or.inl (by omega))
  · by_cases he : b + 1 < c
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, he, h3⟩))))
    · exact Or.inl (Or.inl (by omega))
  · by_cases h2c : b - c = 2
    · exact Or.inr (Or.inl (by omega))
    by_cases hu : Y n k + 1 < b ∨ c + 1 ≤ Y n k - 3
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨k, hk, by omega, h2, by omega, hu⟩))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨k, hk, h1, by omega, by omega,
        Or.inr (by omega)⟩))))

private theorem cell02_next (hn : 2 ≤ n) (hs : Sorted n es) {a c : ℤ}
    (h : Cell02 n es a c) : Cell02 n es (a + 1) c ∨ Cell02 n es a (c + 1) := by
  have hsp := span_nonneg n
  have hp := period_eq n
  unfold Cell02 Band02 Row02 Fun02 Detour02 Ladder02 at h ⊢
  rcases h with ⟨w, hw, h0, hb, hnb⟩ | ⟨k, hk, h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
      ⟨k, hk, w, hw, hU, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩ | ⟨k, hk, w, hw, h1, h2, h3, h4, h5⟩
  · unfold g at hb
    rcases hb with hb | hb
    · refine Or.inl (Or.inl ⟨w, hw, h0, by unfold g; omega, ?_⟩)
      rintro ⟨k, hk, h1, h2, h3, h4⟩
      unfold g at h3 h4
      exact hnb ⟨k, hk, h1, h2, by unfold g; omega, by unfold g; omega⟩
    · by_cases hbl : Blocked02 n es w a (c + 1)
      · obtain ⟨k, hk, h1, h2, h3, h4⟩ := hbl
        have hc : ¬Y n k - 3 ≤ c := fun hc3 => hnb ⟨k, hk, h1, hc3, h3, h4⟩
        unfold g at h3 h4
        exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, hk, w, hw, h1,
          Or.inl ⟨by omega, by unfold g; omega, by unfold g; omega⟩⟩))))
      · exact Or.inr (Or.inl ⟨w, hw, by omega, by unfold g; omega, hbl⟩)
  · have hZ := Z_bounds n es hs hk
    have hY := Y_ge n k
    have hUV := sorted_lt n es hs hk
    unfold g at h2 h3
    by_cases he : a + 1 ≤ Z n es k + 12 * (V es k : ℤ) + 1
    · exact Or.inl (Or.inr (Or.inl ⟨k, hk, h1, by unfold g; omega, by unfold g; omega⟩))
    · refine Or.inr (Or.inl ⟨V es k, hUV.2, Or.inr (by omega), by unfold g; omega, ?_⟩)
      rintro ⟨j, hj, -, h5, h6, -⟩
      unfold g at h6
      by_cases hkk : k = j
      · subst hkk
        omega
      · rcases slot_cmp n k j with h7 | h7 | h7 <;> omega
  · by_cases he : 3 ≤ a - c
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, h3⟩)))
    · refine Or.inr (Or.inl ⟨0, by omega, Or.inl rfl, by unfold g; push_cast; omega, ?_⟩)
      rintro ⟨k, hk, -, h4, -, -⟩
      have := Y_ge n k
      omega
  · unfold g at h2 h3
    by_cases he : a + 1 ≤ Y n k + 12 * (w : ℤ) + 5
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, hk, w, hw, hU,
        Or.inl ⟨h1, by unfold g; omega, by unfold g; omega⟩⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, hk, w, hw, hU,
        Or.inr ⟨by unfold g; omega, by omega, by omega⟩⟩))))
  · unfold g at h1
    by_cases he : c + 1 ≤ Y n k + 5
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, hk, w, hw, hU,
        Or.inr ⟨by unfold g; omega, by omega, he⟩⟩))))
    · have hY := Y_ge n k
      refine Or.inl (Or.inl ⟨w, hw, Or.inr (by omega), by unfold g; omega, ?_⟩)
      rintro ⟨j, hj, -, h5, h6, -⟩
      unfold g at h6
      by_cases hkk : k = j
      · subst hkk
        omega
      · rcases slot_cmp n k j with h7 | h7 | h7 <;> omega
  · have hZ := Z_bounds n es hs hk
    have hUV := sorted_lt n es hs hk
    have hY := Y_ge n k
    unfold g at h3
    by_cases he : c + 1 ≤ Z n es k + 3
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨k, hk, w, hw, h1, h2,
        by unfold g; omega, by omega, he⟩))))
    · refine Or.inr (Or.inl ⟨w, by omega, Or.inr (by omega), by unfold g; omega, ?_⟩)
      rintro ⟨j, hj, -, h6, h7, -⟩
      unfold g at h7
      by_cases hkk : k = j
      · subst hkk
        omega
      · rcases slot_cmp n k j with h8 | h8 | h8 <;> omega

/-- Plane 01 has no sink. -/
theorem open01_no_sink (hn : 2 ≤ n) (hs : Sorted n es) {a b : ℤ} (h : Open01 n es sh a b) :
    Open01 n es sh (a + 1) b ∨ Open01 n es sh a (b + 1) := by
  rcases h with h | h | h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl (Or.inr (Or.inl h))
  · exact Or.inl (Or.inr (Or.inr (Or.inl (by omega))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
  · rcases cell01_next n es hn hs h with h | h
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

/-- Plane 12 has no sink. -/
theorem open12_no_sink (hs : Sorted n es) {b c : ℤ} (h : Open12 n es b c) :
    Open12 n es (b + 1) c ∨ Open12 n es b (c + 1) := by
  rcases h with h | h | h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl (Or.inr (Or.inl h))
  · exact Or.inl (Or.inr (Or.inr (Or.inl (by omega))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
  · rcases cell12_next n es hs h with h | h
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

/-- Plane 02 has no sink. -/
theorem open02_no_sink (hn : 2 ≤ n) (hs : Sorted n es) {a c : ℤ} (h : Open02 n es a c) :
    Open02 n es (a + 1) c ∨ Open02 n es a (c + 1) := by
  rcases h with h | h | h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl (Or.inr (Or.inl h))
  · exact Or.inl (Or.inr (Or.inr (Or.inl (by omega))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
  · rcases cell02_next n es hn hs h with h | h
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

/-! ## Closure and liveness -/

/-- All counters at their last values. -/
private theorem eq_fin {s : Cfg} (h1 : s.x02 = R0 n es) (h2 : s.x01 = R0 n es)
    (h3 : s.x10 = R1 n es) (h4 : s.x12 = R1 n es) (h5 : s.x21 = R2 n es)
    (h6 : s.x20 = R2 n es) : s = fin n es :=
  Cfg.ext h1 h2 h3 h4 h5 h6

/-- Thread 0 at zero or finished: planes 01 and 02 are free lines. -/
private theorem live_idle0 (hn : 2 ≤ n) (hs : Sorted n es) {s : Cfg} (hw : Wf n es s)
    (hl : Legal n es sh s) (hfin : s ≠ fin n es) (hA : s.x02 ≤ 0 ∨ R0 n es ≤ s.x01) :
    ∃ t, MStep n es sh s t := by
  obtain ⟨-, l12, -⟩ := hl
  obtain ⟨hR2, hR1, hR0⟩ := R_ge n es
  unfold Wf at hw
  by_cases h1 : s.x10 = s.x12 ∧ s.x12 < R1 n es
  · exact ⟨_, MStep.t10 s h1.1 h1.2 (open01_of n es hn (by omega))⟩
  by_cases h2 : s.x21 = s.x20 + 1
  · exact ⟨_, MStep.t20 s h2 (open02_of n es hn (by omega))⟩
  by_cases h3 : R2 n es ≤ s.x20
  · by_cases h4 : R1 n es ≤ s.x12
    · by_cases h5 : s.x02 ≤ 0
      · exact ⟨_, MStep.t02 s (by omega) (by omega) (open02_of n es hn (by omega))⟩
      · exact absurd (eq_fin n es (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega)) hfin
    · exact ⟨_, MStep.t12 s (by omega) (open12_of n es (by omega))⟩
  · by_cases h4 : R1 n es ≤ s.x12
    · exact ⟨_, MStep.t21 s (by omega) (by omega) (open12_of n es (by omega))⟩
    · rcases open12_no_sink n es hs l12 with h | h
      · exact ⟨_, MStep.t12 s (by omega) h⟩
      · exact ⟨_, MStep.t21 s (by omega) (by omega) h⟩

/-- Thread 1 at zero or finished: planes 01 and 12 are free lines. -/
private theorem live_idle1 (hn : 2 ≤ n) (hs : Sorted n es) {s : Cfg} (hw : Wf n es s)
    (hl : Legal n es sh s) (hfin : s ≠ fin n es) (hB : s.x10 ≤ 0 ∨ R1 n es ≤ s.x12) :
    ∃ t, MStep n es sh s t := by
  obtain ⟨-, -, l02⟩ := hl
  obtain ⟨hR2, hR1, hR0⟩ := R_ge n es
  unfold Wf at hw
  by_cases h1 : s.x02 = s.x01 + 1
  · exact ⟨_, MStep.t01 s h1 (open01_of n es hn (by omega))⟩
  by_cases h2 : s.x21 = s.x20 ∧ s.x20 < R2 n es
  · exact ⟨_, MStep.t21 s h2.1 h2.2 (open12_of n es (by omega))⟩
  by_cases h3 : R0 n es ≤ s.x01
  · by_cases h4 : R2 n es ≤ s.x20
    · by_cases h5 : s.x10 ≤ 0
      · exact ⟨_, MStep.t10 s (by omega) (by omega) (open01_of n es hn (by omega))⟩
      · exact absurd (eq_fin n es (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega)) hfin
    · exact ⟨_, MStep.t20 s (by omega) (open02_of n es hn (by omega))⟩
  · by_cases h4 : R2 n es ≤ s.x20
    · exact ⟨_, MStep.t02 s (by omega) (by omega) (open02_of n es hn (by omega))⟩
    · rcases open02_no_sink n es hn hs l02 with h | h
      · exact ⟨_, MStep.t02 s (by omega) (by omega) h⟩
      · exact ⟨_, MStep.t20 s (by omega) h⟩

/-- Thread 2 at zero or finished: planes 12 and 02 are free lines. -/
private theorem live_idle2 (hn : 2 ≤ n) (hs : Sorted n es) {s : Cfg} (hw : Wf n es s)
    (hl : Legal n es sh s) (hfin : s ≠ fin n es) (hC : s.x21 ≤ 0 ∨ R2 n es ≤ s.x20) :
    ∃ t, MStep n es sh s t := by
  obtain ⟨l01, -, -⟩ := hl
  obtain ⟨hR2, hR1, hR0⟩ := R_ge n es
  unfold Wf at hw
  by_cases h1 : s.x10 = s.x12 + 1
  · exact ⟨_, MStep.t12 s h1 (open12_of n es (by omega))⟩
  by_cases h2 : s.x02 = s.x01 ∧ s.x01 < R0 n es
  · exact ⟨_, MStep.t02 s h2.1 h2.2 (open02_of n es hn (by omega))⟩
  by_cases h3 : R1 n es ≤ s.x12
  · by_cases h4 : R0 n es ≤ s.x01
    · by_cases h5 : s.x21 ≤ 0
      · exact ⟨_, MStep.t21 s (by omega) (by omega) (open12_of n es (by omega))⟩
      · exact absurd (eq_fin n es (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega)) hfin
    · exact ⟨_, MStep.t01 s (by omega) (open01_of n es hn (by omega))⟩
  · by_cases h4 : R0 n es ≤ s.x01
    · exact ⟨_, MStep.t10 s (by omega) (by omega) (open01_of n es hn (by omega))⟩
    · rcases open01_no_sink n es hn hs l01 with h | h
      · exact ⟨_, MStep.t01 s (by omega) h⟩
      · exact ⟨_, MStep.t10 s (by omega) (by omega) h⟩

/-- No thread idle, one thread at one step: the state is in the corner. -/
private theorem live_one (hn : 2 ≤ n) (hs : Sorted n es) {s : Cfg} (hw : Wf n es s)
    (hl : Legal n es sh s) (hf : FamDeg n es s) (hA : ¬(s.x02 ≤ 0 ∨ R0 n es ≤ s.x01))
    (hB : ¬(s.x10 ≤ 0 ∨ R1 n es ≤ s.x12)) (hC : ¬(s.x21 ≤ 0 ∨ R2 n es ≤ s.x20)) :
    ∃ t, MStep n es sh s t := by
  obtain ⟨l01, l12, l02⟩ := hl
  obtain ⟨hR2, hR1, hR0⟩ := R_ge n es
  unfold Wf at hw
  unfold FamDeg at hf
  rcases hf with hf | hf | hf | hf | hf | hf
  · have h02 := open02_small n es hs (Or.inl (by omega)) l02
    by_cases h1 : s.x10 = s.x12
    · exact ⟨_, MStep.t10 s h1 (by omega) (open01_of n es hn (by omega))⟩
    · have h12 := open12_small n es hs (Or.inr (by omega)) l12
      exact ⟨_, MStep.t01 s (by omega) (open01_of n es hn (by omega))⟩
  · omega
  · have h01 := open01_small n es hn (Or.inr (by omega)) l01
    by_cases h1 : s.x21 = s.x20
    · exact ⟨_, MStep.t21 s h1 (by omega) (open12_of n es (by omega))⟩
    · have h02 := open02_small n es hs (Or.inl (by omega)) l02
      exact ⟨_, MStep.t12 s (by omega) (open12_of n es (by omega))⟩
  · omega
  · have h12 := open12_small n es hs (Or.inr (by omega)) l12
    by_cases h1 : s.x02 = s.x01
    · exact ⟨_, MStep.t02 s h1 (by omega) (open02_of n es hn (by omega))⟩
    · have h01 := open01_small n es hn (Or.inr (by omega)) l01
      exact ⟨_, MStep.t20 s (by omega) (open02_of n es hn (by omega))⟩
  · omega

end Deg

open Deg in
/-- A step from `deg` lands in a family. -/
theorem closure_deg (hn : 2 ≤ n) (hs : Sorted n es) {s t : Cfg} (hw : Wf n es s)
    (hl : Legal n es sh s) (hf : FamDeg n es s) (hst : MStep n es sh s t) : Fam n es sh t := by
  suffices h : FamDeg n es t ∨ FamStart t by
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  obtain ⟨l01, l12, l02⟩ := hl
  obtain ⟨hR2, hR1, hR0⟩ := R_ge n es
  unfold Wf at hw
  unfold FamDeg at hf
  unfold FamDeg FamStart
  cases hst with
  | t02 _ _ _ => exact Or.inl hf
  | t01 h1 h2 =>
    dsimp only
    by_cases hd : s.x12 ≤ 0 ∨ R1 n es ≤ s.x12 ∨ s.x20 ≤ 0 ∨ R2 n es ≤ s.x20
    · left
      omega
    · right
      have h02 := open02_small n es hs (Or.inl (by omega)) l02
      have h01 := open01_small n es hn (Or.inl (by omega)) h2
      have h12 := open12_small n es hs (Or.inr (by omega)) l12
      omega
  | t10 _ _ _ => exact Or.inl hf
  | t12 h1 h2 =>
    dsimp only
    by_cases hd : s.x01 ≤ 0 ∨ R0 n es ≤ s.x01 ∨ s.x20 ≤ 0 ∨ R2 n es ≤ s.x20
    · left
      omega
    · right
      have h01 := open01_small n es hn (Or.inr (by omega)) l01
      have h12 := open12_small n es hs (Or.inl (by omega)) h2
      have h02 := open02_small n es hs (Or.inl (by omega)) l02
      omega
  | t21 _ _ _ => exact Or.inl hf
  | t20 h1 h2 =>
    dsimp only
    by_cases hd : s.x01 ≤ 0 ∨ R0 n es ≤ s.x01 ∨ s.x12 ≤ 0 ∨ R1 n es ≤ s.x12
    · left
      omega
    · right
      have h12 := open12_small n es hs (Or.inr (by omega)) l12
      have h02 := open02_small n es hs (Or.inr (by omega)) h2
      have h01 := open01_small n es hn (Or.inr (by omega)) l01
      omega

open Deg in
/-- A state of `deg` other than the final vector can step. -/
theorem live_deg (hn : 2 ≤ n) (hs : Sorted n es) {s : Cfg} (hw : Wf n es s)
    (hl : Legal n es sh s) (hf : FamDeg n es s) (hfin : s ≠ fin n es) : ∃ t, MStep n es sh s t := by
  by_cases hA : s.x02 ≤ 0 ∨ R0 n es ≤ s.x01
  · exact live_idle0 n es hn hs hw hl hfin hA
  by_cases hB : s.x10 ≤ 0 ∨ R1 n es ≤ s.x12
  · exact live_idle1 n es hn hs hw hl hfin hB
  by_cases hC : s.x21 ≤ 0 ∨ R2 n es ≤ s.x20
  · exact live_idle2 n es hn hs hw hl hfin hC
  exact live_one n es hn hs hw hl hf hA hB hC

end Minerva.Process.Deadlock.EntrySelection

/-- info: 'Minerva.Process.Deadlock.EntrySelection.Deg.open01_no_sink' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.Deg.open01_no_sink

/-- info: 'Minerva.Process.Deadlock.EntrySelection.Deg.open12_no_sink' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.Deg.open12_no_sink

/-- info: 'Minerva.Process.Deadlock.EntrySelection.Deg.open02_no_sink' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.Deg.open02_no_sink

/-- info: 'Minerva.Process.Deadlock.EntrySelection.closure_deg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.closure_deg

/-- info: 'Minerva.Process.Deadlock.EntrySelection.live_deg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.live_deg
