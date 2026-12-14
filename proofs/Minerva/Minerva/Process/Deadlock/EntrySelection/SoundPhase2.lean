import Minerva.Process.Deadlock.EntrySelection.InvBasic

/-!
# Entry selection: the family `phase2`

`phase2 k`: thread 2 waits at the turn of slot `k`, thread 1 climbs column 12 with thread 0.

## What the module owns

* `closure_phase2`: a step from `phase2 k` lands in `phase2 k` or `lane (V k)`.
* `live_phase2`: every state of `phase2` can step.

## Proof

Closure: every step stays in `phase2` at the same slot, except thread 2 leaving the turn upward
(`x12 = Z + 1`), which lands in `lane v` with `k + 1` passed slots. Near the column and the turn
every slot cell belongs to slot `k` (`Phase2.open01_near`, `Phase2.open12_turn`,
`Phase2.open02_turn`). Liveness: an explicit open step, without using `Legal`.
-/

namespace Minerva.Process.Deadlock.EntrySelection

variable (n : ℕ) (es : List (ℕ × ℕ)) {sh : Bool}

namespace Phase2

variable {n es}

/-! ## Slot arithmetic -/

private theorem slot_lt (hs : Sorted n es) {k : ℕ} (hk : k < es.length) :
    U es k < V es k ∧ 12 * (V es k : ℤ) ≤ span n := by
  obtain ⟨h1, h2⟩ := sorted_lt n es hs hk
  refine ⟨h1, ?_⟩
  unfold span; rw [g_eq]; omega

/-! ## Cells near the column of a slot -/

/-- Plane 01 between the entry row and the top of the column of slot `k`: a band, the row of
slot `k` (only at `b = Y + 1`), or a bump of slot `k`. -/
private theorem open01_near (hs : Sorted n es) {k : ℕ} (hk : k < es.length) {a b : ℤ}
    (hb1 : Y n k + 1 ≤ b) (hb2 : b ≤ Z n es k + 2) (ha1 : 1 ≤ a)
    (ha2 : a ≤ Z n es k + span n + 10) (h : Open01 n es sh a b) :
    (∃ w : ℕ, a - b = 12 * w ∨ a - b = 12 * w + 1) ∨
      (b = Y n k + 1 ∧ Y n k + 1 + 12 * (U es k : ℤ) ≤ a ∧ a ≤ Y n k + 2 + 12 * (V es k : ℤ)) ∨
      ∃ w : ℕ, U es k < w ∧ w < V es k ∧ a = Y n k + 12 * w + 5 ∧
        (b = Y n k + 2 ∨ b = Y n k + 3) := by
  have hY := Y_ge n k
  have hH := Y_le_horizon n es hk
  have hsp := span_nonneg n
  obtain ⟨huv, hv⟩ := slot_lt hs hk
  rw [Z_eq] at hb2 ha2
  have hper := period_eq n
  rw [period_eq] at hH
  unfold Open01 Cell01 at h
  rcases h with h | h | h | h | h | h | h | h
  · omega
  · omega
  · rw [R0_eq] at h; omega
  · rw [R1_eq] at h; omega
  · obtain ⟨w, -, -, (⟨-, hab⟩ | ⟨⟨-, hsh⟩, -⟩)⟩ := h
    · rw [g_eq] at hab; exact Or.inl ⟨w, hab⟩
    · omega
  · obtain ⟨k', -, hb, h1, h2⟩ := h
    obtain rfl := slot_eq n (k := k) (k' := k') (by omega) (by omega)
    rw [g_eq] at h1 h2
    exact Or.inr (Or.inl ⟨hb, h1, h2⟩)
  · obtain ⟨-, -, h⟩ := h; omega
  · obtain ⟨k', -, w, -, h1, h2, h3, h4⟩ := h
    obtain rfl := slot_eq n (k := k) (k' := k') (by omega) (by omega)
    rw [g_eq] at h3
    exact Or.inr (Or.inr ⟨w, h1, h2, h3, h4⟩)

/-- Plane 12 near the turn of slot `k`: the band, or the column at `c = Z`. -/
private theorem open12_turn (hs : Sorted n es) {k : ℕ} (hk : k < es.length) {b c : ℤ}
    (hc1 : Z n es k ≤ c) (hc2 : c ≤ Z n es k + 1) (hb1 : Y n k ≤ b) (hb2 : b ≤ Z n es k + 2)
    (h : Open12 n es b c) : b - c = 0 ∨ b - c = 1 ∨ (c = Z n es k ∧ b ≤ Z n es k + 1) := by
  have hY := Y_ge n k
  have hH := Y_le_horizon n es hk
  have hsp := span_nonneg n
  obtain ⟨huv, hv⟩ := slot_lt hs hk
  have hZ := Z_eq n es k
  have hper := period_eq n
  rw [period_eq] at hH
  unfold Open12 Cell12 at h
  rcases h with h | h | h | h | h | h | h | h | h
  · omega
  · omega
  · rw [R1_eq] at h; omega
  · rw [R2_eq] at h; omega
  · exact Or.imp_right Or.inl h
  · obtain ⟨k', -, hb, h1, h2⟩ := h
    obtain rfl := slot_eq n (k := k) (k' := k') (by omega) (by omega)
    omega
  · obtain ⟨k', hk', hc, h1, h2⟩ := h
    obtain ⟨huv', hv'⟩ := slot_lt hs hk'
    have hZ' := Z_eq n es k'
    obtain rfl := slot_eq n (k := k) (k' := k') (by omega) (by omega)
    omega
  · obtain ⟨-, -, h⟩ := h; omega
  · obtain ⟨k', -, h1, h2, h3, -⟩ := h
    obtain rfl := slot_eq n (k := k) (k' := k') (by omega) (by omega)
    omega

/-- Plane 02 at the turn round of slot `k` or one below: a band, or the row of slot `k`. -/
private theorem open02_turn (hs : Sorted n es) {k : ℕ} (hk : k < es.length) {a c : ℤ}
    (hc1 : Z n es k - 1 ≤ c) (hc2 : c ≤ Z n es k) (ha1 : 1 ≤ a)
    (ha2 : a ≤ Z n es k + span n + 10) (h : Open02 n es a c) :
    (∃ w : ℕ, a - c = 12 * w ∨ a - c = 12 * w + 1) ∨
      (c = Z n es k ∧ Z n es k + 12 * (U es k : ℤ) + 1 ≤ a ∧
        a ≤ Z n es k + 12 * (V es k : ℤ) + 1) := by
  have hY := Y_ge n k
  have hH := Y_le_horizon n es hk
  have hsp := span_nonneg n
  obtain ⟨huv, hv⟩ := slot_lt hs hk
  have hZ := Z_eq n es k
  have hper := period_eq n
  rw [period_eq] at hH
  unfold Open02 Cell02 at h
  rcases h with h | h | h | h | h | h | h | h | h
  · omega
  · omega
  · rw [R0_eq] at h; omega
  · rw [R2_eq] at h; omega
  · obtain ⟨w, -, -, hac, -⟩ := h
    rw [g_eq] at hac; exact Or.inl ⟨w, hac⟩
  · obtain ⟨k', hk', hc, h1, h2⟩ := h
    obtain ⟨huv', hv'⟩ := slot_lt hs hk'
    have hZ' := Z_eq n es k'
    obtain rfl := slot_eq n (k := k) (k' := k') (by omega) (by omega)
    rw [g_eq] at h1 h2
    exact Or.inr ⟨hc, h1, h2⟩
  · obtain ⟨h1, h2, h3⟩ := h; omega
  · obtain ⟨k', -, w, -, -, (⟨h1, -, -⟩ | ⟨-, h2, h3⟩)⟩ := h
    · obtain rfl := slot_eq n (k := k) (k' := k') (by omega) (by omega)
      omega
    · obtain rfl := slot_eq n (k := k) (k' := k') (by omega) (by omega)
      omega
  · obtain ⟨k', hk', w, -, -, -, -, h1, h2⟩ := h
    obtain ⟨huv', hv'⟩ := slot_lt hs hk'
    have hZ' := Z_eq n es k'
    obtain rfl := slot_eq n (k := k) (k' := k') (by omega) (by omega)
    omega

/-! ## A band of plane 02 -/

/-- A band cell of plane 02 inside the window of slot `k`, above its entry, is not blocked. -/
private theorem band02_open {k : ℕ} {w : ℕ} (hw : w < n) {a c : ℤ} (hc1 : Y n k + 5 ≤ c)
    (hc2 : c ≤ Y n k + span n + 4) (hac : a - c = 12 * w ∨ a - c = 12 * w + 1) :
    Open02 n es a c := by
  have hY := Y_ge n k
  have hper := period_eq n
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨w, hw, Or.inr (by omega), hac, ?_⟩))))
  rintro ⟨k', -, -, h1, h2, -⟩
  rw [g_eq] at h2
  obtain rfl := slot_eq n (k := k) (k' := k') (by omega) (by omega)
  omega

/-! ## Landing families -/

private theorem fam_phase2 {k : ℕ} (hk : k < es.length) (htok : Tok es k (U es k)) {t : Cfg}
    (h21 : t.x21 = Z n es k) (h12a : Y n k ≤ t.x12) (h12b : t.x12 ≤ Z n es k + 1)
    (h10 : Y n k + 1 ≤ t.x10)
    (h01 : (t.x10 = Y n k + 1 ∧ t.x01 ≤ Y n k + 2 + 12 * (V es k : ℤ)) ∨
      t.x01 - t.x10 = 12 * (V es k : ℤ) ∨ t.x01 - t.x10 = 12 * (V es k : ℤ) + 1)
    (h02 : (t.x20 = Z n es k ∧ Z n es k + 12 * (U es k : ℤ) ≤ t.x02) ∨
      (t.x20 = Z n es k - 1 ∧
        (t.x02 - t.x20 = 12 * (U es k : ℤ) ∨ t.x02 - t.x20 = 12 * (U es k : ℤ) + 1))) :
    Fam n es sh t :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
    ⟨k, hk, htok, h21, h12a, h12b, h10, h01, h02⟩)))))

end Phase2

/-- A step from `phase2` lands in a family. -/
theorem closure_phase2 (hs : Sorted n es) {s t : Cfg} (hw : Wf n es s)
    (hl : Legal n es sh s) (hf : FamPhase2 n es s) (hst : MStep n es sh s t) : Fam n es sh t := by
  obtain ⟨k, hk, htok, h21, h12a, h12b, h10, h01, h02⟩ := hf
  simp only [On, g_eq] at h01 h02
  obtain ⟨hw1, hw2, hw3, -, hw5, hw6, hw7, -, hw9, hw10, hw11, -⟩ := hw
  obtain ⟨-, -, hl02⟩ := hl
  have hY := Y_ge n k
  have hH := Y_le_horizon n es hk
  have hsp := span_nonneg n
  obtain ⟨huv, hv⟩ := Phase2.slot_lt hs hk
  have hZ := Z_eq n es k
  have hper := period_eq n
  rw [period_eq] at hH
  cases hst with
  | t02 hp hr ho =>
    have key : ¬(s.x20 = Z n es k - 1 ∧ s.x02 - s.x20 = 12 * (U es k : ℤ) + 1) := by
      rintro ⟨hc, ha⟩
      rcases Phase2.open02_turn hs hk (by omega) (by omega) (by omega) (by omega) ho with
        ⟨w, h⟩ | ⟨h, -⟩ <;> omega
    refine Phase2.fam_phase2 hk htok ?_ ?_ ?_ ?_ ?_ ?_ <;> dsimp only <;> omega
  | t01 hp ho =>
    have key : ¬(s.x01 + 1 - s.x10 = 12 * (V es k : ℤ) + 2) := by
      intro he
      rcases Phase2.open01_near hs hk (by omega) (by omega) (by omega) (by omega) ho with
        ⟨w, h⟩ | ⟨h1, h2, h3⟩ | ⟨w, h1, h2, h3, h4⟩ <;> omega
    refine Phase2.fam_phase2 hk htok ?_ ?_ ?_ ?_ ?_ ?_ <;> dsimp only <;> omega
  | t10 hp hr ho =>
    have key : ¬(s.x01 - (s.x10 + 1) ≤ 12 * (V es k : ℤ) - 1) := by
      intro he
      rcases Phase2.open01_near hs hk (by omega) (by omega) (by omega) (by omega) ho with
        ⟨w, h⟩ | ⟨h1, h2, h3⟩ | ⟨w, h1, h2, h3, h4⟩ <;> omega
    refine Phase2.fam_phase2 hk htok ?_ ?_ ?_ ?_ ?_ ?_ <;> dsimp only <;> omega
  | t12 hp ho =>
    have key : s.x12 ≤ Z n es k := by
      by_contra hne
      rcases Phase2.open12_turn hs hk (by omega) (by omega) (by omega) (by omega) ho with
        h | h | ⟨-, h⟩ <;> omega
    refine Phase2.fam_phase2 hk htok ?_ ?_ ?_ ?_ ?_ ?_ <;> dsimp only <;> omega
  | t21 hp hr ho =>
    have key1 : s.x12 = Z n es k + 1 := by
      rcases Phase2.open12_turn hs hk (by omega) (by omega) (by omega) (by omega) ho with
        h | h | ⟨h, -⟩ <;> omega
    have hc : s.x20 = Z n es k := by omega
    have hb : s.x01 - s.x10 = 12 * (V es k : ℤ) ∨ s.x01 - s.x10 = 12 * (V es k : ℤ) + 1 := by
      omega
    have key2 : s.x02 = Z n es k + 12 * (V es k : ℤ) + 1 := by
      rcases Phase2.open02_turn hs hk (by omega) (by omega) (by omega) (by omega) hl02 with
        ⟨w, h⟩ | ⟨-, h1, h2⟩ <;> omega
    have hvn := (sorted_lt n es hs hk).2
    refine Or.inr (Or.inr (Or.inl ⟨V es k, hvn, Or.inr ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, k + 1, hk, ?_,
      (tok_succ n es hs hk (V es k)).2 (Or.inr ⟨htok, rfl⟩)⟩))
    · simp only [Shifted]; omega
    · simp only [Near, g_eq]; omega
    · dsimp only; omega
    · dsimp only; omega
    · simp only [Near, g_eq]; omega
    · dsimp only; rw [hc]; exact passed_after_turn n es hs hk le_rfl (by omega)
  | t20 hp ho =>
    have key : s.x02 ≠ Z n es k + 12 * (U es k : ℤ) - 1 := by
      intro he
      rcases Phase2.open02_turn hs hk (by omega) (by omega) (by omega) (by omega) ho with
        ⟨w, h⟩ | ⟨-, h, -⟩ <;> omega
    refine Phase2.fam_phase2 hk htok ?_ ?_ ?_ ?_ ?_ ?_ <;> dsimp only <;> omega

/-- Every state of `phase2` can step. -/
theorem live_phase2 (hs : Sorted n es) {s : Cfg} (hw : Wf n es s) (hf : FamPhase2 n es s) :
    ∃ t, MStep n es sh s t := by
  obtain ⟨k, hk, htok, h21, h12a, h12b, h10, h01, h02⟩ := hf
  simp only [On, g_eq] at h01 h02
  obtain ⟨hw1, hw2, hw3, -, hw5, hw6, hw7, -, hw9, hw10, hw11, -⟩ := hw
  have hY := Y_ge n k
  have hH := Y_le_horizon n es hk
  have hsp := span_nonneg n
  obtain ⟨huv, hv⟩ := Phase2.slot_lt hs hk
  have hvn := (sorted_lt n es hs hk).2
  have hun : U es k < n := by omega
  have hZ := Z_eq n es k
  rw [period_eq] at hH
  rcases h02 with ⟨hc, ha⟩ | ⟨hc, hon⟩
  · -- thread 2 at the turn: up the band, the column, the band of plane 01, the row of plane 02
    by_cases h1 : s.x12 = Z n es k + 1
    · exact ⟨_, MStep.t21 s (by omega) (by rw [R2_eq]; omega) (open12_band (by omega))⟩
    by_cases h2 : s.x10 = s.x12 + 1
    · exact ⟨_, MStep.t12 s h2 (open12_col hk (by omega) (by omega) (by omega))⟩
    by_cases h3 : s.x01 - s.x10 = 12 * (V es k : ℤ) + 1
    · exact ⟨_, MStep.t10 s (by omega) (by rw [R1_eq]; omega)
        (open01_band hvn (by omega) (by omega) (Or.inl (by omega)))⟩
    by_cases h4 : s.x02 = s.x01
    · exact ⟨_, MStep.t02 s h4 (by rw [R0_eq]; omega)
        (open02_row hk (by omega) (by omega) (by omega))⟩
    rcases h01 with ⟨hb, hab⟩ | hon
    · exact ⟨_, MStep.t01 s (by omega) (open01_row hk hb (by omega) (by omega))⟩
    · exact ⟨_, MStep.t01 s (by omega)
        (open01_band hvn (by omega) (by omega) (Or.inr (by omega)))⟩
  · -- thread 2 below the turn: onto the turn, along band `u`, or thread 0 along the row
    by_cases h1 : s.x02 = Z n es k + 12 * (U es k : ℤ)
    · exact ⟨_, MStep.t20 s (by omega)
        (Phase2.band02_open (k := k) hun (by omega) (by omega) (Or.inl (by omega)))⟩
    by_cases h4 : s.x02 = s.x01
    · exact ⟨_, MStep.t02 s h4 (by rw [R0_eq]; omega)
        (Phase2.band02_open (k := k) hun (by omega) (by omega) (Or.inr (by omega)))⟩
    rcases h01 with ⟨hb, -⟩ | hon2
    · exact ⟨_, MStep.t01 s (by omega) (open01_row hk hb (by omega) (by omega))⟩
    · omega

end Minerva.Process.Deadlock.EntrySelection

/-- info: 'Minerva.Process.Deadlock.EntrySelection.closure_phase2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.closure_phase2

/-- info: 'Minerva.Process.Deadlock.EntrySelection.live_phase2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.live_phase2
