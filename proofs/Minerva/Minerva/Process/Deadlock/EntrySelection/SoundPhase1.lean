import Minerva.Process.Deadlock.EntrySelection.InvBasic

/-!
# Entry selection: the family `phase1`

`phase1 k`: thread 1 waits at the entry of slot `k`, thread 2 runs row 12 with thread 0.

## What the module owns

* `closure_phase1`: a step from `phase1 k` lands in `phase1 k`, `phase2 k` or `lane (U k)`.
* `live_phase1`: every state of `phase1` can step.

## Proof

Localisation: the window `[Y - 4, Y + span + 4]` of a slot is shorter than the period, so near
the cells of `phase1` every slot shape belongs to slot `k` (`slot_eq`; `Phase1.cell01_entry` ..
`Phase1.not_blocked`). Closure: every step stays in `phase1 k`, except thread 1 leaving the entry
(to `lane u` at `x21 ∈ {Y, Y + 1}`, to `phase2 k` at `x21 = Z`) and thread 0 turning onto row 02
at `x20 = Z` (to `phase2 k`). Liveness: an explicit open step in each case.
-/

namespace Minerva.Process.Deadlock.EntrySelection

variable (n : ℕ) (es : List (ℕ × ℕ)) {sh : Bool}

namespace Phase1

/-! ## Localisation at slot `k` -/

/-- Plane 01 at the entry `b = Y`, below the shifted region: a band cell. -/
private theorem cell01_entry (hn : 2 ≤ n) {k : ℕ} (hk : k < es.length) {a : ℤ}
    (ha : a < horizon n es + span n + 1) (h : Cell01 n es sh a (Y n k)) :
    ∃ w : ℕ, a - Y n k = 12 * (w : ℤ) ∨ a - Y n k = 12 * (w : ℤ) + 1 := by
  have hY := Y_ge n k
  obtain ⟨hsp, hper, -⟩ := nums n es (by omega)
  unfold Cell01 Band01 Row01 Fun01 Bump01 at h
  rw [g_eq] at h
  rcases h with ⟨w, -, -, ⟨-, hd⟩ | ⟨⟨-, hsh⟩, -⟩⟩ | ⟨k', -, hb, -⟩ | ⟨-, -, hb⟩ |
      ⟨k', -, w, -, -, -, -, hb⟩
  · exact ⟨w, hd⟩
  · omega
  · obtain rfl := slot_eq n (k := k) (k' := k') (by omega) (by omega)
    omega
  · omega
  · obtain rfl := slot_eq n (k := k) (k' := k') (by omega) (by omega)
    omega

/-- Plane 01 at `b = Y + 1`, with `a` at most two below band `u` and below the shifted region:
at or after the start of row 01 of slot `k`. -/
private theorem cell01_row (hn : 2 ≤ n) {k : ℕ} (hk : k < es.length) {a : ℤ}
    (ha1 : Y n k + 12 * (U es k : ℤ) - 2 ≤ a) (ha2 : a < horizon n es + span n + 1)
    (h : Cell01 n es sh a (Y n k + 1)) : Y n k + 12 * (U es k : ℤ) + 1 ≤ a := by
  have hY := Y_ge n k
  obtain ⟨hsp, hper, -⟩ := nums n es (by omega)
  unfold Cell01 Band01 Row01 Fun01 Bump01 at h
  rw [g_eq] at h
  rcases h with ⟨w, -, -, ⟨-, hd⟩ | ⟨⟨-, hsh⟩, -⟩⟩ | ⟨k', -, hb, hr, -⟩ | ⟨-, -, hb⟩ |
      ⟨k', -, w, -, -, -, -, hb⟩
  · omega
  · omega
  · obtain rfl := slot_eq n (k := k) (k' := k') (by omega) (by omega)
    omega
  · omega
  · obtain rfl := slot_eq n (k := k) (k' := k') (by omega) (by omega)
    omega

/-- Plane 12 at `b = Y + 1` along row 12 of slot `k`: the band or the column of slot `k`. -/
private theorem cell12_above (hn : 2 ≤ n) (hs : Sorted n es) {k : ℕ} (hk : k < es.length) {c : ℤ}
    (hc1 : Y n k ≤ c) (hc2 : c ≤ Z n es k) (h : Cell12 n es (Y n k + 1) c) :
    c = Y n k ∨ c = Y n k + 1 ∨ c = Z n es k := by
  obtain ⟨hY, -, hZ, hUV, hVn⟩ := slot_facts n es hs hk
  obtain ⟨hsp, hper, -⟩ := nums n es (by omega)
  unfold Cell12 Band12 Row12 Col12 Fun12 Lag12 at h
  rcases h with hb | ⟨k', -, hb, -, -⟩ | ⟨k', hk', hc, -, -⟩ | ⟨-, -, hf⟩ | ⟨k', -, -, -, hl, -⟩
  · omega
  · obtain rfl := slot_eq n (k := k) (k' := k') (by omega) (by omega)
    omega
  · obtain ⟨hz1, hz2⟩ := Z_bounds n es hs hk'
    obtain rfl := slot_eq n (k := k) (k' := k') (by omega) (by omega)
    exact Or.inr (Or.inr hc)
  · omega
  · omega

/-- Plane 12 has no cell just past the end of row 12 of slot `k`. -/
private theorem cell12_end (hn : 2 ≤ n) (hs : Sorted n es) {k : ℕ} (hk : k < es.length)
    (h : Cell12 n es (Y n k) (Z n es k + 1)) : False := by
  obtain ⟨hY, -, hZ, hUV, hVn⟩ := slot_facts n es hs hk
  obtain ⟨hsp, hper, -⟩ := nums n es (by omega)
  unfold Cell12 Band12 Row12 Col12 Fun12 Lag12 at h
  rcases h with hb | ⟨k', -, hb, -, hr⟩ | ⟨k', hk', hc, hb1, hb2⟩ | ⟨-, -, hf⟩ |
      ⟨k', -, -, -, hl, -⟩
  · omega
  · obtain rfl := slot_eq n (k := k) (k' := k') (by omega) (by omega)
    omega
  · obtain ⟨hz1, hz2⟩ := Z_bounds n es hs hk'
    obtain rfl := slot_eq n (k := k) (k' := k') (by omega) (by omega)
    omega
  · omega
  · omega

/-- Plane 02 at rounds `[Y - 1, Z]` of slot `k`, with lead within two of band `u`: band `u`, or
row 02 of slot `k`. -/
private theorem cell02_near (hn : 2 ≤ n) (hs : Sorted n es) {k : ℕ} (hk : k < es.length) {a c : ℤ}
    (hc1 : Y n k - 1 ≤ c) (hc2 : c ≤ Z n es k) (hd1 : 12 * (U es k : ℤ) - 1 ≤ a - c)
    (hd2 : a - c ≤ 12 * (U es k : ℤ) + 2) (h : Cell02 n es a c) :
    (a - c = 12 * (U es k : ℤ) ∨ a - c = 12 * (U es k : ℤ) + 1) ∨
      (c = Z n es k ∧ Z n es k + 12 * (U es k : ℤ) + 1 ≤ a) := by
  obtain ⟨hY, -, hZ, hUV, hVn⟩ := slot_facts n es hs hk
  obtain ⟨hsp, hper, -⟩ := nums n es (by omega)
  unfold Cell02 Band02 Row02 Fun02 Detour02 Ladder02 at h
  rw [g_eq] at h
  rcases h with ⟨w, -, -, hd, -⟩ | ⟨k', hk', hc, hr, -⟩ | ⟨-, -, hf⟩ | ⟨k', -, w, -, hU, hd⟩ |
      ⟨k', hk', w, -, -, -, -, hl1, hl2⟩
  · left
    omega
  · obtain ⟨hz1, hz2⟩ := Z_bounds n es hs hk'
    obtain rfl := slot_eq n (k := k) (k' := k') (by omega) (by omega)
    exact Or.inr ⟨hc, by omega⟩
  · omega
  · rcases hd with ⟨hc, -, -⟩ | ⟨ha, hc3, hc4⟩
    · obtain rfl := slot_eq n (k := k) (k' := k') (by omega) (by omega)
      omega
    · obtain rfl := slot_eq n (k := k) (k' := k') (by omega) (by omega)
      omega
  · obtain ⟨hz1, hz2⟩ := Z_bounds n es hs hk'
    obtain rfl := slot_eq n (k := k) (k' := k') (by omega) (by omega)
    omega

/-- Band `u` of plane 02 is not blocked at rounds `[Y - 1, Z]` of slot `k`: other slots are
far, and slot `k` does not block its own source band. -/
private theorem not_blocked (hn : 2 ≤ n) (hs : Sorted n es) {k : ℕ} (hk : k < es.length) {a c : ℤ}
    (hc1 : Y n k - 1 ≤ c) (hc2 : c ≤ Z n es k) (hd : 12 * (U es k : ℤ) ≤ a - c) :
    ¬Blocked02 n es (U es k) a c := by
  rintro ⟨k', -, hU, h1, h2, -⟩
  obtain ⟨hY, -, hZ, hUV, hVn⟩ := slot_facts n es hs hk
  obtain ⟨hsp, hper, -⟩ := nums n es (by omega)
  rw [g_eq] at h2
  obtain rfl := slot_eq n (k := k) (k' := k') (by omega) (by omega)
  exact hU rfl

/-! ## Landing families -/

private theorem fam_lane {t : Cfg} (h : FamLane n es sh t) : Fam n es sh t :=
  Or.inr (Or.inr (Or.inl h))

private theorem fam_phase1 {t : Cfg} (h : FamPhase1 n es t) : Fam n es sh t :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))

private theorem fam_phase2 {t : Cfg} (h : FamPhase2 n es t) : Fam n es sh t :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))

/-! ## Closure, one lemma per step kind -/

/-- Thread 0 raises `x02`: band `u`, or row 02 at `x20 = Z`, which leads to `phase2`. -/
private theorem close02 (hn : 2 ≤ n) (hs : Sorted n es) {s : Cfg} (hw : Wf n es s)
    (hf : FamPhase1 n es s) (he : s.x02 = s.x01) (ho : Open02 n es (s.x02 + 1) s.x20) :
    Fam n es sh { s with x02 := s.x02 + 1 } := by
  obtain ⟨k, hk, ht, h12, h10, hc1, hc2, h02⟩ := hf
  obtain ⟨hY, hYl, hZ, hUV, hVn⟩ := slot_facts n es hs hk
  obtain ⟨hsp, hper, hH, hR0, hR1, hR2⟩ := nums n es (by omega)
  obtain ⟨-, -, -, -, -, -, -, -, -, hw20, hw21, -⟩ := hw
  have hb : (s.x10 = Y n k ∧ (s.x01 - s.x10 = 12 * (U es k : ℤ) ∨
      s.x01 - s.x10 = 12 * (U es k : ℤ) + 1)) ∨ s.x10 = Y n k + 1 := h10
  have hz : s.x02 - s.x20 = 12 * (U es k : ℤ) ∨ s.x02 - s.x20 = 12 * (U es k : ℤ) + 1 := h02
  have hcell := cell02_of_open ho (by omega) (by omega) (by omega) (by omega)
  rcases cell02_near n es hn hs hk (by omega) (by omega) (by omega) (by omega) hcell with
    hd | ⟨hcz, hr⟩
  · exact fam_phase1 n es ⟨k, hk, ht, h12, h10, hc1, hc2, hd⟩
  · refine fam_phase2 n es ⟨k, hk, ht, ?_, ?_, ?_, ?_, Or.inl ⟨?_, ?_⟩, Or.inl ⟨?_, ?_⟩⟩
    all_goals (try dsimp only); (try rw [g_eq]); omega

/-- Thread 0 raises `x01`: along band `u` at the entry, or along row 01. -/
private theorem close01 (hn : 2 ≤ n) (hs : Sorted n es) {s : Cfg} (hf : FamPhase1 n es s)
    (ho : Open01 n es sh (s.x01 + 1) s.x10) :
    Fam n es sh { s with x01 := s.x01 + 1 } := by
  obtain ⟨k, hk, ht, h12, h10, hc1, hc2, h02⟩ := hf
  rcases h10 with ⟨hb, hon⟩ | hb
  · obtain ⟨hY, hYl, hZ, hUV, hVn⟩ := slot_facts n es hs hk
    obtain ⟨hsp, hper, hH, hR0, hR1, hR2⟩ := nums n es (by omega)
    have hon' : s.x01 - s.x10 = 12 * (U es k : ℤ) ∨ s.x01 - s.x10 = 12 * (U es k : ℤ) + 1 :=
      hon
    rw [hb] at ho
    have hcell := cell01_of_open ho (by omega) (by omega) (by omega) (by omega)
    obtain ⟨w, hd⟩ := cell01_entry n es hn hk (by omega) hcell
    refine fam_phase1 n es ⟨k, hk, ht, h12, Or.inl ⟨hb, ?_⟩, hc1, hc2, h02⟩
    show s.x01 + 1 - s.x10 = 12 * (U es k : ℤ) ∨ s.x01 + 1 - s.x10 = 12 * (U es k : ℤ) + 1
    omega
  · exact fam_phase1 n es ⟨k, hk, ht, h12, Or.inr hb, hc1, hc2, h02⟩

/-- Thread 1 raises `x10`: it steps off the entry onto row 01. -/
private theorem close10 {s : Cfg} (hf : FamPhase1 n es s) (he : s.x10 = s.x12) :
    Fam n es sh { s with x10 := s.x10 + 1 } := by
  obtain ⟨k, hk, ht, h12, -, hc1, hc2, h02⟩ := hf
  exact fam_phase1 n es
    ⟨k, hk, ht, h12, Or.inr (show s.x10 + 1 = Y n k + 1 by omega), hc1, hc2, h02⟩

/-- Thread 1 raises `x12`: back to `lane u` at the start of the row, `phase2` at its end. -/
private theorem close12 (hn : 2 ≤ n) (hs : Sorted n es) {s : Cfg} (hw : Wf n es s)
    (hl : Legal n es sh s) (hf : FamPhase1 n es s) (he : s.x10 = s.x12 + 1)
    (ho : Open12 n es (s.x12 + 1) s.x21) : Fam n es sh { s with x12 := s.x12 + 1 } := by
  obtain ⟨k, hk, ht, h12, -, hc1, hc2, h02⟩ := hf
  obtain ⟨hY, hYl, hZ, hUV, hVn⟩ := slot_facts n es hs hk
  obtain ⟨hsp, hper, hH, hR0, hR1, hR2⟩ := nums n es (by omega)
  obtain ⟨-, hw01, hw02, -, -, -, -, -, -, hw20, hw21, -⟩ := hw
  have hz : s.x02 - s.x20 = 12 * (U es k : ℤ) ∨ s.x02 - s.x20 = 12 * (U es k : ℤ) + 1 := h02
  have hb : s.x10 = Y n k + 1 := by omega
  rw [h12] at ho
  have hcell := cell12_of_open ho (by omega) (by omega) (by omega) (by omega)
  have hc : s.x21 ≤ Y n k + 1 ∨ s.x21 = Z n es k := by
    rcases cell12_above n es hn hs hk hc1 hc2 hcell with h | h | h <;> omega
  rcases hc with hc | hc
  · have h01 := hl.1
    rw [hb] at h01
    have hcell1 := cell01_of_open h01 (by omega) (by omega) (by omega) (by omega)
    have ha := cell01_row n es hn hk (by omega) (by omega) hcell1
    refine fam_lane n es ⟨U es k, by omega, Or.inr ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, k, hk.le,
      passed_before_turn n es hs hk (c := s.x20) (by omega) (by omega), ht⟩
    · rintro ⟨-, h⟩
      dsimp only at h
      omega
    all_goals (try dsimp only [Near]); (try rw [g_eq]); omega
  · have h20 : (s.x20 = Z n es k ∧ Z n es k + g * U es k ≤ s.x02) ∨
        (s.x20 = Z n es k - 1 ∧ On (U es k) (s.x02 - s.x20)) := by
      rw [g_eq]
      unfold On
      rw [g_eq]
      omega
    refine fam_phase2 n es ⟨k, hk, ht, hc, ?_, ?_, ?_, Or.inl ⟨?_, ?_⟩, h20⟩
    all_goals (try dsimp only); (try rw [g_eq]); omega

/-- Thread 2 raises `x21` along row 12; past its end there is no cell. -/
private theorem close21 (hn : 2 ≤ n) (hs : Sorted n es) {s : Cfg} (hf : FamPhase1 n es s)
    (ho : Open12 n es s.x12 (s.x21 + 1)) :
    Fam n es sh { s with x21 := s.x21 + 1 } := by
  obtain ⟨k, hk, ht, h12, h10, hc1, hc2, h02⟩ := hf
  obtain ⟨hY, hYl, hZ, hUV, hVn⟩ := slot_facts n es hs hk
  obtain ⟨hsp, hper, hH, hR0, hR1, hR2⟩ := nums n es (by omega)
  rcases lt_or_eq_of_le hc2 with hc | hc
  · exact fam_phase1 n es ⟨k, hk, ht, h12, h10, by dsimp only; omega, by dsimp only; omega,
      h02⟩
  · rw [h12, hc] at ho
    have hcell := cell12_of_open ho (by omega) (by omega) (by omega) (by omega)
    exact (cell12_end n es hn hs hk hcell).elim

/-- Thread 2 raises `x20`: band `u` of plane 02; one below the band there is no cell. -/
private theorem close20 (hn : 2 ≤ n) (hs : Sorted n es) {s : Cfg} (hw : Wf n es s)
    (hf : FamPhase1 n es s) (he : s.x21 = s.x20 + 1) (ho : Open02 n es s.x02 (s.x20 + 1)) :
    Fam n es sh { s with x20 := s.x20 + 1 } := by
  obtain ⟨k, hk, ht, h12, h10, hc1, hc2, h02⟩ := hf
  obtain ⟨hY, hYl, hZ, hUV, hVn⟩ := slot_facts n es hs hk
  obtain ⟨hsp, hper, hH, hR0, hR1, hR2⟩ := nums n es (by omega)
  obtain ⟨-, hw01, hw02, -, -, -, -, -, -, hw20, hw21, -⟩ := hw
  have hz : s.x02 - s.x20 = 12 * (U es k : ℤ) ∨ s.x02 - s.x20 = 12 * (U es k : ℤ) + 1 := h02
  have hcell := cell02_of_open ho (by omega) (by omega) (by omega) (by omega)
  rcases cell02_near n es hn hs hk (by omega) (by omega) (by omega) (by omega) hcell with
    hd | ⟨hcz, hr⟩
  · exact fam_phase1 n es ⟨k, hk, ht, h12, h10, hc1, hc2, hd⟩
  · omega

end Phase1

/-- A step from `phase1` lands in a family. -/
theorem closure_phase1 (hn : 2 ≤ n) (hs : Sorted n es) {s t : Cfg} (hw : Wf n es s)
    (hl : Legal n es sh s) (hf : FamPhase1 n es s) (hst : MStep n es sh s t) : Fam n es sh t := by
  cases hst with
  | t02 he _ ho => exact Phase1.close02 n es hn hs hw hf he ho
  | t01 _ ho => exact Phase1.close01 n es hn hs hf ho
  | t10 he _ _ => exact Phase1.close10 n es hf he
  | t12 he ho => exact Phase1.close12 n es hn hs hw hl hf he ho
  | t21 _ _ ho => exact Phase1.close21 n es hn hs hf ho
  | t20 he ho => exact Phase1.close20 n es hn hs hw hf he ho

/-- Every state of `phase1` can step. -/
theorem live_phase1 (hn : 2 ≤ n) (hs : Sorted n es) {s : Cfg} (hw : Wf n es s)
    (hl : Legal n es sh s) (hf : FamPhase1 n es s) : ∃ t, MStep n es sh s t := by
  obtain ⟨k, hk, ht, h12, h10, hc1, hc2, h02⟩ := hf
  obtain ⟨hY, hYl, hZ, hUV, hVn⟩ := slot_facts n es hs hk
  obtain ⟨hsp, hper, hH, hR0, hR1, hR2⟩ := nums n es (by omega)
  obtain ⟨-, hw01, hw02, -, -, -, -, -, -, hw20, hw21, -⟩ := hw
  have hb : (s.x10 = Y n k ∧ (s.x01 - s.x10 = 12 * (U es k : ℤ) ∨
      s.x01 - s.x10 = 12 * (U es k : ℤ) + 1)) ∨ s.x10 = Y n k + 1 := h10
  have hz : s.x02 - s.x20 = 12 * (U es k : ℤ) ∨ s.x02 - s.x20 = 12 * (U es k : ℤ) + 1 := h02
  -- thread 1 leaves the entry: band of plane 12 at the start of row 12, column at its end
  by_cases r1 : s.x10 = Y n k + 1 ∧ (s.x21 ≤ Y n k + 1 ∨ s.x21 = Z n es k)
  · obtain ⟨hb1, hc⟩ := r1
    refine ⟨_, MStep.t12 s (by omega) ?_⟩
    rw [h12]
    rcases hc with hc | hc
    · exact open12_band (by omega)
    · exact open12_col hk hc (by omega) (by omega)
  -- thread 1 steps onto row 01
  by_cases r2 : s.x10 = Y n k ∧ s.x01 - Y n k = 12 * (U es k : ℤ) + 1
  · refine ⟨_, MStep.t10 s (by omega) (by omega) ?_⟩
    exact open01_row hk (by omega) (by omega) (by omega)
  -- thread 2 along row 12
  by_cases r3 : s.x21 = s.x20 ∧ s.x21 < Z n es k
  · refine ⟨_, MStep.t21 s r3.1 (by omega) ?_⟩
    exact open12_row hk h12 (by omega) (by omega)
  -- thread 2 back onto band `u` of plane 02
  by_cases r4 : s.x21 = s.x20 + 1 ∧ s.x02 - s.x20 = 12 * (U es k : ℤ) + 1
  · refine ⟨_, MStep.t20 s r4.1 ?_⟩
    exact open02_band (w := U es k) (by omega) (by omega) (by omega)
      (Phase1.not_blocked n es hn hs hk (by omega) (by omega) (by omega))
  -- thread 0 along band `u` of plane 02, or onto row 02 at the turn
  by_cases r5 : s.x02 = s.x01 ∧ (s.x02 - s.x20 = 12 * (U es k : ℤ) ∨ s.x20 = Z n es k)
  · refine ⟨_, MStep.t02 s r5.1 (by omega) ?_⟩
    by_cases h0 : s.x02 - s.x20 = 12 * (U es k : ℤ)
    · exact open02_band (w := U es k) (by omega) (by omega) (by omega)
        (Phase1.not_blocked n es hn hs hk (by omega) (by omega) (by omega))
    · exact open02_row hk (by omega) (by omega) (by omega)
  -- thread 0 along band `u` of plane 01 at the entry, or along row 01
  by_cases r6 : s.x02 = s.x01 + 1 ∧ ((s.x10 = Y n k ∧ s.x01 - Y n k = 12 * (U es k : ℤ)) ∨
      (s.x10 = Y n k + 1 ∧ s.x01 ≤ Y n k + 12 * (V es k : ℤ) + 1))
  · refine ⟨_, MStep.t01 s r6.1 ?_⟩
    rcases r6.2 with ⟨hb0, ha⟩ | ⟨hb1, ha⟩
    · exact open01_band (w := U es k) (by omega) (by omega) (by omega) (by omega)
    · have h01 := hl.1
      rw [hb1] at h01
      have hrow := Phase1.cell01_row n es hn hk (by omega) (by omega)
        (cell01_of_open h01 (by omega) (by omega) (by omega) (by omega))
      exact open01_row hk hb1 (by omega) (by omega)
  exfalso
  omega

end Minerva.Process.Deadlock.EntrySelection

/-- info: 'Minerva.Process.Deadlock.EntrySelection.closure_phase1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.closure_phase1

/-- info: 'Minerva.Process.Deadlock.EntrySelection.live_phase1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.live_phase1
