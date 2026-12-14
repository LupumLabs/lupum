import Minerva.Process.Deadlock.EntrySelection.SoundLaneLocal

/-!
# Entry selection: closure of `lane`

Helpers of `SoundLane`, in `Lane`: a `lane` state off the shifted part as facts on six counters
(`Ctx`), the families a step can land in (`fam_deg` .. `fam_turn`), one closure lemma per step
kind (`close02` .. `close20`), and `shift_target`: a shifted `lane` state is the target.

## Proof

A step that keeps the three leads within one of the band stays in `lane`; the six steps that push
a lead out land in `turn`, `detour`, `phase1`, `start` or `deg`, or are not enabled. The round
fixes the count of passed slots (`passed_before_turn`, `passed_after_turn`).
-/

namespace Minerva.Process.Deadlock.EntrySelection.Lane

variable (n : ℕ) (es : List (ℕ × ℕ)) {sh : Bool}

attribute [local irreducible] g span period horizon Y Z R0 R1 R2

/-- A `lane` state of the machine `sh` off the shifted part, at band `w` with `j` passed slots, as
facts on the six counters `(x02, x01, x10, x12, x21, x20) = (a', a, b, b', c, c')`. -/
def Ctx (sh : Bool) (w j : ℕ) (a' a b b' c c' : ℤ) : Prop :=
  (0 ≤ a ∧ a ≤ a' ∧ a' ≤ a + 1 ∧ a' ≤ R0 n es ∧ 0 ≤ b' ∧ b' ≤ b ∧ b ≤ b' + 1 ∧ b ≤ R1 n es ∧
      0 ≤ c' ∧ c' ≤ c ∧ c ≤ c' + 1 ∧ c ≤ R2 n es) ∧
    (Open01 n es sh a b ∧ Open12 n es b' c ∧ Open02 n es a' c') ∧
    w < n ∧ ¬Shifted n es sh w a ∧ Near w (a - b) ∧ (-1 ≤ b' - c ∧ b' - c ≤ 1) ∧
    Near w (a' - c') ∧ j ≤ es.length ∧ Passed n es c' j ∧ Tok es j w

/-! ## Landing in a family -/

private theorem fam_deg {a' a b b' c c' : ℤ}
    (h : a ≤ 0 ∨ R0 n es ≤ a ∨ b' ≤ 0 ∨ R1 n es ≤ b' ∨ c' ≤ 0 ∨ R2 n es ≤ c') :
    Fam n es sh ⟨a', a, b, b', c, c'⟩ :=
  Or.inl h

private theorem fam_start {a' a b b' c c' : ℤ} (h : a' ≤ 6 ∧ b ≤ 6 ∧ c ≤ 6) :
    Fam n es sh ⟨a', a, b, b', c, c'⟩ :=
  Or.inr (Or.inl h)

private theorem fam_lane {w j : ℕ} {a' a b b' c c' : ℤ} (hw : w < n) (hsh : ¬Shifted n es sh w a)
    (hx : a - b = 12 * (w : ℤ) - 1 ∨ a - b = 12 * (w : ℤ) ∨ a - b = 12 * (w : ℤ) + 1)
    (hy : -1 ≤ b' - c ∧ b' - c ≤ 1)
    (hz : a' - c' = 12 * (w : ℤ) - 1 ∨ a' - c' = 12 * (w : ℤ) ∨ a' - c' = 12 * (w : ℤ) + 1)
    (hj : j ≤ es.length) (hp : Passed n es c' j) (ht : Tok es j w) :
    Fam n es sh ⟨a', a, b, b', c, c'⟩ := by
  refine Or.inr (Or.inr (Or.inl ⟨w, hw, Or.inr ⟨hsh, ?_⟩, hy, ?_, j, hj, hp, ht⟩))
  · simp only [Near, g_eq]; exact hx
  · simp only [Near, g_eq]; exact hz

private theorem fam_lane_shift {w j : ℕ} {a' a b b' c c' : ℤ} (hw : w < n)
    (hsh : Shifted n es sh w a)
    (hb : b ≤ horizon n es) (hx : a - b = 12 * (w : ℤ) + 1 ∨ a - b = 12 * (w : ℤ) + 2)
    (hy : -1 ≤ b' - c ∧ b' - c ≤ 1)
    (hz : a' - c' = 12 * (w : ℤ) - 1 ∨ a' - c' = 12 * (w : ℤ) ∨ a' - c' = 12 * (w : ℤ) + 1)
    (hj : j ≤ es.length) (hp : Passed n es c' j) (ht : Tok es j w) :
    Fam n es sh ⟨a', a, b, b', c, c'⟩ := by
  refine Or.inr (Or.inr (Or.inl ⟨w, hw, Or.inl ⟨hsh, hb, ?_⟩, hy, ?_, j, hj, hp, ht⟩))
  · simp only [g_eq]; exact hx
  · simp only [Near, g_eq]; exact hz

private theorem fam_detour {k w : ℕ} {a' a b b' c c' : ℤ} (hk : k < es.length) (hw : w < n)
    (hu : w ≠ U es k) (ht : Tok es k w)
    (hx : a - b = 12 * (w : ℤ) - 1 ∨ a - b = 12 * (w : ℤ) ∨ a - b = 12 * (w : ℤ) + 1)
    (hc : c' = Y n k - 4) (h1 : Y n k - 4 + 12 * (w : ℤ) ≤ a')
    (h2 : a' ≤ Y n k + 12 * (w : ℤ) + 5) : Fam n es sh ⟨a', a, b, b', c, c'⟩ := by
  refine Or.inr (Or.inr (Or.inr (Or.inl ⟨k, hk, w, hw, hu, ht, Or.inl ?_, Or.inl ?_⟩)))
  · simp only [Near, g_eq]; exact hx
  · simp only [g_eq]; exact ⟨hc, h1, h2⟩

private theorem fam_phase1 {k : ℕ} {a' a b b' c c' : ℤ} (hk : k < es.length)
    (ht : Tok es k (U es k))
    (hb' : b' = Y n k)
    (hb : (b = Y n k ∧ (a - b = 12 * (U es k : ℤ) ∨ a - b = 12 * (U es k : ℤ) + 1)) ∨
      b = Y n k + 1)
    (hc1 : Y n k ≤ c) (hc2 : c ≤ Z n es k)
    (hz : a' - c' = 12 * (U es k : ℤ) ∨ a' - c' = 12 * (U es k : ℤ) + 1) :
    Fam n es sh ⟨a', a, b, b', c, c'⟩ := by
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, hk, ht, hb', ?_, hc1, hc2, ?_⟩))))
  · simp only [On, g_eq]; exact hb
  · simp only [On, g_eq]; exact hz

private theorem fam_turn {k w : ℕ} {a' a b b' c c' : ℤ} (hk : k < es.length) (hw : w < n)
    (hu : U es k ≤ w) (hv : w < V es k) (ht : Tok es k w)
    (hx : a - b = 12 * (w : ℤ) ∨ a - b = 12 * (w : ℤ) + 1) (hy : -1 ≤ b' - c ∧ b' - c ≤ 1)
    (hT : (c' = Z n es k ∧ Z n es k + 12 * (w : ℤ) + 2 ≤ a' ∧ a' ≤ Z n es k + 12 * (w : ℤ) + 5) ∨
      (a' = Z n es k + 12 * (w : ℤ) + 5 ∧ Z n es k + 1 ≤ c' ∧ c' ≤ Z n es k + 3)) :
    Fam n es sh ⟨a', a, b, b', c, c'⟩ := by
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    ⟨k, hk, w, hw, hu, hv, ht, ?_, hy, ?_⟩)))))
  · simp only [On, g_eq]; exact hx
  · simp only [g_eq]; exact hT

/-! ## Plane 01 lead at the band -/

/-- Off the rows of plane 01, the lead `a - b` of a lane state is on the band. -/
private theorem x_on (hn : 2 ≤ n) {w : ℕ} (hw : w < n) {a b : ℤ} (ho : Open01 n es sh a b)
    (hx : a - b = 12 * (w : ℤ) - 1 ∨ a - b = 12 * (w : ℤ) ∨ a - b = 12 * (w : ℤ) + 1)
    (hb : 10 ≤ b) (hbR : b < R1 n es) (hrow : ∀ k, k < es.length → b ≠ Y n k + 1) :
    a - b = 12 * (w : ℤ) ∨ a - b = 12 * (w : ℤ) + 1 := by
  rcases hx with hx | hx | hx
  · rcases p01_lo n es hn hw ho (Or.inl hx) (by omega) (by omega) hbR with
      hf | ⟨k, hk, hb', -, -⟩
    · unfold Fun01 at hf; omega
    · exact absurd hb' (hrow k hk)
  · exact Or.inl hx
  · exact Or.inr hx

/-! ## The six steps -/

/-- Thread 0 raises `x02`: the lead `z` leaves the band only onto the row, the detour row or the
ladder of a slot (`turn`, `detour`), or into the corner (`start`). -/
theorem close02 (hn : 2 ≤ n) (hs : Sorted n es) {w j : ℕ} {a' a b b' c c' : ℤ}
    (h : Ctx n es sh w j a' a b b' c c') (h1 : a' = a) (ho : Open02 n es (a' + 1) c') :
    Fam n es sh ⟨a' + 1, a, b, b', c, c'⟩ := by
  obtain ⟨hwf, ⟨ho1, -, ho3⟩, hwn, hsh, hx, hy, hz, hj, hp, htok⟩ := h
  simp only [Near, g_eq] at hx hz
  obtain ⟨hsp, hper, hH, hR0, hR1, hR2⟩ := nums n es (by omega)
  have hr := tok_round n es hs hp hj htok
  by_cases hz1 : a' - c' = 12 * (w : ℤ) + 1
  swap
  · exact fam_lane n es hwn hsh hx hy (by omega) hj hp htok
  by_cases hc0 : c' ≤ 0 ∨ R2 n es ≤ c'
  · exact fam_deg n es (by omega)
  rcases p02_hi n es hn hwn ho (by omega) (by omega) (by omega) with
    hf | ⟨k, hk, hc, hu, hv⟩ | ⟨k, hk, hu, hc⟩ | ⟨k, hk, hu, ha, hc⟩ | ⟨k, hk, hu, hv, ha, hc⟩
  · unfold Fun02 at hf
    exact fam_start n es (by omega)
  · obtain ⟨hY, hYk, hZ, hUV, hV⟩ := slot_facts n es hs hk
    have hY1 := Y_succ n k
    obtain rfl := passed_unique n es hj hk hp (passed_after_turn n es hs hk (by omega) (by omega))
    have ht := tok_before n es hs hk htok (by omega)
    have hx' := x_on n es hn hwn ho1 hx (by omega) (by omega) (fun k' hk' hb => by
      obtain ⟨-, -, hZ', hUV', hV'⟩ := slot_facts n es hs hk'
      rcases slot_cmp n k k' with rfl | h | h <;> omega)
    exact fam_turn n es hk hwn hu hv ht hx' hy (Or.inl ⟨hc, by omega, by omega⟩)
  · obtain ⟨hY, hYk, hZ, hUV, hV⟩ := slot_facts n es hs hk
    obtain rfl :=
      passed_unique n es hj hk.le hp (passed_before_turn n es hs hk (by omega) (by omega))
    exact fam_detour n es hk hwn (Ne.symm hu) htok hx hc (by omega) (by omega)
  · exfalso
    exact p02_blk n es hn hs hwn ho3 (by omega) (by omega)
      ⟨k, hk, hu, by omega, by simp only [g_eq]; omega, by simp only [g_eq]; omega⟩
  · obtain ⟨hY, hYk, hZ, hUV, hV⟩ := slot_facts n es hs hk
    have hY1 := Y_succ n k
    obtain rfl := passed_unique n es hj hk hp (passed_after_turn n es hs hk (by omega) (by omega))
    have ht := tok_before n es hs hk htok (by omega)
    have hx' := x_on n es hn hwn ho1 hx (by omega) (by omega) (fun k' hk' hb => by
      obtain ⟨-, -, hZ', hUV', hV'⟩ := slot_facts n es hs hk'
      rcases slot_cmp n k k' with rfl | h | h <;> omega)
    exact fam_turn n es hk hwn hu hv ht hx' hy (Or.inr ⟨by omega, by omega, by omega⟩)

/-- Thread 0 raises `x01`: the lead `x` leaves the band only into the shifted last band. -/
theorem close01 (hn : 2 ≤ n) (hs : Sorted n es) {w j : ℕ} {a' a b b' c c' : ℤ}
    (h : Ctx n es sh w j a' a b b' c c') (h1 : a' = a + 1) (ho : Open01 n es sh (a + 1) b) :
    Fam n es sh ⟨a', a + 1, b, b', c, c'⟩ := by
  obtain ⟨hwf, ⟨ho1, ho2, -⟩, hwn, hsh, hx, hy, hz, hj, hp, htok⟩ := h
  simp only [Near, g_eq] at hx hz
  obtain ⟨hsp, hper, hH, hR0, hR1, hR2⟩ := nums n es (by omega)
  have hYl := Y_ge n es.length
  by_cases hx1 : a - b = 12 * (w : ℤ) + 1
  · by_cases hb0 : b ≤ 0
    · exact fam_deg n es (by omega)
    rcases p01_hi n es hn hwn ho (by omega) (by omega) (by omega) with hsh' | ⟨k, hk, hb⟩
    · obtain ⟨hw1, ha1⟩ := shift_edge n es hsh' hsh
      exact fam_lane_shift n es hwn hsh' (by omega) (by omega) hy hz hj hp htok
    · exfalso
      obtain ⟨hY, hYk, hZ, hUV, hV⟩ := slot_facts n es hs hk
      rcases p12_neg n es ho2 (by omega) (by omega) (by omega) with
        hf | ⟨k', hk', hb', -⟩ | ⟨k', hk', hc, -⟩
      · unfold Fun12 at hf; omega
      · obtain ⟨-, -, hZ', hUV', hV'⟩ := slot_facts n es hs hk'
        rcases slot_cmp n k k' with rfl | h | h <;> omega
      · obtain ⟨-, -, hZ', hUV', hV'⟩ := slot_facts n es hs hk'
        rcases slot_cmp n k k' with rfl | h | h <;> omega
  · by_cases hsh' : Shifted n es sh w (a + 1)
    · obtain ⟨hw1, ha1⟩ := shift_edge n es hsh' hsh
      by_cases hxm : a - b = 12 * (w : ℤ) - 1
      · exfalso
        rcases p01_lo n es hn hwn ho1 (Or.inl hxm) (by omega) (by omega) (by omega) with
          hf | ⟨k, hk, hb, -, -⟩
        · unfold Fun01 at hf; omega
        · have := Y_le_horizon n es hk; omega
      · exact fam_lane_shift n es hwn hsh' (by omega) (by omega) hy hz hj hp htok
    · exact fam_lane n es hwn hsh' (by omega) hy hz hj hp htok

/-- Thread 1 raises `x10`: the lead `x` cannot leave the band below. -/
theorem close10 (hn : 2 ≤ n) {w j : ℕ} {a' a b b' c c' : ℤ}
    (h : Ctx n es sh w j a' a b b' c c') (h1 : b = b') (h2 : b' < R1 n es)
    (ho : Open01 n es sh a (b + 1)) : Fam n es sh ⟨a', a, b + 1, b', c, c'⟩ := by
  obtain ⟨hwf, ⟨ho1, -, -⟩, hwn, hsh, hx, hy, hz, hj, hp, htok⟩ := h
  simp only [Near, g_eq] at hx hz
  obtain ⟨hsp, hper, hH, hR0, hR1, hR2⟩ := nums n es (by omega)
  by_cases hx1 : a - b = 12 * (w : ℤ) - 1
  · by_cases ha0 : a ≤ 0
    · exact fam_deg n es (by omega)
    rcases p01_lo n es hn hwn ho (Or.inr (by omega)) (by omega) (by omega) (by omega) with
      hf | ⟨k, hk, hb, -, -⟩
    · unfold Fun01 at hf
      exact fam_start n es (by omega)
    · exfalso
      have hY := Y_ge n k
      rcases p01_lo n es hn hwn ho1 (Or.inl hx1) (by omega) (by omega) (by omega) with
        hf | ⟨k', hk', hb', -, -⟩
      · unfold Fun01 at hf; omega
      · rcases slot_cmp n k k' with rfl | h | h <;> omega
  · exact fam_lane n es hwn hsh (by omega) hy hz hj hp htok

/-- Thread 1 raises `x12`: the lead `y` cannot leave the band above, since band `w` would be
blocked under thread 0. -/
theorem close12 (hn : 2 ≤ n) (hs : Sorted n es) {w j : ℕ} {a' a b b' c c' : ℤ}
    (h : Ctx n es sh w j a' a b b' c c') (h1 : b = b' + 1) :
    Fam n es sh ⟨a', a, b, b' + 1, c, c'⟩ := by
  obtain ⟨hwf, ⟨ho1, -, ho3⟩, hwn, hsh, hx, hy, hz, hj, hp, htok⟩ := h
  simp only [Near, g_eq] at hx hz
  obtain ⟨hsp, hper, hH, hR0, hR1, hR2⟩ := nums n es (by omega)
  by_cases hy1 : b' - c = 1
  · by_cases ha0 : a ≤ 0
    · exact fam_deg n es (by omega)
    rcases p01_lo n es hn hwn ho1 (Or.inl (by omega)) (by omega) (by omega) (by omega) with
      hf | ⟨k, hk, hb, hu, -⟩
    · unfold Fun01 at hf
      exact fam_start n es (by omega)
    · exfalso
      exact p02_blk n es hn hs hwn ho3 (by omega) (by omega)
        ⟨k, hk, by omega, by omega, by simp only [g_eq]; omega, by simp only [g_eq]; omega⟩
  · exact fam_lane n es hwn hsh hx (by omega) hz hj hp htok

/-- Thread 2 raises `x21`: the lead `y` leaves the band below only onto the row of a slot whose
source holds the token (`phase1`). -/
theorem close21 (hn : 2 ≤ n) (hs : Sorted n es) {w j : ℕ} {a' a b b' c c' : ℤ}
    (h : Ctx n es sh w j a' a b b' c c') (h1 : c = c') (h2 : c' < R2 n es)
    (ho : Open12 n es b' (c + 1)) : Fam n es sh ⟨a', a, b, b', c + 1, c'⟩ := by
  obtain ⟨hwf, ⟨ho1, ho2, ho3⟩, hwn, hsh, hx, hy, hz, hj, hp, htok⟩ := h
  simp only [Near, g_eq] at hx hz
  obtain ⟨hsp, hper, hH, hR0, hR1, hR2⟩ := nums n es (by omega)
  have hYl := Y_ge n es.length
  have hr := tok_round n es hs hp hj htok
  by_cases hy1 : b' - c = -1
  · by_cases hb0 : b' ≤ 0
    · exact fam_deg n es (by omega)
    by_cases hcR : R2 n es ≤ c + 1
    · exfalso
      rcases p12_neg n es ho2 (by omega) (by omega) (by omega) with
        hf | ⟨k, hk, hb', -⟩ | ⟨k, hk, hc, -⟩
      · unfold Fun12 at hf; omega
      · obtain ⟨-, hYk, -⟩ := slot_facts n es hs hk; omega
      · obtain ⟨-, hYk, hZ, hUV, hV⟩ := slot_facts n es hs hk; omega
    rcases p12_neg n es ho (by omega) (by omega) (by omega) with
      hf | ⟨k, hk, hb', hc⟩ | ⟨k, hk, hc, hb'⟩
    · unfold Fun12 at hf
      exact fam_start n es (by omega)
    · obtain ⟨hY, hYk, hZ, hUV, hV⟩ := slot_facts n es hs hk
      obtain ⟨hU, hz'⟩ := p02_entry n es hn hs hwn hk ho3 (by omega) (by omega) (by omega)
      obtain rfl :=
        (passed_unique n es hj hk.le hp (passed_before_turn n es hs hk (by omega) (by omega))).symm
      subst hU
      refine fam_phase1 n es hk htok hb' ?_ (by omega) (by omega) (by omega)
      by_cases hb1 : b = Y n k + 1
      · exact Or.inr hb1
      · refine Or.inl ⟨by omega, ?_⟩
        refine x_on n es hn hwn ho1 hx (by omega) (by omega) (fun k' hk' hb'' => ?_)
        rcases slot_cmp n k k' with rfl | h | h <;> omega
    · exfalso
      obtain ⟨hY, hYk, hZ, hUV, hV⟩ := slot_facts n es hs hk
      rcases p12_neg n es ho2 (by omega) (by omega) (by omega) with
        hf | ⟨k', hk', hb'', -⟩ | ⟨k', hk', hc', -⟩
      · unfold Fun12 at hf; omega
      · obtain ⟨-, -, hZ', hUV', hV'⟩ := slot_facts n es hs hk'
        rcases slot_cmp n k k' with rfl | h | h <;> omega
      · obtain ⟨-, -, hZ', hUV', hV'⟩ := slot_facts n es hs hk'
        rcases slot_cmp n k k' with rfl | h | h <;> omega
  · exact fam_lane n es hwn hsh hx (by omega) hz hj hp htok

/-- Thread 2 raises `x20`: the lead `z` cannot leave the band below; the count of passed slots
grows and the token with it. -/
theorem close20 (hn : 2 ≤ n) (hs : Sorted n es) {w j : ℕ} {a' a b b' c c' : ℤ}
    (h : Ctx n es sh w j a' a b b' c c') (h1 : c = c' + 1) (ho : Open02 n es a' (c' + 1)) :
    Fam n es sh ⟨a', a, b, b', c, c' + 1⟩ := by
  obtain ⟨hwf, ⟨-, -, ho3⟩, hwn, hsh, hx, hy, hz, hj, hp, htok⟩ := h
  simp only [Near, g_eq] at hx hz
  obtain ⟨hsp, hper, hH, hR0, hR1, hR2⟩ := nums n es (by omega)
  have hr := tok_round n es hs hp hj htok
  by_cases hz1 : a' - c' = 12 * (w : ℤ) - 1
  · by_cases ha0 : a' ≤ 0
    · exact fam_deg n es (by omega)
    obtain ⟨k, hk, hc, -, -⟩ :=
      p02_lo n es hn hwn ho3 (Or.inl hz1) (by omega) (by omega) (by omega)
    obtain ⟨hY, hYk, hZ, hUV, hV⟩ := slot_facts n es hs hk
    obtain ⟨k', hk', hc', -, -⟩ :=
      p02_lo n es hn hwn ho (Or.inr (by omega)) (by omega) (by omega) (by omega)
    obtain ⟨-, -, hZ', hUV', hV'⟩ := slot_facts n es hs hk'
    exfalso
    rcases slot_cmp n k k' with rfl | h | h <;> omega
  · obtain ⟨j', hj', hp'⟩ := passed_exists n es hs (c' + 1)
    have hjj := passed_mono n es hp hp' hj (by omega)
    exact fam_lane n es hwn hsh hx hy (by omega) hj' hp' (tok_mono es hjj htok)

/-! ## The shifted part -/

/-- A shifted `lane` state is the target. -/
theorem shift_target (hn : 2 ≤ n) (hs : Sorted n es) {w : ℕ} {s : Cfg} (hw : Wf n es s)
    (hl : Legal n es sh s) (hsh : Shifted n es sh w s.x01) (hb : s.x10 ≤ horizon n es)
    (hx : s.x01 - s.x10 = g * w + 1 ∨ s.x01 - s.x10 = g * w + 2)
    (hy : -1 ≤ s.x12 - s.x21 ∧ s.x12 - s.x21 ≤ 1) (hz : Near w (s.x02 - s.x20)) :
    s = target n es := by
  obtain ⟨a', a, b, b', c, c'⟩ := s
  obtain ⟨-, ho2, -⟩ := hl
  simp only [Wf] at hw
  simp only [Shifted] at hsh
  simp only [Near, g_eq] at hx hz
  dsimp only at hb hy ho2
  obtain ⟨hsp, hper, hH, hR0, hR1, hR2⟩ := nums n es (by omega)
  have hYl := Y_ge n es.length
  have hy' : 0 ≤ b' - c := by
    by_contra hneg
    rcases p12_neg n es ho2 (by omega) (by omega) (by omega) with
      hf | ⟨k, hk, hb', -⟩ | ⟨k, hk, hc, -⟩
    · unfold Fun12 at hf; omega
    · have := Y_le_horizon n es hk; omega
    · obtain ⟨-, -, hZ, hUV, hV⟩ := slot_facts n es hs hk
      have := Y_le_horizon n es hk; omega
  unfold target
  congr 1 <;> omega

end Minerva.Process.Deadlock.EntrySelection.Lane

/-- info: 'Minerva.Process.Deadlock.EntrySelection.Lane.close02' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.Lane.close02

/-- info: 'Minerva.Process.Deadlock.EntrySelection.Lane.close01' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.Lane.close01

/-- info: 'Minerva.Process.Deadlock.EntrySelection.Lane.close10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.Lane.close10

/-- info: 'Minerva.Process.Deadlock.EntrySelection.Lane.close12' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.Lane.close12

/-- info: 'Minerva.Process.Deadlock.EntrySelection.Lane.close21' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.Lane.close21

/-- info: 'Minerva.Process.Deadlock.EntrySelection.Lane.close20' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.Lane.close20

/-- info: 'Minerva.Process.Deadlock.EntrySelection.Lane.shift_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.Lane.shift_target
