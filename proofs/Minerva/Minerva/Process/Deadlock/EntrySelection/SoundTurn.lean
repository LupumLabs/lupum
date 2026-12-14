import Minerva.Process.Deadlock.EntrySelection.InvBasic

/-!
# Entry selection: the family `turn`

`turn k w`: thread 0 turned onto row 02 of slot `k` from band `w` and comes back by the ladder.

## What the module owns

* `closure_turn`: a step from `turn` lands in `turn` or `lane w`.
* `live_turn`: every state of `turn` can step.

## Proof

In a `turn` state of slot `k` and band `w` (`Z = Z k`, `G = 12 w`) the counters of threads 1
and 2 lie in `[Z - 1, Z + 6]`, those of thread 0 in `[Z + G - 1, Z + G + 7]`, so a slot cell met
by a step belongs to slot `k` (`slot_eq`). Steps that keep the shape stay in `turn`; thread 2
leaves the turn at `(x02, x20) = (Z + G + 2, Z + 1)` or `(Z + G + 5, Z + 4)` onto band `w` of
plane 02 with `k + 1` slots passed (`lane`); every other step meets no cell
(`Turn.not_open02`, `Turn.not_open01`, `Turn.not_open12`). Liveness: thread 2 moves unless it
waits on row 02 at `x02 - Z - G ∈ {3, 4}` or in plane 12 at `x12 - x21 ≤ 0`; then thread 0 or
thread 1 moves.
-/

namespace Minerva.Process.Deadlock.EntrySelection

variable (n : ℕ) (es : List (ℕ × ℕ)) {sh : Bool}

namespace Turn

/-! ## Cells near the turn -/

/-- Plane 02 near the turn: offsets `G + 2 .. G + 5` at `x20 ∈ [Z + 1, Z + 3]` are no cell off
the ladder column. -/
private theorem not_open02 (hn : 2 ≤ n) (hs : Sorted n es) {k : ℕ} (hk : k < es.length) {w : ℕ}
    (hw : w < n) {a c : ℤ} (hc1 : Z n es k + 1 ≤ c) (hc2 : c ≤ Z n es k + 3)
    (hd1 : 12 * (w : ℤ) + 2 ≤ a - c) (hd2 : a - c ≤ 12 * (w : ℤ) + 5)
    (hl : a ≠ Z n es k + 12 * (w : ℤ) + 5) : ¬Open02 n es a c := by
  obtain ⟨hY, hYl, hZ, hUV, hVn⟩ := slot_facts n es hs hk
  obtain ⟨hsp, hper, hH, -⟩ := nums n es (by omega)
  unfold Open02 Cell02 Band02 Row02 Fun02 Detour02 Ladder02
  simp only [R0_eq, R2_eq, g_eq]
  rintro (h | h | h | h | ⟨w', hw', -, hd, -⟩ | ⟨k', hk', hc, -, -⟩ | ⟨-, -, h⟩ |
    ⟨k', hk', w', hw', -, h⟩ | ⟨k', hk', w', hw', -, -, ha, hc3, hc4⟩)
  · omega
  · omega
  · omega
  · omega
  · omega
  · have := Z_bounds n es hs hk'
    obtain rfl := slot_eq n (k := k) (k' := k') (by omega) (by omega)
    omega
  · omega
  · have hb : Y n k' - 5 ≤ c ∧ c ≤ Y n k' + 4 := by omega
    obtain rfl := slot_eq n (k := k) (k' := k') (by omega) (by omega)
    omega
  · have := Z_bounds n es hs hk'
    obtain rfl := slot_eq n (k := k) (k' := k') (by omega) (by omega)
    omega

/-- Plane 01 near the turn: offsets `G + 2` and `G - 1` at `x10 ∈ [Z - 1, Z + 7]` are no cell. -/
private theorem not_open01 (hn : 2 ≤ n) (hs : Sorted n es) {k : ℕ} (hk : k < es.length) {w : ℕ}
    (hw : w < n) {a b : ℤ} (hb1 : Z n es k - 1 ≤ b) (hb2 : b ≤ Z n es k + 7)
    (hd : a - b = 12 * (w : ℤ) + 2 ∨ a - b = 12 * (w : ℤ) - 1) : ¬Open01 n es sh a b := by
  obtain ⟨hY, hYl, hZ, hUV, hVn⟩ := slot_facts n es hs hk
  obtain ⟨hsp, hper, hH, -⟩ := nums n es (by omega)
  unfold Open01 Cell01 Band01 Row01 Fun01 Bump01
  simp only [R0_eq, R1_eq, g_eq]
  rintro (h | h | h | h | ⟨w', hw', -, ⟨-, h⟩ | ⟨⟨-, h⟩, -⟩⟩ | ⟨k', hk', hb, -, -⟩ | ⟨-, -, h⟩ |
    ⟨k', hk', w', hw', -, -, -, hb⟩)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · obtain rfl := slot_eq n (k := k) (k' := k') (by omega) (by omega)
    omega
  · omega
  · obtain rfl := slot_eq n (k := k) (k' := k') (by omega) (by omega)
    omega

/-- Plane 12 near the turn: offset `2` at `x21 ∈ [Z, Z + 4]` and offset `-2` at
`x21 ∈ [Z + 1, Z + 4]` are no cell. -/
private theorem not_open12 (hn : 2 ≤ n) (hs : Sorted n es) {k : ℕ} (hk : k < es.length) {b c : ℤ}
    (h : (b - c = 2 ∧ Z n es k ≤ c ∧ c ≤ Z n es k + 4) ∨
      (b - c = -2 ∧ Z n es k + 1 ≤ c ∧ c ≤ Z n es k + 4)) : ¬Open12 n es b c := by
  obtain ⟨hY, hYl, hZ, hUV, hVn⟩ := slot_facts n es hs hk
  obtain ⟨hsp, hper, hH, -⟩ := nums n es (by omega)
  unfold Open12 Cell12 Band12 Row12 Col12 Fun12 Lag12
  simp only [R1_eq, R2_eq]
  rintro (h' | h' | h' | h' | h' | ⟨k', hk', hb, -, -⟩ | ⟨k', hk', hc, -, hb⟩ | ⟨-, -, h'⟩ |
    ⟨k', hk', h1, h2, h3, -⟩)
  · omega
  · omega
  · omega
  · omega
  · omega
  · obtain rfl := slot_eq n (k := k) (k' := k') (by omega) (by omega)
    omega
  · have := Z_bounds n es hs hk'
    obtain rfl := slot_eq n (k := k) (k' := k') (by omega) (by omega)
    omega
  · omega
  · rcases h with ⟨h, h4, h5⟩ | ⟨h, -⟩
    · obtain rfl := slot_eq n (k := k) (k' := k') (by omega) (by omega)
      omega
    · omega

/-- No slot blocks a band of plane 02 at a round `x20 ≤ Z + 4` beyond `Z + G + 1`. -/
private theorem not_blocked (hn : 2 ≤ n) (hs : Sorted n es) {k : ℕ} (hk : k < es.length) {w : ℕ}
    {a c : ℤ} (ha : Z n es k + 2 ≤ a - 12 * (w : ℤ)) (hc : c ≤ Z n es k + 4) :
    ¬Blocked02 n es w a c := by
  obtain ⟨hY, hYl, hZ, hUV, hVn⟩ := slot_facts n es hs hk
  obtain ⟨hsp, hper, hH, -⟩ := nums n es (by omega)
  unfold Blocked02
  simp only [g_eq]
  rintro ⟨k', hk', -, h1, h2, -⟩
  obtain rfl := slot_eq n (k := k) (k' := k') (by omega) (by omega)
  omega

/-! ## Families of successors -/

/-- A `turn` state is in a family. -/
private theorem fam_turn {k : ℕ} (hk : k < es.length) {w : ℕ} (hw : w < n) (hUw : U es k ≤ w)
    (hwV : w < V es k) (htok : Tok es k w) {t : Cfg}
    (hx : t.x01 - t.x10 = 12 * (w : ℤ) ∨ t.x01 - t.x10 = 12 * (w : ℤ) + 1)
    (hy : -1 ≤ t.x12 - t.x21 ∧ t.x12 - t.x21 ≤ 1)
    (hT : (t.x20 = Z n es k ∧ Z n es k + 12 * (w : ℤ) + 2 ≤ t.x02 ∧
        t.x02 ≤ Z n es k + 12 * (w : ℤ) + 5) ∨
      (t.x02 = Z n es k + 12 * (w : ℤ) + 5 ∧ Z n es k + 1 ≤ t.x20 ∧ t.x20 ≤ Z n es k + 3)) :
    Fam n es sh t :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨k, hk, w, hw, hUw, hwV, htok, hx, hy, hT⟩)))))

/-- Thread 2 back on band `w` of plane 02 after the turn of slot `k`: `lane w`. -/
private theorem fam_lane (hn : 2 ≤ n) (hs : Sorted n es) {k : ℕ} (hk : k < es.length) {w : ℕ}
    (hw : w < n) (htok : Tok es k w) {t : Cfg}
    (hx : t.x01 - t.x10 = 12 * (w : ℤ) ∨ t.x01 - t.x10 = 12 * (w : ℤ) + 1)
    (hy : -1 ≤ t.x12 - t.x21 ∧ t.x12 - t.x21 ≤ 1) (hz : t.x02 - t.x20 = 12 * (w : ℤ) + 1)
    (hc1 : Z n es k ≤ t.x20) (hc2 : t.x20 ≤ Z n es k + 4)
    (ha : t.x01 ≤ Z n es k + 12 * (w : ℤ) + 5) : Fam n es sh t := by
  obtain ⟨hY, hYl, hZ, hUV, hVn⟩ := slot_facts n es hs hk
  obtain ⟨hsp, hper, hH, -⟩ := nums n es (by omega)
  refine Or.inr (Or.inr (Or.inl ⟨w, hw, Or.inr ⟨?_, ?_⟩, hy, ?_, k + 1, hk, ?_,
    tok_mono es (Nat.le_succ k) htok⟩))
  · rintro ⟨-, h⟩
    omega
  · unfold Near
    rw [g_eq]
    omega
  · unfold Near
    rw [g_eq]
    omega
  · exact passed_after_turn n es hs hk hc1 (by omega)

end Turn

/-! ## The family -/

open Turn in
/-- A step from `turn` lands in a family. -/
theorem closure_turn (hn : 2 ≤ n) (hs : Sorted n es) {s t : Cfg} (hw : Wf n es s)
    (hf : FamTurn n es s) (hst : MStep n es sh s t) : Fam n es sh t := by
  obtain ⟨k, hk, w, hwn, hUw, hwV, htok, hx, hy, hT⟩ := hf
  obtain ⟨-, hw2, hw3, -, -, hw6, hw7, -, -, hw10, hw11, -⟩ := hw
  obtain ⟨hY, hYl, hZ, hUV, hVn⟩ := slot_facts n es hs hk
  obtain ⟨hsp, hper, hH, -⟩ := nums n es (by omega)
  unfold On at hx
  simp only [g_eq] at hx hT
  cases hst with
  | t02 h1 h2 h3 =>
    rcases hT with hT | hT
    · refine fam_turn n es hk hwn hUw hwV htok ?_ ?_ ?_ <;> (try dsimp only) <;> omega
    · exact absurd h3 (not_open02 n es hn hs hk hwn (by omega) (by omega) (by omega)
        (by omega) (by omega))
  | t01 h1 h2 =>
    rcases hx with hx | hx
    · refine fam_turn n es hk hwn hUw hwV htok ?_ ?_ ?_ <;> (try dsimp only) <;> omega
    · exact absurd h2 (not_open01 n es hn hs hk hwn (by omega) (by omega) (by omega))
  | t10 h1 h2 h3 =>
    rcases hx with hx | hx
    · exact absurd h3 (not_open01 n es hn hs hk hwn (by omega) (by omega) (by omega))
    · refine fam_turn n es hk hwn hUw hwV htok ?_ ?_ ?_ <;> (try dsimp only) <;> omega
  | t12 h1 h2 =>
    by_cases hy1 : s.x12 - s.x21 = 1
    · exact absurd h2 (not_open12 n es hn hs hk (Or.inl ⟨by omega, by omega, by omega⟩))
    · refine fam_turn n es hk hwn hUw hwV htok ?_ ?_ ?_ <;> (try dsimp only) <;> omega
  | t21 h1 h2 h3 =>
    by_cases hy1 : s.x12 - s.x21 = -1
    · exact absurd h3 (not_open12 n es hn hs hk (Or.inr ⟨by omega, by omega, by omega⟩))
    · refine fam_turn n es hk hwn hUw hwV htok ?_ ?_ ?_ <;> (try dsimp only) <;> omega
  | t20 h1 h2 =>
    rcases hT with ⟨hc, ha1, ha2⟩ | ⟨ha, hc1, hc2⟩
    · by_cases h5 : s.x02 = Z n es k + 12 * (w : ℤ) + 2
      · refine fam_lane n es hn hs hk hwn htok ?_ ?_ ?_ ?_ ?_ ?_ <;> (try dsimp only) <;>
          omega
      by_cases h6 : s.x02 = Z n es k + 12 * (w : ℤ) + 5
      · refine fam_turn n es hk hwn hUw hwV htok ?_ ?_ ?_ <;> (try dsimp only) <;> omega
      · exact absurd h2 (not_open02 n es hn hs hk hwn (by omega) (by omega) (by omega)
          (by omega) (by omega))
    · by_cases h5 : s.x20 = Z n es k + 3
      · refine fam_lane n es hn hs hk hwn htok ?_ ?_ ?_ ?_ ?_ ?_ <;> (try dsimp only) <;>
          omega
      · refine fam_turn n es hk hwn hUw hwV htok ?_ ?_ ?_ <;> (try dsimp only) <;> omega

open Turn in
/-- Every state of `turn` can step. -/
theorem live_turn (hn : 2 ≤ n) (hs : Sorted n es) {s : Cfg} (hw : Wf n es s)
    (hf : FamTurn n es s) : ∃ t, MStep n es sh s t := by
  obtain ⟨k, hk, w, hwn, hUw, hwV, htok, hx, hy, hT⟩ := hf
  obtain ⟨-, hw2, hw3, -, -, hw6, hw7, -, -, hw10, hw11, -⟩ := hw
  obtain ⟨hY, hYl, hZ, hUV, hVn⟩ := slot_facts n es hs hk
  obtain ⟨hsp, hper, hH, -⟩ := nums n es (by omega)
  unfold On at hx
  simp only [g_eq] at hx hT
  have hR0 : s.x01 < R0 n es := by
    rw [R0_eq]
    omega
  have hR1 : s.x12 < R1 n es := by
    rw [R1_eq]
    omega
  have hR2 : s.x20 < R2 n es := by
    rw [R2_eq]
    omega
  -- threads 0 and 1
  have h01 : (s.x02 = s.x01 ∧ s.x20 = Z n es k ∧ s.x02 ≤ Z n es k + 12 * (w : ℤ) + 4) ∨
      (s.x02 = s.x01 + 1 ∧ s.x01 - s.x10 = 12 * (w : ℤ)) ∨
      (s.x10 = s.x12 ∧ s.x01 - s.x10 = 12 * (w : ℤ) + 1) ∨
      (s.x10 = s.x12 + 1 ∧ s.x12 - s.x21 ≤ 0) → ∃ t, MStep n es sh s t := by
    rintro (⟨h1, hc, ha⟩ | ⟨h1, hd⟩ | ⟨h1, hd⟩ | ⟨h1, hd⟩)
    · refine ⟨_, .t02 s h1 hR0 ?_⟩
      rw [hc]
      exact open02_row hk rfl (by omega) (by omega)
    · exact ⟨_, .t01 s h1 (open01_band hwn (by omega) (by omega)
        (by omega))⟩
    · exact ⟨_, .t10 s h1 hR1 (open01_band hwn (by omega) (by omega)
        (by omega))⟩
    · exact ⟨_, .t12 s h1 (open12_band (by omega))⟩
  -- thread 2
  by_cases h3 : s.x21 = s.x20 + 1
  · by_cases hb : s.x20 = Z n es k ∧
        (s.x02 = Z n es k + 12 * (w : ℤ) + 3 ∨ s.x02 = Z n es k + 12 * (w : ℤ) + 4)
    · exact h01 (by omega)
    refine ⟨_, .t20 s h3 ?_⟩
    rcases hT with ⟨hc, ha1, ha2⟩ | ⟨ha, hc1, hc2⟩
    · by_cases h5 : s.x02 = Z n es k + 12 * (w : ℤ) + 2
      · exact open02_band hwn (Or.inr (by omega)) (Or.inr (by omega))
          (not_blocked n es hn hs hk (by omega) (by omega))
      · have ha : s.x02 = Z n es k + 12 * (w : ℤ) + 5 := by omega
        rw [ha]
        exact open02_ladder hk hwn hUw hwV rfl (by omega) (by omega)
    · by_cases h5 : s.x20 = Z n es k + 3
      · exact open02_band hwn (Or.inr (by omega)) (Or.inr (by omega))
          (not_blocked n es hn hs hk (by omega) (by omega))
      · rw [ha]
        exact open02_ladder hk hwn hUw hwV rfl (by omega) (by omega)
  · by_cases hy1 : s.x12 - s.x21 = 1
    · exact ⟨_, .t21 s (by omega) hR2 (open12_band (by omega))⟩
    · exact h01 (by omega)

end Minerva.Process.Deadlock.EntrySelection

/-- info: 'Minerva.Process.Deadlock.EntrySelection.closure_turn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.closure_turn

/-- info: 'Minerva.Process.Deadlock.EntrySelection.live_turn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.live_turn
