import Minerva.Process.Deadlock.EntrySelection.InvBasic

/-!
# Entry selection: the family `start`

The corner: `x02`, `x10` and `x21` at most `6`.

## What the module owns

* `closure_start`: a step from `start` lands in `start`, `lane 0` or `deg`.
* `live_start`: every state of `start` can step.

## Proof

In the corner every slot is far away (`Y n k ≥ 14`), so the three cells do not depend on the
instance: band `0`, the free lines and the `Fun` triangles (`Start.Corner01` .. `Corner02`). A
step out of the corner is the step of thread 0 onto `(7, 6, 6, 6, 6, 6)`, which is lane `0`, or
lands in `deg`. Liveness is one `omega` call on the corner cells.
-/

namespace Minerva.Process.Deadlock.EntrySelection

variable (n : ℕ) (es : List (ℕ × ℕ)) {sh : Bool}

namespace Start

/-! ## The cells in the corner -/

/-- Plane 01 in the corner: the free lines, band `0` and `Fun01`. -/
def Corner01 (a b : ℤ) : Prop := a ≤ 0 ∨ b ≤ 0 ∨ a - b = 0 ∨ a - b = 1 ∨ (1 ≤ a ∧ a < b ∧ b ≤ 5)

/-- Plane 12 in the corner: the free lines, band `0` and `Fun12`. -/
def Corner12 (b c : ℤ) : Prop := b ≤ 0 ∨ c ≤ 0 ∨ b - c = 0 ∨ b - c = 1 ∨ (1 ≤ b ∧ b < c ∧ c ≤ 5)

/-- Plane 02 in the corner: the free lines, band `0` and `Fun02`. -/
def Corner02 (a c : ℤ) : Prop :=
  a ≤ 0 ∨ c ≤ 0 ∨ a - c = 0 ∨ a - c = 1 ∨ (1 ≤ c ∧ 2 ≤ a - c ∧ a ≤ 6)

/-- Plane 01 below `7`: band `0`, the free lines and `Fun01`. -/
private theorem open01_corner (hn : 1 ≤ n) {a b : ℤ} (ha : a ≤ 7) (hb : b ≤ 7) :
    Open01 n es sh a b ↔ Corner01 a b := by
  have hH := horizon_ge n es
  have hM := span_nonneg n
  have hY := Y_ge n
  unfold Corner01 Open01 Cell01 Band01 Shifted Row01 Fun01 Bump01
  rw [R0_eq, R1_eq, g_eq]
  constructor
  · rintro (h | h | h | h | ⟨w, _, hw0, h⟩ | ⟨k, _, h, _⟩ | h | ⟨k, _, w, _, _, _, h, _⟩)
    · omega
    · omega
    · omega
    · omega
    · have := hY 0
      omega
    · have := hY k
      omega
    · omega
    · have := hY k
      omega
  · rintro (h | h | h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨0, hn, Or.inl rfl, Or.inl ⟨fun h => by omega, by omega⟩⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨0, hn, Or.inl rfl, Or.inl ⟨fun h => by omega, by omega⟩⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))

/-- Plane 12 below `7`: band `0`, the free lines and `Fun12`. -/
private theorem open12_corner (hs : Sorted n es) {b c : ℤ} (hb : b ≤ 7) (hc : c ≤ 7) :
    Open12 n es b c ↔ Corner12 b c := by
  have hH := horizon_ge n es
  have hY := Y_ge n
  unfold Corner12 Open12 Cell12 Band12 Row12 Col12 Fun12 Lag12
  rw [R1_eq, R2_eq]
  constructor
  · rintro (h | h | h | h | h | ⟨k, _, h, _⟩ | ⟨k, hk, h, _⟩ | h | ⟨k, _, h, _⟩)
    · omega
    · omega
    · omega
    · omega
    · omega
    · have := hY k
      omega
    · have := (Z_bounds n es hs hk).1
      have := hY k
      omega
    · omega
    · have := hY k
      omega
  · rintro (h | h | h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))

/-- Plane 02 below `7`: band `0`, the free lines and `Fun02`. -/
private theorem open02_corner (hn : 1 ≤ n) (hs : Sorted n es) {a c : ℤ} (ha : a ≤ 7) (hc : c ≤ 7) :
    Open02 n es a c ↔ Corner02 a c := by
  have hH := horizon_ge n es
  have hM := span_nonneg n
  have hY := Y_ge n
  have hZ : ∀ k, k < es.length → 27 ≤ Z n es k := fun k hk => by
    have := (Z_bounds n es hs hk).1
    have := hY k
    omega
  unfold Corner02 Open02 Cell02 Band02 Row02 Fun02 Detour02 Ladder02
  rw [R0_eq, R2_eq, g_eq]
  constructor
  · rintro (h | h | h | h | ⟨w, _, hw0, h, _⟩ | ⟨k, hk, h, _⟩ | h |
      ⟨k, _, w, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨k, hk, w, _, _, _, h, _⟩)
    · omega
    · omega
    · omega
    · omega
    · omega
    · have := hZ k hk
      omega
    · omega
    · have := hY k
      omega
    · have := hY k
      omega
    · have := hZ k hk
      omega
  · have hb : ¬Blocked02 n es 0 a c := by
      rintro ⟨k, _, _, h, _⟩
      have := hY k
      omega
    rintro (h | h | h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨0, hn, Or.inl rfl, Or.inl (by omega), hb⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨0, hn, Or.inl rfl, Or.inr (by omega), hb⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))

/-! ## Lane `0` -/

/-- Lockstep on band `0` below round `27` is lane `0` with no slot passed. -/
private theorem lane_zero (hn : 2 ≤ n) (hs : Sorted n es) {s : Cfg} (h01 : Near 0 (s.x01 - s.x10))
    (h12 : -1 ≤ s.x12 - s.x21 ∧ s.x12 - s.x21 ≤ 1) (h02 : Near 0 (s.x02 - s.x20))
    (hc : s.x20 < 27) : FamLane n es sh s :=
  ⟨0, by omega, Or.inr ⟨fun h => by unfold Shifted at h; omega, h01⟩, h12, h02, 0,
    Nat.zero_le _, passed_zero n es hs hc, (tok_zero es 0).2 rfl⟩

/-- The corner has no stuck state. -/
private theorem corner_live {x02 x01 x10 x12 x21 x20 : ℤ}
    (h0 : 0 ≤ x01 ∧ x01 ≤ x02 ∧ x02 ≤ x01 + 1) (h1 : 0 ≤ x12 ∧ x12 ≤ x10 ∧ x10 ≤ x12 + 1)
    (h2 : 0 ≤ x20 ∧ x20 ≤ x21 ∧ x21 ≤ x20 + 1) (hf : x02 ≤ 6 ∧ x10 ≤ 6 ∧ x21 ≤ 6)
    (h01 : Corner01 x01 x10) (h12 : Corner12 x12 x21) (h02 : Corner02 x02 x20)
    (n02 : x02 = x01 → ¬Corner02 (x02 + 1) x20) (n01 : x02 = x01 + 1 → ¬Corner01 (x01 + 1) x10)
    (n10 : x10 = x12 → ¬Corner01 x01 (x10 + 1)) (n12 : x10 = x12 + 1 → ¬Corner12 (x12 + 1) x21)
    (n21 : x21 = x20 → ¬Corner12 x12 (x21 + 1)) (n20 : x21 = x20 + 1 → ¬Corner02 x02 (x20 + 1)) :
    False := by
  unfold Corner01 Corner12 Corner02 at *
  omega

end Start

/-! ## Closure and liveness -/

open Start in
/-- A step from `start` lands in a family. -/
theorem closure_start (hn : 2 ≤ n) (hs : Sorted n es) {s t : Cfg} (hw : Wf n es s)
    (hl : Legal n es sh s) (hf : FamStart s) (hst : MStep n es sh s t) : Fam n es sh t := by
  obtain ⟨h01, h12, h02⟩ := hl
  unfold Wf at hw
  unfold FamStart at hf
  have hn1 : 1 ≤ n := by omega
  have hH := horizon_ge n es
  have hM := span_nonneg n
  rw [open01_corner n es hn1 (by omega) (by omega)] at h01
  rw [open12_corner n es hs (by omega) (by omega)] at h12
  rw [open02_corner n es hn1 hs (by omega) (by omega)] at h02
  unfold Corner01 at h01
  unfold Corner12 at h12
  unfold Corner02 at h02
  unfold Fam FamStart FamDeg
  rw [R0_eq, R1_eq, R2_eq]
  cases hst with
  | t02 _ _ h =>
    dsimp only
    by_cases hc : s.x02 + 1 ≤ 6
    · exact Or.inr (Or.inl ⟨hc, hf.2⟩)
    rw [open02_corner n es hn1 hs (by omega) (by omega)] at h
    unfold Corner02 at h
    by_cases hd : s.x12 ≤ 0 ∨ s.x20 ≤ 0
    · exact Or.inl (by omega)
    refine Or.inr (Or.inr (Or.inl (lane_zero n es hn hs ?_ ?_ ?_ ?_))) <;>
      simp only [Near, g_eq] <;> omega
  | t01 _ h =>
    dsimp only
    exact Or.inr (Or.inl hf)
  | t10 _ _ h =>
    dsimp only
    by_cases hc : s.x10 + 1 ≤ 6
    · exact Or.inr (Or.inl ⟨hf.1, hc, hf.2.2⟩)
    rw [open01_corner n es hn1 (by omega) (by omega)] at h
    unfold Corner01 at h
    exact Or.inl (by omega)
  | t12 _ h =>
    dsimp only
    exact Or.inr (Or.inl hf)
  | t21 _ _ h =>
    dsimp only
    by_cases hc : s.x21 + 1 ≤ 6
    · exact Or.inr (Or.inl ⟨hf.1, hf.2.1, hc⟩)
    rw [open12_corner n es hs (by omega) (by omega)] at h
    unfold Corner12 at h
    exact Or.inl (by omega)
  | t20 _ h =>
    dsimp only
    exact Or.inr (Or.inl hf)

open Start in
/-- Every state of `start` can step. -/
theorem live_start (hn : 2 ≤ n) (hs : Sorted n es) {s : Cfg} (hw : Wf n es s)
    (hl : Legal n es sh s) (hf : FamStart s) : ∃ t, MStep n es sh s t := by
  obtain ⟨h01, h12, h02⟩ := hl
  unfold Wf at hw
  unfold FamStart at hf
  have hn1 : 1 ≤ n := by omega
  have hH := horizon_ge n es
  have hM := span_nonneg n
  have hR0 : s.x01 < R0 n es := by rw [R0_eq]; omega
  have hR1 : s.x12 < R1 n es := by rw [R1_eq]; omega
  have hR2 : s.x20 < R2 n es := by rw [R2_eq]; omega
  rw [open01_corner n es hn1 (by omega) (by omega)] at h01
  rw [open12_corner n es hs (by omega) (by omega)] at h12
  rw [open02_corner n es hn1 hs (by omega) (by omega)] at h02
  by_contra hno
  exact corner_live ⟨hw.1, hw.2.1, hw.2.2.1⟩ ⟨hw.2.2.2.2.1, hw.2.2.2.2.2.1, hw.2.2.2.2.2.2.1⟩
    ⟨hw.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.2.1⟩ hf h01 h12 h02
    (fun h1 h2 => hno ⟨_, MStep.t02 s h1 hR0 ((open02_corner n es hn1 hs (by omega)
      (by omega)).2 h2)⟩)
    (fun h1 h2 => hno ⟨_, MStep.t01 s h1 ((open01_corner n es hn1 (by omega)
      (by omega)).2 h2)⟩)
    (fun h1 h2 => hno ⟨_, MStep.t10 s h1 hR1 ((open01_corner n es hn1 (by omega)
      (by omega)).2 h2)⟩)
    (fun h1 h2 => hno ⟨_, MStep.t12 s h1 ((open12_corner n es hs (by omega)
      (by omega)).2 h2)⟩)
    (fun h1 h2 => hno ⟨_, MStep.t21 s h1 hR2 ((open12_corner n es hs (by omega)
      (by omega)).2 h2)⟩)
    (fun h1 h2 => hno ⟨_, MStep.t20 s h1 ((open02_corner n es hn1 hs (by omega)
      (by omega)).2 h2)⟩)

end Minerva.Process.Deadlock.EntrySelection

/-- info: 'Minerva.Process.Deadlock.EntrySelection.closure_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.closure_start

/-- info: 'Minerva.Process.Deadlock.EntrySelection.live_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.live_start
