import Minerva.Process.Deadlock.EntrySelection.SoundLaneClosure

/-!
# Entry selection: liveness of `lane`

Helper of `SoundLane`: `Lane.live`, a `lane` state off the shifted part has an enabled step.

## Proof

With the gauges `x = a - b - 12 w`, `y = b' - c`, `z = a' - c' - 12 w` and the phases
`p1 = a' - a`, `p2 = b - b'`, `p3 = c - c'`, `z = p1 + x + p2 + y + p3`. Thread 0 moves along band
`w` when `p1 = 1` and `x ≤ 0`; otherwise thread 1 moves along its band unless `p2 = 1` and
`y = 1`, and then thread 2 does, since `z = 5` is out of range. When `p1 = 0`, thread 0 moves
along band `w` for `z ≤ 0` (a blocked band cell next to an open one is not open); for `z = 1`
thread 2 moves when `p3 = 1`, or thread 0 takes the detour row if thread 2 is held at the entry
of a slot, and thread 1 or 2 moves when `p3 = 0`.
-/

namespace Minerva.Process.Deadlock.EntrySelection.Lane

variable (n : ℕ) (es : List (ℕ × ℕ)) {sh : Bool}

attribute [local irreducible] g span period horizon Y Z R0 R1 R2

/-! ## Liveness -/

/-- A `lane` state off the shifted part has an enabled step. -/
theorem live (hn : 2 ≤ n) (hs : Sorted n es) {w j : ℕ} {a' a b b' c c' : ℤ}
    (h : Ctx n es sh w j a' a b b' c c') : ∃ t, MStep n es sh ⟨a', a, b, b', c, c'⟩ t := by
  obtain ⟨hwf, ⟨ho1, -, ho3⟩, hwn, hsh, hx, hy, hz, hj, hp, htok⟩ := h
  simp only [Near, g_eq] at hx hz
  obtain ⟨hsp, hper, hH, hR0, hR1, hR2⟩ := nums n es (by omega)
  have hYl := Y_ge n es.length
  have hr := tok_round n es hs hp hj htok
  have haR : a < R0 n es := by omega
  have hbR : b' < R1 n es := by omega
  by_cases hp1 : a' = a + 1
  · by_cases hx1 : a - b = 12 * (w : ℤ) + 1
    · by_cases hp2 : b = b'
      · exact go10 hp2 hbR (open01_off hwn (by omega) hsh (by omega))
      by_cases hy1 : b' - c = 1
      · by_cases hp3 : c = c'
        · by_cases hcR : c' < R2 n es
          · exact go21 hp3 hcR (open12_band (by omega))
          · exact go12 (by omega) (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
        · omega
      · exact go12 (by omega) (open12_band (by omega))
    · by_cases hsh' : Shifted n es sh w (a + 1)
      · obtain ⟨hw1, ha1⟩ := shift_edge n es hsh' hsh
        by_cases hxm : a - b = 12 * (w : ℤ) - 1
        · exfalso
          rcases p01_lo n es hn hwn ho1 (Or.inl hxm) (by omega) (by omega) (by omega) with
            hf | ⟨k, hk, hb, -, -⟩
          · unfold Fun01 at hf; omega
          · have := Y_le_horizon n es hk; omega
        · exact go01 hp1 (open01_shift hwn (by omega) hsh' (by omega))
      · exact go01 hp1 (open01_off hwn (by omega) hsh' (by omega))
  · have hp1' : a' = a := by omega
    by_cases hz1 : a' - c' = 12 * (w : ℤ) + 1
    · by_cases hp3 : c = c' + 1
      · by_cases hblk : Blocked02 n es w a' (c' + 1)
        · obtain ⟨k, hk, hu, hb1, hb2, hb3⟩ := hblk
          simp only [g_eq] at hb2 hb3
          by_cases hck : Y n k - 3 ≤ c'
          · exfalso
            exact p02_blk n es hn hs hwn ho3 (by omega) (by omega)
              ⟨k, hk, hu, hck, by simp only [g_eq]; omega, by simp only [g_eq]; omega⟩
          · have h3 : Open02 n es (a' + 1) c' :=
              Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                ⟨k, hk, w, hwn, hu, Or.inl ⟨by omega, by simp only [g_eq]; omega,
                  by simp only [g_eq]; omega⟩⟩)))))))
            exact go02 hp1' haR h3
        · exact go20 hp3 (open02_band hwn (by omega) (by omega) hblk)
      · have hp3' : c = c' := by omega
        by_cases hy1 : b' - c = 1
        · by_cases hcR : c' < R2 n es
          · exact go21 hp3' hcR (open12_band (by omega))
          · exact go02 hp1' haR (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
        · by_cases hp2 : b = b' + 1
          · exact go12 hp2 (open12_band (by omega))
          · exact go10 (by omega) hbR
              (open01_off hwn (by omega) hsh (by omega))
    · by_cases hc00 : c' ≤ 0
      · exact go02 hp1' haR (Or.inr (Or.inl hc00))
      refine go02 hp1' haR (open02_band hwn (by omega) (by omega) ?_)
      rintro ⟨k, hk, hu, hb1, hb2, hb3⟩
      simp only [g_eq] at hb2 hb3
      exact p02_blk n es hn hs hwn ho3 (by omega) (by omega)
        ⟨k, hk, hu, hb1, by simp only [g_eq]; omega, by simp only [g_eq]; omega⟩

end Minerva.Process.Deadlock.EntrySelection.Lane

/-- info: 'Minerva.Process.Deadlock.EntrySelection.Lane.live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.Lane.live
