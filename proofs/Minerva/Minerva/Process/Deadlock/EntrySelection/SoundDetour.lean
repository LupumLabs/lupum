import Minerva.Process.Deadlock.EntrySelection.SoundDetourLive

/-!
# Entry selection: the family `detour`

`detour k w`: a token `w` other than the source of slot `k` passes the entry of slot `k` with
thread 2 held back.

## What the module owns

* `closure_detour`: a step from `detour k w` lands in `detour k w` or `lane w`.
* `live_detour`: every state of `detour` can step.

## Proof

Every step stays in `detour k w` (same slot and band), except thread 2 leaving the top of the
column, which lands in `lane w` with `k` passed slots. Plane 02 has no cell beyond the detour row
and column, plane 12 keeps thread 2 below `Y - 2` while thread 1 stands on `Y` or `Y + 1`, and
plane 01 keeps the lead of threads 0 and 1 at band `w` (`SoundDetourStep`). Liveness:
`SoundDetourLive`.
-/

namespace Minerva.Process.Deadlock.EntrySelection

variable (n : ℕ) (es : List (ℕ × ℕ)) {sh : Bool}

/-- A step from `detour` lands in a family. -/
theorem closure_detour (hn : 2 ≤ n) (hs : Sorted n es) {s t : Cfg} (hw : Wf n es s)
    (hl : Legal n es sh s) (hf : FamDetour n es s) (hst : MStep n es sh s t) : Fam n es sh t := by
  rw [Detour.famDetour_iff] at hf
  obtain ⟨k, hk, w, hwn, hwu, htok, h1, h2⟩ := hf
  have hc := Detour.ctx_mk n es hn hk hwn hwu htok
  obtain ⟨-, hw1, hw2, -, -, hw3, hw4, -, -, hw5, hw6, -⟩ := hw
  obtain ⟨hl1, hl2, -⟩ := hl
  have det : ∀ t : Cfg, Detour.D01 n k w t.x01 t.x10 →
      Detour.D2 n k w t.x02 t.x12 t.x21 t.x20 → Fam n es sh t :=
    fun t d1 d2 => Or.inr (Or.inr (Or.inr (Or.inl ⟨k, hk, w, hwn, hwu, htok, d1, d2⟩)))
  cases hst with
  | t02 _ _ ho => exact det _ h1 (Detour.step02 hs hc h2 ho)
  | t01 hp ho => exact det _ (Detour.step01 hc h1 h2 hp ho) h2
  | t10 _ _ ho => exact det _ (Detour.step10 hc h1 h2 hw1 hw2 hl1 ho) h2
  | t12 _ _ => exact det _ h1 (Detour.step12 h2)
  | t21 hp _ ho => exact det _ h1 (Detour.step21 hs hc h1 h2 hw1 hw2 hw3 hw4 hp ho)
  | t20 hp ho =>
    rcases Detour.step20 hs hc h2 hp ho with h | ⟨ha, hc4, hb⟩
    · exact det _ h1 h
    · have hlane := Detour.lane_top hs hc h1 hw1 hw2 hw3 hw4 ha (by omega) hb hl2
      obtain ⟨-, -, -, hY, hG, hS, hH, -, -, -, -⟩ := hc
      have hns : ¬Shifted n es sh w s.x01 := by
        rintro ⟨-, h⟩
        omega
      have hnz : s.x02 - (s.x20 + 1) = 12 * (w : ℤ) - 1 ∨ s.x02 - (s.x20 + 1) = 12 * (w : ℤ) ∨
          s.x02 - (s.x20 + 1) = 12 * (w : ℤ) + 1 := by
        omega
      have hZk := Z_bounds n es hs hk
      exact Or.inr (Or.inr (Or.inl ⟨w, hwn, Or.inr ⟨hns, hlane.1⟩, hlane.2, hnz, k, hk.le,
        passed_before_turn n es hs hk (c := s.x20 + 1) (by omega) (by omega), htok⟩))

/-- Every state of `detour` can step. -/
theorem live_detour (hn : 2 ≤ n) (hs : Sorted n es) {s : Cfg} (hw : Wf n es s)
    (hl : Legal n es sh s) (hf : FamDetour n es s) : ∃ t, MStep n es sh s t := by
  rw [Detour.famDetour_iff] at hf
  obtain ⟨k, hk, w, hwn, hwu, htok, h1, h2⟩ := hf
  have hc := Detour.ctx_mk n es hn hk hwn hwu htok
  obtain ⟨x02, x01, x10, x12, x21, x20⟩ := s
  obtain ⟨-, hw1, hw2, -, -, hw3, hw4, -, -, hw5, hw6, -⟩ := hw
  obtain ⟨hl1, hl2, -⟩ := hl
  rcases h2 with hA | hC
  · exact Detour.live_row hs hc h1 hA hw1 hw2 hw3 hw4 hw5 hw6 hl1 hl2
  · exact Detour.live_col hs hc h1 hC hw1 hw2 hw3 hw4 hw5 hw6 hl1 hl2

end Minerva.Process.Deadlock.EntrySelection

/-- info: 'Minerva.Process.Deadlock.EntrySelection.closure_detour' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.closure_detour

/-- info: 'Minerva.Process.Deadlock.EntrySelection.live_detour' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.live_detour
