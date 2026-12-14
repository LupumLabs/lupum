import Minerva.Process.Deadlock.EntrySelection.SoundLaneLive

/-!
# Entry selection: the family `lane`

`lane w`: the three threads in lockstep with the token at `w`, witnessed by the count `j` of
passed slots.

## What the module owns

* `closure_lane`: a step from `lane` lands in a family.
* `live_lane`: a state of `lane` can step, unless it is the target of the shifted table.

## Proof

A shifted `lane` state (only in the shifted table) is the target (`Lane.shift_target`), which has
no step (`target_dead`). Off the shifted part (`Lane.Ctx`) closure goes by step kind
(`Lane.close02` .. `close20`, in `SoundLaneClosure`): a step that keeps the three leads within
one of the band stays in `lane`; the steps that push a lead out land in `turn`, `detour`,
`phase1`, `start` or `deg`, or are not enabled. Liveness is `Lane.live` (`SoundLaneLive`). Both
hold for either value of the flag `sh`.
-/

namespace Minerva.Process.Deadlock.EntrySelection

variable (n : ℕ) (es : List (ℕ × ℕ)) {sh : Bool}

open Lane

/-- A step from `lane` lands in a family. -/
theorem closure_lane (hn : 2 ≤ n) (hs : Sorted n es) {s t : Cfg} (hw : Wf n es s)
    (hl : Legal n es sh s) (hf : FamLane n es sh s) (hst : MStep n es sh s t) : Fam n es sh t := by
  obtain ⟨w, hwn, hsx, hy, hz, j, hj, hp, htok⟩ := hf
  rcases hsx with ⟨hsh, hb, hx⟩ | ⟨hsh, hx⟩
  · obtain rfl : sh = true := hsh.1
    obtain rfl := shift_target n es hn hs hw hl hsh hb hx hy hz
    exact ((target_dead n es hs).2 _ hst).elim
  · obtain ⟨a', a, b, b', c, c'⟩ := s
    have hctx : Lane.Ctx n es sh w j a' a b b' c c' := ⟨hw, hl, hwn, hsh, hx, hy, hz, hj, hp, htok⟩
    cases hst with
    | t02 h1 _ h3 => exact close02 n es hn hs hctx h1 h3
    | t01 h1 h3 => exact close01 n es hn hs hctx h1 h3
    | t10 h1 h2 h3 => exact close10 n es hn hctx h1 h2 h3
    | t12 h1 _ => exact close12 n es hn hs hctx h1
    | t21 h1 h2 h3 => exact close21 n es hn hs hctx h1 h2 h3
    | t20 h1 h3 => exact close20 n es hn hs hctx h1 h3

/-- A state of `lane` can step, unless it is the target of the shifted table. -/
theorem live_lane (hn : 2 ≤ n) (hs : Sorted n es) {s : Cfg} (hw : Wf n es s)
    (hl : Legal n es sh s) (hf : FamLane n es sh s) (htg : sh = true → s ≠ target n es) :
    ∃ t, MStep n es sh s t := by
  obtain ⟨w, hwn, hsx, hy, hz, j, hj, hp, htok⟩ := hf
  rcases hsx with ⟨hsh, hb, hx⟩ | ⟨hsh, hx⟩
  · exact absurd (shift_target n es hn hs hw hl hsh hb hx hy hz) (htg hsh.1)
  · obtain ⟨a', a, b, b', c, c'⟩ := s
    exact live n es hn hs ⟨hw, hl, hwn, hsh, hx, hy, hz, hj, hp, htok⟩

end Minerva.Process.Deadlock.EntrySelection

/-- info: 'Minerva.Process.Deadlock.EntrySelection.closure_lane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.closure_lane

/-- info: 'Minerva.Process.Deadlock.EntrySelection.live_lane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.live_lane
