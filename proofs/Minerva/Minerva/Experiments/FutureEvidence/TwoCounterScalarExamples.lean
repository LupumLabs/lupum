import Minerva.Experiments.FutureEvidence.TwoCounterScalar
import Minerva.Experiments.FutureEvidence.TwoCounterChartExamples

/-!
# Computed minima examples

`minima`, `coreachableB` and `winB` are evaluated by `decide`. The computed minima agree
with the proved minima of the earlier fixtures. A source with no edge has a control
that no seed is reachable from. Queries below the minima are `false` with no promise.
The hidden front is outside W2: its minima are exact, but `winB` returns a false hit
there, so the cone premise of `winB_iff` is necessary. The search fuel is
`Nat.log2 (bound S) + 1`; the pins state it for the pump family.
-/

namespace Minerva.Experiments.FutureEvidence.TwoCounterScalarExamples

open TwoCounterBackwardBasis TwoCounterScalar TwoCounterBackwardBasisExamples
  TwoCounterBoxClosureExamples TwoCounterActivationExamples TwoCounterChartExamples

/-! ## Minima of the earlier fixtures -/

theorem twoSeeds_minima : ∀ v, minima twoSeeds v = zeroBase 1 v := by decide

theorem threeSeeds_minima : ∀ v, minima threeSeeds v = zeroBase 1 v := by decide

/-- The computed minima are the proved minima `joinBase`. -/
theorem joinSrc_minima : ∀ v, minima joinSrc v = joinBase v := by decide

theorem selfLoop_minima : minima selfLoop 0 = (3, 3) := by decide

theorem cancelling_minima : minima cancelling 0 = (3, 3) ∧ minima cancelling 1 = (0, 0) := by
  decide

theorem dropSrc_minima : minima dropSrc 0 = (2, 0) ∧ minima dropSrc 1 = (1, 0) := by decide

theorem pump_minima : ∀ v, minima pumpSrc v = (0, 0) := by decide

theorem pump_large_minima : ∀ v, minima (pump 1000000000000) v = (0, 0) := by decide

/-- Outside W2 the minima are still exact. -/
theorem hiddenFront_minima : ∀ v, minima hiddenFront v = (0, 0) := by decide

theorem exchange_minima : minima exchange 0 = (0, 0) ∧ minima amplifier 0 = (0, 0) := by
  decide

/-- The search fuel `Nat.log2 (bound S) + 1` for the pump family. -/
theorem pump_fuel :
    bound pumpSrc = 200 ∧ Nat.log2 (bound pumpSrc) + 1 = 8 ∧
      bound (pump 1000000000000) = 2000000000000 ∧
      Nat.log2 (bound (pump 1000000000000)) + 1 = 41 := by
  decide

/-! ## Coreachability -/

/-- Control `0` has the seed `(1, 2)`; control `1` has no seed and no edge. -/
abbrev isolated : Source := ⟨2, [], fun v => if v = 0 then [(1, 2)] else []⟩

theorem isolated_coreachable :
    coreachableB isolated 0 = true ∧ coreachableB isolated 1 = false ∧
      minima isolated 0 = (1, 2) ∧ minima isolated 1 = (0, 0) := by
  decide

/-- The Boolean answer agrees with a direct proof. -/
theorem isolated_not_coreachable : ¬ Coreachable isolated 1 ∧ Coreachable isolated 0 := by
  refine ⟨fun ⟨x, w⟩ => ?_, coreachableB_iff.1 isolated_coreachable.1⟩
  rw [win_nil isolated rfl] at w
  obtain ⟨s, mem, _⟩ := w
  simp at mem

theorem guardLoop_coreachable : coreachableB guardLoop 0 = false ∧ ¬ Coreachable guardLoop 0 :=
  ⟨by decide, fun c => absurd (coreachableB_iff.2 c) (by decide)⟩

/-! ## Membership -/

theorem twoSeeds_winB :
    winB twoSeeds 0 (0, 3) = true ∧ Win twoSeeds 0 (0, 3) ∧
      winB twoSeeds 0 (2, 2) = false ∧ ¬ Win twoSeeds 0 (2, 2) := by
  have cone : ∀ v, Reach twoSeeds 0 v → W2At twoSeeds v := fun v _ => by
    obtain rfl : v = 0 := Subsingleton.elim v 0
    exact twoSeeds_w2At
  have t : winB twoSeeds 0 (0, 3) = true := by decide
  have f : winB twoSeeds 0 (2, 2) = false := by decide
  refine ⟨t, (winB_iff cone).1 t, f, fun w => ?_⟩
  rw [← winB_iff cone, f] at w
  cases w

theorem selfLoop_winB :
    winB selfLoop 0 (3, 3) = true ∧ Win selfLoop 0 (3, 3) ∧
      winB selfLoop 0 (2, 9) = false ∧ ¬ Win selfLoop 0 (2, 9) := by
  have cone : ∀ v, Reach selfLoop 0 v → W2At selfLoop v := fun v _ => by
    obtain rfl : v = 0 := Subsingleton.elim v 0
    exact selfLoop_w2At
  have t : winB selfLoop 0 (3, 3) = true := by decide
  have below : ¬ minima selfLoop 0 ≤ (2, 9) := by decide
  exact ⟨t, (winB_iff cone).1 t, winB_eq_false below, not_win_of_not_le below⟩

theorem cancelling_winB :
    winB cancelling 0 (3, 3) = true ∧ Win cancelling 0 (3, 3) ∧
      winB cancelling 0 (2, 9) = false ∧ ¬ Win cancelling 0 (2, 9) := by
  have below : ¬ minima cancelling 0 ≤ (2, 9) := by decide
  exact ⟨by decide, (cancelling_win_iff _).2 le_rfl, winB_eq_false below,
    not_win_of_not_le below⟩

/-- A query below the computed minima at the join control. -/
theorem joinSrc_winB :
    winB joinSrc 1 (0, 5) = false ∧ ¬ Win joinSrc 1 (0, 5) ∧
      winB joinSrc 0 (0, 0) = false ∧ ¬ Win joinSrc 0 (0, 0) := by
  have below : ¬ minima joinSrc 1 ≤ (0, 5) := by decide
  exact ⟨winB_eq_false below, not_win_of_not_le below, by decide, joinSrc_origin_loses⟩

theorem dropSrc_win : Win dropSrc 0 (2, 0) :=
  win_of_step dropSrc (c := (0, (2, 0))) (d := (1, (2, 0) - (1, 0) + (0, 0)))
    ⟨_, List.mem_cons_self, rfl, ⟨by decide, le_rfl⟩, rfl⟩
    (win_of_covers dropSrc ⟨(1, 0), by simp, le_rfl, le_rfl⟩)

/-- The minimum `(2, 0)` at `0` is above every consume and seed. -/
theorem dropSrc_winB :
    winB dropSrc 0 (2, 0) = true ∧ Win dropSrc 0 (2, 0) ∧
      winB dropSrc 0 (1, 5) = false ∧ ¬ Win dropSrc 0 (1, 5) := by
  have below : ¬ minima dropSrc 0 ≤ (1, 5) := by decide
  exact ⟨by decide, dropSrc_win, winB_eq_false below, not_win_of_not_le below⟩

theorem pump_winB :
    winB pumpSrc 0 (0, 0) = true ∧ Win pumpSrc 0 (0, 0) ∧
      winB (pump 1000000000000) 0 (0, 0) = true ∧ Win (pump 1000000000000) 0 (0, 0) :=
  ⟨by decide, pump_win 100, by decide, pump_win _⟩

/-- Outside W2 the cone premise is necessary: the hidden front has a false hit. -/
theorem hiddenFront_winB :
    winB hiddenFront 0 (0, 0) = true ∧ ¬ Win hiddenFront 0 (0, 0) :=
  ⟨by decide, hiddenFront_origin_loses⟩

/-- On a four-edge chain the minima at control `v` are `(1, v)`, and `winB` decides the
queries above and below them. -/
theorem chain_winB :
    (∀ v, minima (chain 4) v = (1, v.val)) ∧ winB (chain 4) 0 (1, 0) = true ∧
      winB (chain 4) 0 (0, 9) = false := by
  decide +kernel

end Minerva.Experiments.FutureEvidence.TwoCounterScalarExamples

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterScalarExamples.twoSeeds_minima' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterScalarExamples.twoSeeds_minima

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterScalarExamples.threeSeeds_minima' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterScalarExamples.threeSeeds_minima

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterScalarExamples.joinSrc_minima' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterScalarExamples.joinSrc_minima

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterScalarExamples.selfLoop_minima' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterScalarExamples.selfLoop_minima

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterScalarExamples.cancelling_minima' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterScalarExamples.cancelling_minima

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterScalarExamples.dropSrc_minima' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterScalarExamples.dropSrc_minima

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterScalarExamples.pump_minima' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterScalarExamples.pump_minima

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterScalarExamples.pump_large_minima' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterScalarExamples.pump_large_minima

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterScalarExamples.hiddenFront_minima' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterScalarExamples.hiddenFront_minima

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterScalarExamples.exchange_minima' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterScalarExamples.exchange_minima

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterScalarExamples.pump_fuel' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterScalarExamples.pump_fuel

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterScalarExamples.isolated' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterScalarExamples.isolated

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterScalarExamples.isolated_coreachable' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterScalarExamples.isolated_coreachable

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterScalarExamples.isolated_not_coreachable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterScalarExamples.isolated_not_coreachable

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterScalarExamples.guardLoop_coreachable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterScalarExamples.guardLoop_coreachable

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterScalarExamples.twoSeeds_winB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterScalarExamples.twoSeeds_winB

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterScalarExamples.selfLoop_winB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterScalarExamples.selfLoop_winB

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterScalarExamples.cancelling_winB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterScalarExamples.cancelling_winB

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterScalarExamples.joinSrc_winB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterScalarExamples.joinSrc_winB

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterScalarExamples.dropSrc_win' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterScalarExamples.dropSrc_win

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterScalarExamples.dropSrc_winB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterScalarExamples.dropSrc_winB

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterScalarExamples.pump_winB' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterScalarExamples.pump_winB

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterScalarExamples.hiddenFront_winB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterScalarExamples.hiddenFront_winB

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterScalarExamples.chain_winB' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterScalarExamples.chain_winB
