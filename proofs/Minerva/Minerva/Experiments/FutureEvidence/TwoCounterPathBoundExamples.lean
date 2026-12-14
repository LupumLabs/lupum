import Minerva.Experiments.FutureEvidence.TwoCounterPathBound
import Minerva.Experiments.FutureEvidence.TwoCounterScalarExamples

/-!
# Path bound examples

`F₂` and `H` are evaluated by `decide` on the fixtures. On the pump, Theorem B gives a
covering word of at most `F₂` edges from the start `(10^12, 0)`; one edge suffices, and
its threshold is `(100, 0)`. The minimal winning markings of `twoSeeds`, `threeSeeds`
and `selfLoop` are below `(H, H)`; the pins use `minWin_le_H` and the proved winning
sets only.
-/

namespace Minerva.Experiments.FutureEvidence.TwoCounterPathBoundExamples

open TwoCounterBackwardBasis TwoCounterScalar TwoCounterPathBound
  TwoCounterBackwardBasisExamples TwoCounterActivationExamples

/-! ## The recurrence on the fixtures -/

theorem twoSeeds_bound : F₂ twoSeeds = 12 ∧ H twoSeeds = 3 := by decide

theorem threeSeeds_bound : F₂ threeSeeds = 12 ∧ H threeSeeds = 3 := by decide

theorem selfLoop_bound : F₂ selfLoop = 147 ∧ H selfLoop = 444 := by decide

/-- `M = 100`, `T = 0`, `n = 2`. -/
theorem pump_bound :
    F₀ pumpSrc = 1 ∧ F₁ pumpSrc = 201 ∧ F₂ pumpSrc = 808020201 ∧
      H pumpSrc = 80802020100 := by
  decide

theorem chain_bound : F₂ (chain 4) = 11564 ∧ H (chain 4) = 11568 := by decide

/-! ## Theorem B on the pump -/

/-- Theorem B from a start of magnitude `10^12`. -/
theorem pump_short_run :
    ∃ w d, w.length ≤ F₂ pumpSrc ∧ Run pumpSrc 0 (1000000000000, 0) w d ∧
      Covers pumpSrc d.1 d.2 :=
  exists_short_run (win_mono _ (pump_win 100) ⟨Nat.zero_le _, le_rfl⟩)

/-- The guarded edge of the pump. -/
abbrev pumpExit : Edge 2 := ⟨0, 1, (100, 0), (0, 0)⟩

/-- One edge is a covering word from `(10^12, 0)`. -/
theorem pump_one_edge :
    Run pumpSrc 0 (1000000000000, 0) [pumpExit] (1, (999999999900, 0)) ∧
      Covers pumpSrc 1 (999999999900, 0) :=
  ⟨.cons (List.mem_cons_of_mem _ List.mem_cons_self) rfl ⟨by decide, le_rfl⟩
    (.nil 1 _), ⟨(0, 0), by simp, Nat.zero_le _, le_rfl⟩⟩

/-- The threshold of that word is `(100, 0)`, and the word covers from it. -/
theorem pump_theta :
    theta [pumpExit] (0, 0) = (100, 0) ∧ Win pumpSrc 0 (100, 0) := by
  refine ⟨by decide, ?_⟩
  obtain ⟨d, run, eq, cov⟩ := run_theta pump_one_edge.1 (0, 0)
  rw [show theta [pumpExit] (0, 0) = (100, 0) by decide] at run
  refine win_of_run run ⟨(0, 0), ?_, cov⟩
  rw [eq]
  simp

/-! ## Minimal generators below `H` -/

theorem twoSeeds_minWin : MinWin twoSeeds 0 (0, 3) ∧ MinWin twoSeeds 0 (3, 0) := by
  refine ⟨⟨(twoSeeds_win_iff _).2 (Or.inl le_rfl), fun y w le => ?_⟩,
    ⟨(twoSeeds_win_iff _).2 (Or.inr le_rfl), fun y w le => ?_⟩⟩ <;>
  · rw [twoSeeds_win_iff] at w
    simp only [Prod.le_def] at w le
    ext <;> omega

theorem twoSeeds_minWin_le {x : Nat × Nat} (h : MinWin twoSeeds 0 x) : x ≤ (3, 3) := by
  have := minWin_le_H h
  rwa [twoSeeds_bound.2] at this

theorem threeSeeds_minWin_le {x : Nat × Nat} (h : MinWin threeSeeds 0 x) : x ≤ (3, 3) := by
  have := minWin_le_H h
  rwa [threeSeeds_bound.2] at this

theorem selfLoop_minWin : MinWin selfLoop 0 (3, 3) :=
  ⟨(selfLoop_win_iff _).2 le_rfl, fun _ w le => le_antisymm le ((selfLoop_win_iff _).1 w)⟩

theorem selfLoop_minWin_le {x : Nat × Nat} (h : MinWin selfLoop 0 x) : x ≤ (444, 444) := by
  have := minWin_le_H h
  rwa [selfLoop_bound.2] at this

end Minerva.Experiments.FutureEvidence.TwoCounterPathBoundExamples

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterPathBoundExamples.twoSeeds_bound' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterPathBoundExamples.twoSeeds_bound

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterPathBoundExamples.threeSeeds_bound' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterPathBoundExamples.threeSeeds_bound

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterPathBoundExamples.selfLoop_bound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterPathBoundExamples.selfLoop_bound

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterPathBoundExamples.pump_bound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterPathBoundExamples.pump_bound

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterPathBoundExamples.chain_bound' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterPathBoundExamples.chain_bound

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterPathBoundExamples.pump_short_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterPathBoundExamples.pump_short_run

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterPathBoundExamples.pumpExit' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterPathBoundExamples.pumpExit

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterPathBoundExamples.pump_one_edge' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterPathBoundExamples.pump_one_edge

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterPathBoundExamples.pump_theta' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterPathBoundExamples.pump_theta

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterPathBoundExamples.twoSeeds_minWin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterPathBoundExamples.twoSeeds_minWin

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterPathBoundExamples.twoSeeds_minWin_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterPathBoundExamples.twoSeeds_minWin_le

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterPathBoundExamples.threeSeeds_minWin_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterPathBoundExamples.threeSeeds_minWin_le

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterPathBoundExamples.selfLoop_minWin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterPathBoundExamples.selfLoop_minWin

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterPathBoundExamples.selfLoop_minWin_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterPathBoundExamples.selfLoop_minWin_le
