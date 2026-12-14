import Minerva.Experiments.FutureEvidence.TwoCounterChart
import Minerva.Experiments.FutureEvidence.TwoCounterUniversalOriginExamples

/-!
# Chart checker examples

`exactCandidate` and `canonicalB` are evaluated by `decide` (or `decide +kernel`).
The true bases of the family fixtures are accepted, so `exactCandidate_iff` gives
their winning sets. The exchange sources (report lines 542-553) have a
false candidate `[(0, 1), (1, 0)]` that passes upper inclusion and fails only at
the chart origins; so does the spurious origin of a source with no seed.
-/

namespace Minerva.Experiments.FutureEvidence.TwoCounterChartExamples

open TwoCounterBackwardBasis TwoCounterActivation TwoCounterUniversalOrigin TwoCounterChart
  TwoCounterBackwardBasisExamples TwoCounterBoxClosureExamples TwoCounterActivationExamples

/-! ## True bases of the fixtures -/

theorem twoSeeds_exact :
    canonicalB twoSeeds (fun _ => [(0, 3), (3, 0)]) = true ∧
      exactCandidate twoSeeds (fun _ => [(0, 3), (3, 0)]) = true :=
  ⟨by decide, by decide⟩

theorem threeSeeds_exact :
    canonicalB threeSeeds (fun _ => [(0, 3), (1, 1), (3, 0)]) = true ∧
      exactCandidate threeSeeds (fun _ => [(0, 3), (1, 1), (3, 0)]) = true :=
  ⟨by decide, by decide⟩

theorem cancelling_exact :
    exactCandidate cancelling (fun v => if v = 1 then [(0, 0)] else [(3, 3)]) = true := by
  decide

theorem unguarded_exact : exactCandidate unguarded (fun _ => [(0, 0)]) = true := by decide

theorem selfLoop_exact : exactCandidate selfLoop (fun _ => [(3, 3)]) = true := by decide

theorem joinSrc_exact :
    canonicalB joinSrc (fun v => if v = 1 then [(1, 1)] else [(0, 1), (1, 0)]) = true ∧
      exactCandidate joinSrc (fun v => if v = 1 then [(1, 1)] else [(0, 1), (1, 0)]) = true :=
  ⟨by decide, by decide⟩

theorem dropSrc_exact :
    exactCandidate dropSrc (fun v => if v = 1 then [(1, 0)] else [(2, 0)]) = true := by
  decide

theorem pump_exact : exactCandidate pumpSrc (fun _ => [(0, 0)]) = true := by decide

/-- With no seed the empty family is exact; the origin family passes upper inclusion
and fails at the chart. -/
theorem guardLoop_exact :
    exactCandidate guardLoop (fun _ => []) = true ∧
      upperInclB guardLoop (fun _ => [(0, 0)]) = true ∧
      exactCandidate guardLoop (fun _ => [(0, 0)]) = false :=
  ⟨by decide, by decide, by decide⟩

/-- A missing seed fails upper inclusion. -/
theorem twoSeeds_missing : upperInclB twoSeeds (fun _ => [(0, 3)]) = false := by decide

/-! ## The hidden front -/

/-- The true basis outside W2: total at least one at `0`, at least three at `1`. -/
abbrev hiddenBasis : Fin 2 → List (Nat × Nat) :=
  fun v => if v = 1 then [(0, 3), (1, 2), (2, 1), (3, 0)] else [(0, 1), (1, 0)]

theorem hiddenFront_exact :
    canonicalB hiddenFront hiddenBasis = true ∧ exactCandidate hiddenFront hiddenBasis = true :=
  ⟨by decide, by decide +kernel⟩

/-- The winning sets follow from the checker alone. -/
theorem hiddenFront_winSet : ∀ v, WinSet hiddenFront v = Up hiddenFront hiddenBasis v :=
  exactCandidate_iff.1 hiddenFront_exact.2

/-! ## Inductive candidates that are not the winning set -/

/-- One control, seeds `(0,2)`, `(1,1)`, `(2,0)` and two loops that exchange one unit.
A marking wins exactly when its total is at least two. -/
abbrev exchange : Source :=
  ⟨1, [⟨0, 0, (1, 0), (0, 1)⟩, ⟨0, 0, (0, 1), (1, 0)⟩], fun _ => [(0, 2), (1, 1), (2, 0)]⟩

/-- The same loops with the seed `(2,2)` and an amplifier that consumes `(1,1)` and
produces `(2,2)`. -/
abbrev amplifier : Source :=
  ⟨1, [⟨0, 0, (1, 0), (0, 1)⟩, ⟨0, 0, (0, 1), (1, 0)⟩, ⟨0, 0, (1, 1), (2, 2)⟩],
    fun _ => [(2, 2)]⟩

/-- The true basis is accepted; the box candidate passes upper inclusion and fails at
the chart. -/
theorem exchange_check :
    exactCandidate exchange (fun _ => [(0, 2), (1, 1), (2, 0)]) = true ∧
      upperInclB exchange (fun _ => [(0, 1), (1, 0)]) = true ∧
      exactCandidate exchange (fun _ => [(0, 1), (1, 0)]) = false :=
  ⟨by decide, by decide, by decide⟩

theorem amplifier_check :
    exactCandidate amplifier (fun _ => [(0, 2), (1, 1), (2, 0)]) = true ∧
      upperInclB amplifier (fun _ => [(0, 1), (1, 0)]) = true ∧
      exactCandidate amplifier (fun _ => [(0, 1), (1, 0)]) = false :=
  ⟨by decide, by decide, by decide⟩

/-- Both generators of the false candidate lose; the proof uses the checker only. -/
theorem exchange_units_lose : ¬ Win exchange 0 (1, 0) ∧ ¬ Win exchange 0 (0, 1) := by
  have eq := exactCandidate_iff.1 exchange_check.1 0
  have lose : ∀ x : Nat × Nat, x.1 + x.2 < 2 → ¬ Win exchange 0 x := fun x lt w => by
    have : x ∈ WinSet exchange 0 := w
    rw [eq] at this
    obtain ⟨c, mem, le⟩ := this
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    simp only [Prod.le_def] at le
    rcases mem with rfl | rfl | rfl <;> simp at le <;> omega
  exact ⟨lose _ (by decide), lose _ (by decide)⟩

end Minerva.Experiments.FutureEvidence.TwoCounterChartExamples

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterChartExamples.twoSeeds_exact' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterChartExamples.twoSeeds_exact

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterChartExamples.threeSeeds_exact' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterChartExamples.threeSeeds_exact

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterChartExamples.cancelling_exact' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterChartExamples.cancelling_exact

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterChartExamples.unguarded_exact' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterChartExamples.unguarded_exact

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterChartExamples.selfLoop_exact' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterChartExamples.selfLoop_exact

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterChartExamples.joinSrc_exact' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterChartExamples.joinSrc_exact

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterChartExamples.dropSrc_exact' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterChartExamples.dropSrc_exact

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterChartExamples.pump_exact' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterChartExamples.pump_exact

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterChartExamples.guardLoop_exact' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterChartExamples.guardLoop_exact

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterChartExamples.twoSeeds_missing' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterChartExamples.twoSeeds_missing

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterChartExamples.hiddenBasis' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterChartExamples.hiddenBasis

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterChartExamples.hiddenFront_exact' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterChartExamples.hiddenFront_exact

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterChartExamples.hiddenFront_winSet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterChartExamples.hiddenFront_winSet

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterChartExamples.exchange' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterChartExamples.exchange

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterChartExamples.amplifier' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterChartExamples.amplifier

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterChartExamples.exchange_check' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterChartExamples.exchange_check

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterChartExamples.amplifier_check' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterChartExamples.amplifier_check

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterChartExamples.exchange_units_lose' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterChartExamples.exchange_units_lose
