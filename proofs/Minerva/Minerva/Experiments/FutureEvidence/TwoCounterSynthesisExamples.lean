import Minerva.Experiments.FutureEvidence.TwoCounterSynthesis
import Minerva.Experiments.FutureEvidence.TwoCounterPathBoundExamples

/-!
# Synthesis and admission examples

`admit` is evaluated by `decide` on every fixture; `listed` shows the returned basis
as one list per control. Inside W2 the producer returns the true basis: two seeds,
the self-loop, the join source, `cancelling`, `dropSrc`, the pump and a four-edge
chain. Outside W2 it returns `none`: the three seeds, the hidden front, and the
exchange and amplifier sources. There the box candidate is still computed, and the
chart checker rejects it. The pins derive W2 and the exact winning sets of `joinSrc`
from the checker alone, and the failure of W2 for `threeSeeds` from `admit_iff`.

The pump has `H' = 80802020100` but the linear ceiling `T + (2 n - 1) M = 300`, so each
axis search makes `9` probes, not `37`; plain `decide` evaluates it. The four-edge chain uses `decide +kernel`. Larger chains are
not pinned.
-/

namespace Minerva.Experiments.FutureEvidence.TwoCounterSynthesisExamples

open TwoCounterBackwardBasis TwoCounterScalar TwoCounterChart TwoCounterPathBound
  TwoCounterSynthesis TwoCounterBackwardBasisExamples TwoCounterBoxClosureExamples
  TwoCounterActivationExamples TwoCounterChartExamples

/-- The returned basis as one list per control. -/
abbrev listed (S : Source) : Option (List (List (Nat × Nat))) := (admit S).map List.ofFn

/-! ## Inside W2 -/

theorem twoSeeds_admit :
    H' twoSeeds = 3 ∧ axisP twoSeeds 0 = 3 ∧ axisQ twoSeeds 0 = 3 ∧
      listed twoSeeds = some [[(0, 3), (3, 0)]] := by
  decide

theorem selfLoop_admit : listed selfLoop = some [[(3, 3)]] := by decide

theorem joinSrc_admit : listed joinSrc = some [[(0, 1), (1, 0)], [(1, 1)]] := by decide

theorem cancelling_admit : listed cancelling = some [[(3, 3)], [(0, 0)]] := by decide

theorem dropSrc_admit : listed dropSrc = some [[(2, 0)], [(1, 0)]] := by decide

/-- The pump: `H'` is large, the linear ceiling is `300`, the probe count is `9` per
axis. -/
theorem pump_admit :
    H' pumpSrc = 80802020100 ∧
      maxSeed pumpSrc + (2 * pumpSrc.n - 1) * maxStep pumpSrc = 300 ∧
      Nat.log2 300 + 1 = 9 ∧ listed pumpSrc = some [[(0, 0)], [(0, 0)]] := by
  decide

theorem chain_admit :
    listed (chain 4) = some [[(1, 0)], [(1, 1)], [(1, 2)], [(1, 3)], [(1, 4)]] := by
  decide +kernel

/-! ## Outside W2 -/

/-- The box candidate misses `(1, 1)`; the checker rejects it. -/
theorem threeSeeds_admit :
    List.ofFn (candidate threeSeeds) = [[(0, 3), (3, 0)]] ∧ admit threeSeeds = none := by
  decide

/-- The hidden front: the candidate at `1` is the origin, which loses. -/
theorem hiddenFront_admit :
    List.ofFn (candidate hiddenFront) = [[(0, 0)], [(0, 1), (1, 0)]] ∧
      admit hiddenFront = none := by
  decide

theorem exchange_admit : admit exchange = none ∧ admit amplifier = none := by decide

/-! ## Consequences of the checker -/

/-- W2 at every control of `joinSrc`, from the checker alone. -/
theorem joinSrc_w2 : ∀ v, W2At joinSrc v := admit_iff.1 (by decide)

theorem joinSrc_sound :
    (∀ v, WinSet joinSrc v = Up joinSrc (candidate joinSrc) v) ∧
      Canonical joinSrc (candidate joinSrc) :=
  admit_sound (admit_eq joinSrc_w2)

/-- `threeSeeds` is outside W2, from `admit_iff`; this agrees with
`threeSeeds_not_w2At`. -/
theorem threeSeeds_not_w2 : ¬ ∀ v, W2At threeSeeds v :=
  admit_eq_none_iff.1 threeSeeds_admit.2

theorem exchange_not_w2 : ¬ ∀ v, W2At exchange v :=
  admit_eq_none_iff.1 exchange_admit.1

end Minerva.Experiments.FutureEvidence.TwoCounterSynthesisExamples

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterSynthesisExamples.listed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterSynthesisExamples.listed

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterSynthesisExamples.twoSeeds_admit' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterSynthesisExamples.twoSeeds_admit

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterSynthesisExamples.selfLoop_admit' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterSynthesisExamples.selfLoop_admit

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterSynthesisExamples.joinSrc_admit' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterSynthesisExamples.joinSrc_admit

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterSynthesisExamples.cancelling_admit' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterSynthesisExamples.cancelling_admit

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterSynthesisExamples.dropSrc_admit' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterSynthesisExamples.dropSrc_admit

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterSynthesisExamples.pump_admit' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterSynthesisExamples.pump_admit

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterSynthesisExamples.chain_admit' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterSynthesisExamples.chain_admit

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterSynthesisExamples.threeSeeds_admit' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterSynthesisExamples.threeSeeds_admit

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterSynthesisExamples.hiddenFront_admit' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterSynthesisExamples.hiddenFront_admit

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterSynthesisExamples.exchange_admit' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterSynthesisExamples.exchange_admit

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterSynthesisExamples.joinSrc_w2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterSynthesisExamples.joinSrc_w2

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterSynthesisExamples.joinSrc_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterSynthesisExamples.joinSrc_sound

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterSynthesisExamples.threeSeeds_not_w2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterSynthesisExamples.threeSeeds_not_w2

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterSynthesisExamples.exchange_not_w2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterSynthesisExamples.exchange_not_w2
