import Minerva.Verification.DotSetNextDot

open Aeneas Aeneas.Std Result
open minerva Station Minerva.Verification.DotSetNextDot

set_option maxHeartbeats 2000000
set_option linter.dupNamespace false
set_option linter.unusedSimpArgs false

namespace Minerva.Verification.DotSetNextDotExamples

attribute [local simp] Minerva.Order.FiniteSupportConstructors.mem_unionNat
  Minerva.Order.FiniteSupportConstructors.mem_interval
  Minerva.Order.FiniteSupportConstructors.mem_ofNatList
  Minerva.Order.FiniteSupportConstructors.ofNatList_nil
  Minerva.Order.FiniteSupportConstructors.unionNat_empty
  MinervaExtract.ScalarLiterals.zeroU64

def empty : WholeState := { stations := { entries := [] } }
def dense : State := { floor := 9#u64, above := { entries := [] } }
def sparse : State := { floor := 2#u64, above := { entries := [4#u64, 19#u64] } }
def nearMax : State := { floor := 18446744073709551614#u64, above := { entries := [] } }
def saturated : State := { floor := 18446744073709551615#u64, above := { entries := [] } }
def singleton (station : Std.U32) (row : State) : WholeState :=
  { stations := { entries := [(station, row)] } }
def mixed : WholeState :=
  { stations := { entries := [(2#u32, saturated), (7#u32, sparse), (40#u32, saturated)] } }

def dotOne : metis.dot.Dot := { station := 7#u32, counter := ⟨1#u64, by decide⟩ }
def dotTen : metis.dot.Dot := { station := 7#u32, counter := ⟨10#u64, by decide⟩ }
def dotTwenty : metis.dot.Dot := { station := 7#u32, counter := ⟨20#u64, by decide⟩ }
def dotMax : metis.dot.Dot := { station := 7#u32, counter := ⟨18446744073709551615#u64, by decide⟩ }

private theorem dot_eq_of_fields (actual expected : metis.dot.Dot)
    (stationEq : actual.station = expected.station)
    (counterEq : actual.counter.val.val = expected.counter.val.val) : actual = expected := by
  have wordEq : actual.counter.val = expected.counter.val := UScalar.eq_of_val_eq counterEq
  have nonzeroEq : actual.counter = expected.counter := Subtype.ext wordEq
  cases actual
  cases expected
  simp_all

private theorem expected_fresh (context : WholeState) (station : Std.U32) (expected : metis.dot.Dot)
    (canonical : WholeCanonical context)
    (nonsaturated : (highWater context station).val < Std.U64.max)
    (stationEq : expected.station = station)
    (counterEq : expected.counter.val.val = (highWater context station).val + 1) :
    metis.dot_set.reads.dot_set_next_dot_extraction_root context station = ok (context, expected) ∧
      taggedDot expected ∉ (denoteWhole context).dots := by
  obtain ⟨actual, call, actualStation, actualCounter, _, fresh⟩ :=
    next_dot_fresh context station canonical nonsaturated
  have same := dot_eq_of_fields actual expected (actualStation.trans stationEq.symm)
    (actualCounter.trans counterEq.symm)
  simpa only [same] using And.intro call fresh

private theorem prefix_canonical_nonempty (floor : Std.U64) (positive : 1 ≤ floor.val) :
    Canonical ({ floor, above := { entries := [] } } : State) ∧
      (denote ({ floor, above := { entries := [] } } : State)).Nonempty := by
  constructor
  · simp [Canonical, Ordered]
  · refine ⟨1, ?_⟩
    simpa [denote, exceptionDots] using positive

private theorem sparse_canonical_nonempty : Canonical sparse ∧ (denote sparse).Nonempty := by
  constructor
  · norm_num [sparse, Canonical, Ordered]
  · refine ⟨1, ?_⟩
    norm_num [sparse, denote, exceptionDots]

private theorem singleton_canonical (station : Std.U32) (row : State)
    (canonical : Canonical row ∧ (denote row).Nonempty) : WholeCanonical (singleton station row) := by
  simpa [singleton, WholeCanonical, RowsOrdered] using canonical

theorem empty_station :
    metis.dot_set.reads.dot_set_next_dot_extraction_root empty 7#u32 = ok (empty, dotOne) ∧
      taggedDot dotOne ∉ (denoteWhole empty).dots := by
  apply expected_fresh
  · simp [empty, WholeCanonical, RowsOrdered]
  · norm_num [empty, highWater, lookupRow, Std.U64.max, Std.U64.numBits, UScalarTy.numBits]
  · rfl
  · rfl

theorem missing_station :
    metis.dot_set.reads.dot_set_next_dot_extraction_root (singleton 2#u32 dense) 7#u32 =
        ok (singleton 2#u32 dense, dotOne) ∧
      taggedDot dotOne ∉ (denoteWhole (singleton 2#u32 dense)).dots := by
  apply expected_fresh
  · exact singleton_canonical _ _ (prefix_canonical_nonempty _ (by decide))
  · norm_num [singleton, highWater, lookupRow, Std.U64.max, Std.U64.numBits, UScalarTy.numBits]
  · rfl
  · rfl

theorem dense_prefix :
    metis.dot_set.reads.dot_set_next_dot_extraction_root (singleton 7#u32 dense) 7#u32 =
        ok (singleton 7#u32 dense, dotTen) ∧
      taggedDot dotTen ∉ (denoteWhole (singleton 7#u32 dense)).dots := by
  apply expected_fresh
  · exact singleton_canonical _ _ (prefix_canonical_nonempty _ (by decide))
  · norm_num [singleton, dense, highWater, lookupRow, rowHigh, highWaterWord, Std.U64.max, Std.U64.numBits, UScalarTy.numBits]
  · rfl
  · rfl

theorem sparse_high_exception :
    metis.dot_set.reads.dot_set_next_dot_extraction_root (singleton 7#u32 sparse) 7#u32 =
        ok (singleton 7#u32 sparse, dotTwenty) ∧
      taggedDot dotTwenty ∉ (denoteWhole (singleton 7#u32 sparse)).dots := by
  apply expected_fresh
  · exact singleton_canonical _ _ sparse_canonical_nonempty
  · norm_num [singleton, sparse, highWater, lookupRow, rowHigh, highWaterWord, Std.U64.max, Std.U64.numBits, UScalarTy.numBits]
  · rfl
  · rfl

theorem other_stations_irrelevant :
    metis.dot_set.reads.dot_set_next_dot_extraction_root mixed 7#u32 = ok (mixed, dotTwenty) ∧
      taggedDot dotTwenty ∉ (denoteWhole mixed).dots := by
  apply expected_fresh
  · constructor
    · norm_num [mixed, RowsOrdered]
    · intro entry member
      simp [mixed] at member
      rcases member with rfl | rfl | rfl
      · exact prefix_canonical_nonempty _ (by decide)
      · exact sparse_canonical_nonempty
      · exact prefix_canonical_nonempty _ (by decide)
  · norm_num [mixed, sparse, highWater, lookupRow, rowHigh, highWaterWord, Std.U64.max, Std.U64.numBits, UScalarTy.numBits]
  · rfl
  · rfl

theorem near_max_fresh :
    metis.dot_set.reads.dot_set_next_dot_extraction_root (singleton 7#u32 nearMax) 7#u32 =
        ok (singleton 7#u32 nearMax, dotMax) ∧
      taggedDot dotMax ∉ (denoteWhole (singleton 7#u32 nearMax)).dots := by
  apply expected_fresh
  · exact singleton_canonical _ _ (prefix_canonical_nonempty _ (by decide))
  · norm_num [singleton, nearMax, highWater, lookupRow, rowHigh, highWaterWord, Std.U64.max, Std.U64.numBits, UScalarTy.numBits]
  · rfl
  · rfl

theorem saturated_max_reissues :
    metis.dot_set.reads.dot_set_next_dot_extraction_root (singleton 7#u32 saturated) 7#u32 =
        ok (singleton 7#u32 saturated, dotMax) ∧
      taggedDot dotMax ∈ (denoteWhole (singleton 7#u32 saturated)).dots := by
  obtain ⟨actual, call, stationEq, counterEq, held⟩ := next_dot_saturated
    (singleton 7#u32 saturated) 7#u32 (by
      norm_num [singleton, saturated, highWater, lookupRow, rowHigh, highWaterWord,
        Std.U64.max, Std.U64.numBits, UScalarTy.numBits])
  have same := dot_eq_of_fields actual dotMax stationEq (by
    simpa [dotMax, Std.U64.max, Std.U64.numBits, UScalarTy.numBits] using counterEq)
  simpa only [same] using And.intro call held

/-- This control rejects unconditional context freshness at saturation. -/
theorem saturated_freshness_rejected :
    ¬ ∃ dot,
      metis.dot_set.reads.dot_set_next_dot_extraction_root (singleton 7#u32 saturated) 7#u32 =
          ok (singleton 7#u32 saturated, dot) ∧
        taggedDot dot ∉ (denoteWhole (singleton 7#u32 saturated)).dots := by
  rintro ⟨dot, call, fresh⟩
  have same : dotMax = dot :=
    congrArg Prod.snd (Result.ok.inj (saturated_max_reissues.1.symm.trans call))
  exact fresh (by simpa only [same] using saturated_max_reissues.2)

/-- Reading the same retained context twice returns the same dot. This is not
    a claim that allocation reserves or updates frontend state. -/
theorem repeated_read_retains_context :
    (do
      let (retained, first) ← metis.dot_set.reads.dot_set_next_dot_extraction_root (singleton 7#u32 sparse) 7#u32
      let (retainedAgain, second) ← metis.dot_set.reads.dot_set_next_dot_extraction_root retained 7#u32
      ok (retainedAgain, first, second)) = ok (singleton 7#u32 sparse, dotTwenty, dotTwenty) := by
  simp only [sparse_high_exception.1, bind_tc_ok]
  change (do
    let (retainedAgain, second) ←
      metis.dot_set.reads.dot_set_next_dot_extraction_root (singleton 7#u32 sparse) 7#u32
    ok (retainedAgain, dotTwenty, second)) =
    ok (singleton 7#u32 sparse, dotTwenty, dotTwenty)
  simp only [sparse_high_exception.1, bind_tc_ok]
  rfl

end Minerva.Verification.DotSetNextDotExamples

/-- info: 'Minerva.Verification.DotSetNextDotExamples.empty_station' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotSetNextDotExamples.empty_station
/-- info: 'Minerva.Verification.DotSetNextDotExamples.missing_station' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotSetNextDotExamples.missing_station
/-- info: 'Minerva.Verification.DotSetNextDotExamples.dense_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotSetNextDotExamples.dense_prefix
/-- info: 'Minerva.Verification.DotSetNextDotExamples.sparse_high_exception' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotSetNextDotExamples.sparse_high_exception
/-- info: 'Minerva.Verification.DotSetNextDotExamples.other_stations_irrelevant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotSetNextDotExamples.other_stations_irrelevant
/-- info: 'Minerva.Verification.DotSetNextDotExamples.near_max_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotSetNextDotExamples.near_max_fresh
/-- info: 'Minerva.Verification.DotSetNextDotExamples.saturated_max_reissues' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotSetNextDotExamples.saturated_max_reissues
/-- info: 'Minerva.Verification.DotSetNextDotExamples.saturated_freshness_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotSetNextDotExamples.saturated_freshness_rejected
/-- info: 'Minerva.Verification.DotSetNextDotExamples.repeated_read_retains_context' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotSetNextDotExamples.repeated_read_retains_context
