import Station.Observations
import ScalarLiterals
import Minerva.Order.FiniteSupportMembership

/-! Actual next-dot correspondence on the enrolled executable carrier.
NativeCollectionModelAdequacy, NativeNonzeroPrimitiveAdequacy, TranslationAdequacy
and SourceToBinaryPreservation remain independent premises. Freshness is relative
to canonical represented support below saturation; no historical issuance,
reservation, full caller stability or frontend exhaustion rejection is proved. -/

open Aeneas Aeneas.Std Result
open minerva Station

set_option maxHeartbeats 2000000
set_option linter.dupNamespace false
set_option linter.unusedSimpArgs false

namespace Minerva.Verification.DotSetNextDot

attribute [local simp] Minerva.Order.FiniteSupportConstructors.mem_unionNat
  Minerva.Order.FiniteSupportConstructors.mem_interval Minerva.Order.FiniteSupportConstructors.mem_ofNatList
  Minerva.Order.FiniteSupportConstructors.ofNatList_nil Minerva.Order.FiniteSupportConstructors.unionNat_empty

namespace NonzeroModel

theorem minimum_exact :
    core.num.nonzero.NonZeroU64NonZeroU64Inner.MIN =
      ok (⟨1#u64, by decide⟩ : NonzeroCounter) := rfl

theorem saturating_add_complete (value : NonzeroCounter) (delta : Std.U64) :
    ∃ output,
      core.num.nonzero.NonZeroU64NonZeroU64Inner.saturating_add value delta = ok output ∧
      output.val.val = min (2 ^ 64 - 1) (value.val.val + delta.val) ∧
      1 ≤ output.val.val := by
  unfold core.num.nonzero.NonZeroU64NonZeroU64Inner.saturating_add
  refine ⟨_, rfl, ?_, ?_⟩
  · exact MinervaExtract.ScalarSaturation.u64_saturating_add_val value.val delta
  · change 1 ≤ (core.num.U64.saturating_add value.val delta).val
    rw [MinervaExtract.ScalarSaturation.u64_saturating_add_val]
    apply le_min
    · decide
    · have positive := value.property
      omega

end NonzeroModel

/-- info: 'Minerva.Verification.DotSetNextDot.NonzeroModel.minimum_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotSetNextDot.NonzeroModel.minimum_exact
/-- info: 'Minerva.Verification.DotSetNextDot.NonzeroModel.saturating_add_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotSetNextDot.NonzeroModel.saturating_add_complete


/-- The existing ordered-set last observation, falling back to the compact floor. -/
abbrev rowHigh := Station.highWaterWord

/-- Station lookup observation shared with the existing executable map model. -/
def highWater (context : WholeState) (station : Std.U32) : Std.U64 :=
  match lookupRow station context.stations.entries with
  | none => MinervaExtract.ScalarLiterals.zeroU64
  | some row => rowHigh row

theorem row_high_water_normal (row : State) :
    metis.dot_set.station.StationDots.high_water row = ok (rowHigh row) := by
  exact Station.station_high_water_exact row

theorem high_water_of_normal (context : WholeState) (station : Std.U32) :
    metis.dot_set.reads.DotSet.high_water_of context station = ok (highWater context station) := by
  rcases context with ⟨⟨entries⟩⟩
  unfold metis.dot_set.reads.DotSet.high_water_of
  rw [get_u32_eq_lookupRow]
  simp only [bind_tc_ok]
  cases found : lookupRow station entries <;>
    simp [highWater, found, row_high_water_normal]

/-- Actual generated next_dot normally returns the requested station and a
    positive counter equal to the modeled capped increment. -/
theorem next_dot_normal (context : WholeState) (station : Std.U32) :
    ∃ dot,
      metis.dot_set.reads.DotSet.next_dot context station = ok dot ∧
      dot.station = station ∧
      dot.counter.val.val = min (2 ^ 64 - 1) (1 + (highWater context station).val) ∧
      1 ≤ dot.counter.val.val := by
  obtain ⟨counter, counterCall, counterValue, counterPositive⟩ :=
    NonzeroModel.saturating_add_complete (⟨MinervaExtract.ScalarLiterals.oneU64, by decide⟩ : NonzeroCounter)
      (highWater context station)
  refine ⟨{ station, counter }, ?_, rfl, ?_, counterPositive⟩
  · unfold metis.dot_set.reads.DotSet.next_dot
    rw [high_water_of_normal]
    simp only [core.num.nonzero.NonZeroU64NonZeroU64Inner.MIN, bind_tc_ok, counterCall,
      metis.dot.Dot.new]
  · have oneValue : MinervaExtract.ScalarLiterals.oneU64.val = 1 := rfl
    simpa only [oneValue] using counterValue

/-- The private consuming contact retains the identical context owner alongside
    the actual normal next_dot return. -/
theorem next_dot_complete (context : WholeState) (station : Std.U32) :
    ∃ dot,
      metis.dot_set.reads.dot_set_next_dot_extraction_root context station = ok (context, dot) ∧
      dot.station = station ∧
      dot.counter.val.val = min (2 ^ 64 - 1) (1 + (highWater context station).val) ∧
      1 ≤ dot.counter.val.val := by
  obtain ⟨dot, call, sameStation, counterValue, positive⟩ := next_dot_normal context station
  refine ⟨dot, ?_, sameStation, counterValue, positive⟩
  simp [metis.dot_set.reads.dot_set_next_dot_extraction_root, call]

theorem row_high_bound (row : State) (canonical : Canonical row)
    (counter : Nat) (member : counter ∈ denote row) : counter ≤ (rowHigh row).val := by
  exact (Station.highWaterWord_spec row canonical).1 counter member

theorem high_water_bound (context : WholeState) (station : Std.U32)
    (canonical : WholeCanonical context) (counter : Nat)
    (member : (station.val, counter) ∈ (denoteWhole context).dots) :
    counter ≤ (highWater context station).val := by
  change (station.val, counter) ∈ (denoteRows context.stations.entries).dots at member
  obtain ⟨heldStation, row, inRows, sameStation, inRow⟩ := mem_denoteRows_iff.mp member
  have same : heldStation = station := UScalar.eq_of_val_eq sameStation.symm
  subst heldStation
  have found := lookupRow_eq_some_of_mem station row context.stations.entries canonical.1 inRows
  simpa [highWater, found] using row_high_bound row (canonical.2 (station, row) inRows).1 counter inRow

/-- Below saturation the exact captured return is one higher and absent from
    represented support. This is context-relative freshness, not reservation. -/
theorem next_dot_fresh (context : WholeState) (station : Std.U32)
    (canonical : WholeCanonical context)
    (nonsaturated : (highWater context station).val < Std.U64.max) :
    ∃ dot,
      metis.dot_set.reads.dot_set_next_dot_extraction_root context station = ok (context, dot) ∧
      dot.station = station ∧ dot.counter.val.val = (highWater context station).val + 1 ∧
      1 ≤ dot.counter.val.val ∧ taggedDot dot ∉ (denoteWhole context).dots := by
  obtain ⟨dot, call, sameStation, capped, positive⟩ := next_dot_complete context station
  have within : 1 + (highWater context station).val ≤ 2 ^ 64 - 1 := by
    simp only [Std.U64.max, Std.U64.numBits, UScalarTy.numBits] at nonsaturated
    omega
  have counterEq : dot.counter.val.val = (highWater context station).val + 1 := by
    rw [capped, min_eq_right within]
    omega
  refine ⟨dot, call, sameStation, counterEq, positive, ?_⟩
  intro held
  have member : (station.val, dot.counter.val.val) ∈ (denoteWhole context).dots := by
    simpa [taggedDot, sameStation] using held
  have bounded := high_water_bound context station canonical dot.counter.val.val member
  omega

private theorem row_high_supported (row : State) (positive : 1 ≤ (rowHigh row).val) :
    (rowHigh row).val ∈ denote row := by
  cases lastEq : row.above.entries.getLast? with
  | none =>
      have empty := List.getLast?_eq_none_iff.mp lastEq
      simpa [denote, exceptionDots, rowHigh, highWaterWord, lastEq, empty] using positive
  | some last =>
      have member := List.mem_of_getLast? lastEq
      simp only [rowHigh, highWaterWord, lastEq, Option.getD_some, denote, Minerva.Order.FiniteSupportConstructors.mem_unionNat]
      apply Or.inr
      change last.val ∈ Minerva.Order.FiniteSupportConstructors.ofNatList (row.above.entries.map UScalar.val)
      exact (Minerva.Order.FiniteSupportConstructors.mem_ofNatList _ _).mpr (List.mem_map.mpr ⟨last, member, rfl⟩)

theorem positive_high_supported (context : WholeState) (station : Std.U32)
    (positive : 1 ≤ (highWater context station).val) :
    (station.val, (highWater context station).val) ∈ (denoteWhole context).dots := by
  cases found : lookupRow station context.stations.entries with
  | none =>
      have zeroValue : MinervaExtract.ScalarLiterals.zeroU64.val = 0 := rfl
      simp [highWater, found, zeroValue] at positive
  | some row =>
      have inRows := lookupRow_eq_some_mem station row context.stations.entries found
      have positiveRow : 1 ≤ (rowHigh row).val := by simpa [highWater, found] using positive
      change (station.val, (highWater context station).val) ∈ (denoteRows context.stations.entries).dots
      apply mem_denoteRows_iff.mpr
      exact ⟨station, row, inRows, rfl, by simpa [highWater, found] using row_high_supported row positiveRow⟩

/-- At MAX the actual captured operation returns MAX normally and re-issues
    an already represented event. Frontend exhaustion rejection is separate. -/
theorem next_dot_saturated (context : WholeState) (station : Std.U32)
    (saturated : (highWater context station).val = Std.U64.max) :
    ∃ dot,
      metis.dot_set.reads.dot_set_next_dot_extraction_root context station = ok (context, dot) ∧
      dot.station = station ∧ dot.counter.val.val = Std.U64.max ∧
      taggedDot dot ∈ (denoteWhole context).dots := by
  obtain ⟨dot, call, sameStation, capped, _⟩ := next_dot_complete context station
  have counterEq : dot.counter.val.val = Std.U64.max := by
    rw [capped, saturated]
    simp [Std.U64.max, Std.U64.numBits, UScalarTy.numBits]
  have highPositive : 1 ≤ (highWater context station).val := by
    rw [saturated]
    simp only [Std.U64.max, Std.U64.numBits, UScalarTy.numBits]
    decide
  refine ⟨dot, call, sameStation, counterEq, ?_⟩
  have member := positive_high_supported context station highPositive
  simpa [taggedDot, sameStation, counterEq, saturated] using member

end Minerva.Verification.DotSetNextDot

/-- info: 'Minerva.Verification.DotSetNextDot.row_high_water_normal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotSetNextDot.row_high_water_normal
/-- info: 'Minerva.Verification.DotSetNextDot.high_water_of_normal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotSetNextDot.high_water_of_normal
/-- info: 'Minerva.Verification.DotSetNextDot.next_dot_normal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotSetNextDot.next_dot_normal
/-- info: 'Minerva.Verification.DotSetNextDot.next_dot_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotSetNextDot.next_dot_complete
/-- info: 'Minerva.Verification.DotSetNextDot.row_high_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotSetNextDot.row_high_bound
/-- info: 'Minerva.Verification.DotSetNextDot.high_water_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotSetNextDot.high_water_bound
/-- info: 'Minerva.Verification.DotSetNextDot.next_dot_fresh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotSetNextDot.next_dot_fresh
/-- info: 'Minerva.Verification.DotSetNextDot.positive_high_supported' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotSetNextDot.positive_high_supported
/-- info: 'Minerva.Verification.DotSetNextDot.next_dot_saturated' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotSetNextDot.next_dot_saturated
