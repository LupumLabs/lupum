/- Exact whole-map preflight for the checked have-set v1 encoder. -/
import CollectionBounds
import ScalarSaturation
import Station.Encoder

open Aeneas Aeneas.Std Result ControlFlow Error WP
open minerva

namespace Station.EncoderPlan

abbrev Entry := Std.U32 × Station.State
abbrev Plan := minerva.metis.dot_set.wire.V1EncodePlan

/-- Bytes contributed by one station after the five-byte frame header. -/
def rowLength (entry : Entry) : Nat :=
  16 + Encoder.runStarts none entry.2.above.entries * 16

/-- Bytes contributed by a suffix of station rows. -/
def rowsLength (entries : List Entry) : Nat :=
  (entries.map rowLength).sum

/-- Exact v1 byte length represented by the concrete map carrier. -/
def encodedLength (entries : List Entry) : Nat :=
  5 + rowsLength entries

/-- Exact exceptional-dot budget represented by the concrete map carrier. -/
def exceptionCount (entries : List Entry) : Nat :=
  (entries.map fun entry => entry.2.above.entries.length).sum

/-- Inputs on which every checked v1 count and host-sized total is exact. -/
structure Admissible (entries : List Entry) : Prop where
  stationCount : entries.length ≤ Std.U32.max
  rowSets : ∀ entry ∈ entries,
    entry.2.above.entries.length ≤ Std.Usize.max
  runCounts : ∀ entry ∈ entries,
    Encoder.runStarts none entry.2.above.entries ≤ Std.U32.max
  encodedLength : encodedLength entries ≤ Std.Usize.max
  exceptionCount : exceptionCount entries ≤ Std.Usize.max

/-- The concrete plan fields retain the total observers without truncation. -/
def Exact (entries : List Entry) (plan : Plan) : Prop :=
  plan.station_count.val = entries.length ∧
    plan.encoded_len.val = encodedLength entries ∧
    plan.required_budget.val = exceptionCount entries

private theorem usize_saturating_mul_val (left right : Std.Usize) :
    (UScalar.saturating_mul left right).val =
      min Std.Usize.max (left.val * right.val) := by
  have leftBound := left.hBounds
  have rightBound := right.hBounds
  simp only [UScalar.saturating_mul, UScalar.max_def, UScalar.val,
    Std.Usize.max, Std.Usize.numBits] at *
  rw [BitVec.toNat_ofNat]
  simp only [UScalarTy.numBits] at *
  cases System.Platform.numBits_eq <;> simp_all

private theorem saturating_mul_exact (left right : Std.Usize)
    (within : left.val * right.val ≤ Std.Usize.max) :
    core.num.Usize.saturating_mul left right
      ⦃ product => product.val = left.val * right.val ⦄ := by
  unfold core.num.Usize.saturating_mul
  simp only [WP.spec_ok]
  rw [usize_saturating_mul_val]
  omega

private theorem station_count_exact (count : Std.Usize)
    (within : count.val ≤ Std.U32.max) :
    minerva.metis.dot_set.wire.station_count_v1 count
      ⦃ result => ∃ word, result = .Ok word ∧ word.val = count.val ⦄ := by
  unfold minerva.metis.dot_set.wire.station_count_v1
  step
  rcases r_post1 within with ⟨word, rfl, wordExact⟩
  simp [core.result.Result.map_err]
  exact wordExact

/-- A representable generated run count converts without loss. -/
theorem run_count_exact (station : Std.U32) (count : Std.Usize)
    (within : count.val ≤ Std.U32.max) :
    minerva.metis.dot_set.wire.run_count_v1 station count
      ⦃ result => ∃ word, result = .Ok word ∧ word.val = count.val ⦄ := by
  unfold minerva.metis.dot_set.wire.run_count_v1
  step
  rcases r_post1 within with ⟨word, rfl, wordExact⟩
  simp [core.result.Result.map_err]
  exact wordExact

private theorem for_set_loop_exact
    (iter : alloc.collections.btree.map.Iter Std.U32 Station.State)
    (stationCount : Std.U32) (encoded exceptions : Std.Usize)
    (rowsValid : ∀ entry ∈ iter.remaining,
      entry.2.above.entries.length ≤ Std.Usize.max ∧
        Encoder.runStarts none entry.2.above.entries ≤ Std.U32.max)
    (encodedWithin : encoded.val + rowsLength iter.remaining ≤ Std.Usize.max)
    (exceptionsWithin : exceptions.val + exceptionCount iter.remaining ≤
      Std.Usize.max) :
    minerva.metis.dot_set.wire.V1EncodePlan.for_set_loop iter stationCount
        encoded exceptions
      ⦃ result => ∃ plan,
        result = .Ok plan ∧
          plan.station_count = stationCount ∧
          plan.encoded_len.val = encoded.val + rowsLength iter.remaining ∧
          plan.required_budget.val =
            exceptions.val + exceptionCount iter.remaining ⦄ := by
  unfold minerva.metis.dot_set.wire.V1EncodePlan.for_set_loop
  let targetLength := encoded.val + rowsLength iter.remaining
  let targetExceptions := exceptions.val + exceptionCount iter.remaining
  apply loop.spec_decr_nat
    (measure := fun state :
      alloc.collections.btree.map.Iter Std.U32 Station.State ×
        Std.Usize × Std.Usize => state.1.remaining.length)
    (inv := fun state =>
      state.2.1.val + rowsLength state.1.remaining = targetLength ∧
        state.2.2.val + exceptionCount state.1.remaining = targetExceptions ∧
        (∀ entry ∈ state.1.remaining,
          entry.2.above.entries.length ≤ Std.Usize.max ∧
            Encoder.runStarts none entry.2.above.entries ≤ Std.U32.max) ∧
        state.2.1.val + rowsLength state.1.remaining ≤ Std.Usize.max ∧
        state.2.2.val + exceptionCount state.1.remaining ≤ Std.Usize.max)
    (post := fun result => ∃ plan,
      result = .Ok plan ∧
        plan.station_count = stationCount ∧
        plan.encoded_len.val = targetLength ∧
        plan.required_budget.val = targetExceptions)
    (body := fun state =>
      minerva.metis.dot_set.wire.V1EncodePlan.for_set_loop.body stationCount
        state.1 state.2.1 state.2.2)
    (x := (iter, encoded, exceptions))
  · rintro ⟨⟨remaining⟩, currentLength, currentExceptions⟩ invariant
    cases remaining with
    | nil =>
        simp [minerva.metis.dot_set.wire.V1EncodePlan.for_set_loop.body,
          alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next,
          minerva.metis.dot_set.wire.error.HaveSetDecodeBudget.new,
          rowsLength, exceptionCount] at invariant ⊢
        exact ⟨invariant.1, invariant.2.1⟩
    | cons entry rest =>
        rcases entry with ⟨station, slot⟩
        have rowValid := invariant.2.2.1 (station, slot) (by simp)
        unfold minerva.metis.dot_set.wire.V1EncodePlan.for_set_loop.body
        simp only [
          alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next,
          bind_tc_ok]
        step with (Encoder.maximal_run_count_exact slot.above rowValid.1) as
          ⟨runCount, runCountExact⟩
        have runWithin : runCount.val ≤ Std.U32.max := by
          rw [runCountExact]
          exact rowValid.2
        step with (run_count_exact station runCount runWithin) as
          ⟨runResult, runWord, runOk, runWordExact⟩
        rw [runOk]
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
        have rowLengthWithin :
            currentLength.val + 16 + runCount.val * 16 + rowsLength rest ≤
              Std.Usize.max := by
          simpa [rowsLength, rowLength, runCountExact, Nat.add_assoc] using
            invariant.2.2.2.1
        have exceptionWithin :
            currentExceptions.val + slot.above.entries.length +
                exceptionCount rest ≤ Std.Usize.max := by
          simpa [exceptionCount, Nat.add_assoc] using invariant.2.2.2.2
        simp [minerva.metis.dot_set.wire.HAVE_SET_STATION_LEN,
          minerva.metis.dot_set.wire.HAVE_SET_RUN_LEN]
        step*
        simp only [lift, bind_tc_ok]
        step*
        have runMulWithin : runCount.val * i2.val ≤ Std.Usize.max := by
          rw [i2_post]
          omega
        step with (saturating_mul_exact runCount i2 runMulWithin) as
          ⟨runBytes, runBytesExact⟩
        step with
          (MinervaExtract.CollectionBounds.btree_set_len_exact
            slot.above rowValid.1) as
          ⟨setLength, setLengthExact⟩
        have stationAddWithin : currentLength.val + i.val ≤ Std.Usize.max := by
          rw [i_post, x_post]
          omega
        have rowAddWithin :
            (core.num.Usize.saturating_add currentLength i).val +
                runBytes.val ≤ Std.Usize.max := by
          rw [MinervaExtract.ScalarSaturation.usize_saturating_add_exact
              currentLength i stationAddWithin,
            runBytesExact, i_post, x_post, i2_post]
          omega
        have exceptionAddWithin :
            currentExceptions.val + setLength.val ≤ Std.Usize.max := by
          rw [setLengthExact]
          omega
        rw [MinervaExtract.ScalarSaturation.usize_saturating_add_exact
              _ _ rowAddWithin,
          MinervaExtract.ScalarSaturation.usize_saturating_add_exact
              _ _ exceptionAddWithin,
          MinervaExtract.ScalarSaturation.usize_saturating_add_exact
              currentLength i stationAddWithin,
          runBytesExact, setLengthExact, i_post, x_post, i2_post]
        constructor
        · simpa [rowsLength, rowLength, runCountExact, Nat.add_assoc] using
            invariant.1
        · constructor
          · simpa [exceptionCount, Nat.add_assoc] using invariant.2.1
          · constructor
            · intro followingStation followingSlot member
              exact invariant.2.2.1 (followingStation, followingSlot)
                (by simp [member])
            · constructor <;> omega
  · simpa only using ⟨rfl, rfl, rowsValid, encodedWithin, exceptionsWithin⟩

/-- Successful whole-map preflight retains every checked count and total exactly. -/
theorem for_set_exact (dots : minerva.metis.dot_set.DotSet)
    (admissible : Admissible dots.stations.entries) :
    minerva.metis.dot_set.wire.V1EncodePlan.for_set dots
      ⦃ result => ∃ plan, result = .Ok plan ∧ Exact dots.stations.entries plan ⦄ := by
  have mapWithin : dots.stations.entries.length ≤ Std.Usize.max := by
    have := admissible.stationCount
    scalar_tac
  unfold minerva.metis.dot_set.wire.V1EncodePlan.for_set
  step with
    (MinervaExtract.CollectionBounds.btree_map_len_exact
      dots.stations mapWithin) as
    ⟨mapLength, mapLengthExact⟩
  have stationWithin : mapLength.val ≤ Std.U32.max := by
    rw [mapLengthExact]
    exact admissible.stationCount
  step with (station_count_exact mapLength stationWithin) as
    ⟨stationCount, stationResult, stationOk, stationCountExact⟩
  rw [stationOk]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
    SharedABTreeMap.Insts.CoreIterTraitsCollectIntoIteratorPairSharedAKSharedAVIter.into_iter]
  have rowsValid : ∀ entry ∈ dots.stations.entries,
      entry.2.above.entries.length ≤ Std.Usize.max ∧
        Encoder.runStarts none entry.2.above.entries ≤ Std.U32.max := by
    intro entry member
    exact ⟨admissible.rowSets entry member, admissible.runCounts entry member⟩
  have encodedWithin :
      minerva.metis.dot_set.wire.pure.HAVE_SET_WIRE_HEADER_LEN.val +
          rowsLength dots.stations.entries ≤ Std.Usize.max := by
    simpa [minerva.metis.dot_set.wire.pure.HAVE_SET_WIRE_HEADER_LEN,
      encodedLength] using admissible.encodedLength
  have exceptionsWithin :
      (0#usize).val + exceptionCount dots.stations.entries ≤
        Std.Usize.max := by
    simpa using admissible.exceptionCount
  step with (for_set_loop_exact
    ({ remaining := dots.stations.entries } :
      alloc.collections.btree.map.Iter Std.U32 Station.State)
    stationCount minerva.metis.dot_set.wire.pure.HAVE_SET_WIRE_HEADER_LEN
    0#usize rowsValid encodedWithin exceptionsWithin) as
      ⟨plan, planResult, planOk, countField, lengthField, budgetField⟩
  refine ⟨plan, planOk, ?_⟩
  constructor
  · rw [countField, stationCountExact, mapLengthExact]
  · constructor
    · simpa [Exact, encodedLength,
        minerva.metis.dot_set.wire.pure.HAVE_SET_WIRE_HEADER_LEN] using
        lengthField
    · simpa [Exact] using budgetField

/-- info: 'Station.EncoderPlan.run_count_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Station.EncoderPlan.run_count_exact

/-- info: 'Station.EncoderPlan.for_set_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Station.EncoderPlan.for_set_exact

end Station.EncoderPlan
