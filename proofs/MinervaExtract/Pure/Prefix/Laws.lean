/- Complete bounded consuming-codec laws for canonical have-set frames. -/
import Pure.Prefix.Completeness

open Aeneas Aeneas.Std Result

namespace pure

namespace HaveSetCodec

namespace Bounded

/-- Every statically admissible bounded value decodes before an arbitrary
    suffix with its exact residual allowance. -/
theorem roundTrip {budget value input tail}
    (admissible : codec.admissible budget value)
    (spelling : input.val = (codec.encode value).val ++ tail.val) :
    ∃ remainder,
      codec.decode budget input = some (value, tail, remainder) := by
  rcases admissible with ⟨canonical, remainder, conservation⟩
  rcases canonical with
    ⟨_semantic, wire, _stations, _runs, _consumedEncoding,
      wireStations, wireRuns, _consumedWire, countAdmissible⟩
  let stationCount := countWord wire.blocks.length
  have countExact : wire.blocks.length = stationCount.val := by
    simp [stationCount, countWord_val,
      Nat.min_eq_right countAdmissible.1]
  have source : input.val = HAVE_SET_WIRE_V1 ::
      (core.num.U32.to_be_bytes stationCount).val ++
        wire.bytes ++ tail.val := by
    change input.val = encodedFrameBytes value.decoded ++ tail.val at spelling
    rw [spelling]
    unfold encodedFrameBytes
    rw [wireStations, wireRuns, WireFrame.encodedStations_eq]
    simp [stationCount, WireFrame.headers]
  have affordable : blockCost wire.runs ≤ budget.val := by
    change blockCost value.decoded.runs.val + remainder.val = budget.val at conservation
    rw [wireRuns] at conservation
    omega
  have complete := decode_prefix_with_budget_complete input budget wire
    stationCount tail.val countExact countAdmissible.2 source affordable
  generalize decodedEq : decode_prefix_with_budget input budget = decodedResult
    at complete
  cases decodedResult with
  | fail error => simp at complete
  | div => simp at complete
  | ok outcome =>
      rcases complete with
        ⟨success, rfl, stationsExact, runsExact, consumedExact, _within,
          allowanceExact, tailExact⟩
      have stationsField : success.decoded.stations =
          value.decoded.stations := by
        apply Subtype.ext
        exact stationsExact.trans wireStations.symm
      have runsField : success.decoded.runs = value.decoded.runs := by
        apply Subtype.ext
        exact runsExact.trans wireRuns.symm
      have consumedField : success.decoded.consumed =
          value.decoded.consumed := by
        apply UScalar.eq_of_val_eq
        exact consumedExact.trans _consumedWire.symm
      have decodedExact : success.decoded = value.decoded := by
        cases successDecodedEq : success.decoded with
        | mk successStations successRuns successConsumed =>
          cases valueDecodedEq : value.decoded with
          | mk valueStations valueRuns valueConsumed =>
            rw [successDecodedEq] at stationsField runsField consumedField
            rw [valueDecodedEq] at stationsField runsField consumedField
            simp only [PureDecoded.mk.injEq]
            exact ⟨stationsField, runsField, consumedField⟩
      have remainderExact : success.remaining_budget = remainder := by
        apply UScalar.eq_of_val_eq
        change blockCost value.decoded.runs.val + remainder.val = budget.val
          at conservation
        rw [wireRuns] at conservation
        omega
      have tailSliceExact : input.drop success.decoded.consumed = tail := by
        apply Subtype.ext
        exact tailExact
      have successExact : success =
          { decoded := value.decoded, remaining_budget := remainder } := by
        cases success
        simp_all
      subst success
      have packaged := valueOfSuccess_exact value remainder
      refine ⟨remainder, ?_⟩
      unfold codec decode
      simp only
      rw [decodedEq]
      simp [packaged, tailSliceExact]

/-- The generated bounded adapter satisfies the complete consuming-codec
    contract on its count-admissible canonical domain. -/
def laws : MinervaExtract.SliceConsumingPrefixCodec.Laws codec where
  roundTrip := roundTrip
  canonical := canonical
  staticSound := staticSound
  conserve := conserve

end Bounded

end HaveSetCodec

end pure

/-! The complete adapter laws reach no additional generated external. -/

/-- info: 'pure.HaveSetCodec.Bounded.roundTrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.HaveSetCodec.Bounded.roundTrip

/-- info: 'pure.HaveSetCodec.Bounded.laws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.HaveSetCodec.Bounded.laws
