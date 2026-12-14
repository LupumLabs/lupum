/- Canonical meaning of generated decoder success. -/
import Pure.Prefix.Loop
import Pure.Cost
import Span.Consume

open Aeneas Aeneas.Std Result

namespace pure

/-- Semantic and wire-canonical meaning of a decoder success. -/
def CanonicalDecoded (initialBudget : Std.U64)
    (success : PureDecodeSuccess) : Prop :=
  ∃ frame : CanonicalFrame,
    ∃ wire : WireFrame,
      flatStationValues success.decoded.stations.val = frame.headers ∧
        flatRunValues success.decoded.runs.val = frame.flatRuns ∧
        frame.cost + success.remaining_budget.val = initialBudget.val ∧
        success.decoded.stations.val = wire.headers ∧
        success.decoded.runs.val = wire.runs ∧
        success.decoded.consumed.val = 5 + wire.bytes.length ∧
        wire.CountAdmissible

/-- Exact generated conservation supplies the consuming-codec fit witness. -/
theorem CanonicalDecoded.fits {initialBudget : Std.U64}
    {success : PureDecodeSuccess}
    (canonical : CanonicalDecoded initialBudget success) :
    ∃ frame : CanonicalFrame,
      flatStationValues success.decoded.stations.val = frame.headers ∧
        flatRunValues success.decoded.runs.val = frame.flatRuns ∧
        MinervaExtract.ConsumingPrefixCodec.Fits frame.cost
          initialBudget.val := by
  rcases canonical with ⟨frame, _, hStations, hRuns, hConserve, _⟩
  exact ⟨frame, hStations, hRuns, success.remaining_budget.val, hConserve⟩

/-- Generated cost recomputation agrees with the decoder's exact allowance
    conservation. -/
theorem CanonicalDecoded.admissionCost {initialBudget : Std.U64}
    {success : PureDecodeSuccess}
    (canonical : CanonicalDecoded initialBudget success) :
    success.decoded.admission_cost ⦃ cost =>
      cost.val + success.remaining_budget.val = initialBudget.val ⦄ := by
  rcases canonical with ⟨frame, _, _, hRuns, hConserve, _⟩
  have frameWithin : frame.cost ≤ Std.U64.max := by
    have initialBound := initialBudget.hBounds
    simp only [Std.U64.max, Std.U64.numBits, UScalarTy.numBits] at *
    omega
  step with (success.decoded.admission_cost_frame frame hRuns frameWithin)
  omega

/-- Every generated decoder success is one bounded canonical frame and
    consumes only bytes from the supplied slice. -/
theorem decode_prefix_with_budget_frame
    (bytes : Slice Std.U8) (initialBudget : Std.U64) :
    decode_prefix_with_budget bytes initialBudget ⦃ result =>
      match result with
      | .Ok success =>
          success.decoded.consumed.val ≤ bytes.length ∧
            CanonicalDecoded initialBudget success ∧
            bytes.val.take success.decoded.consumed.val =
              encodedFrameBytes success.decoded
      | .Err _ => True ⦄ := by
  unfold decode_prefix_with_budget
  simp only
  split
  · simp
  · rename_i hLength
    rw [wire_header_len_eq] at hLength
    step
    split
    · simp
    · step with (be_u32_bytes bytes 1#usize (by
        scalar_tac))
      have hEmpty :
          ActiveFrameState bytes
            (bytes.val.take HAVE_SET_WIRE_HEADER_LEN.val) initialBudget
            (alloc.vec.Vec.new (Std.U32 × Std.U64))
            (alloc.vec.Vec.new FlatRun) none initialBudget
            HAVE_SET_WIRE_HEADER_LEN 0#u32 none := by
        constructor
        · intro _
          exact ⟨CanonicalFrame.empty, by simp [flatStationValues],
            by simp [flatRunValues], by simp, rfl, by simp⟩
        · intro _
          exact ⟨WireFrame.empty, rfl, rfl, rfl, rfl, by simp,
            by simp [WireFrame.CountAdmissible, WireFrame.empty], by simp⟩
      step with decode_prefix_with_budget_loop_frame
        (framePrefix := bytes.val.take HAVE_SET_WIRE_HEADER_LEN.val)
        (initialBudget := initialBudget) (hFrame := hEmpty) by
          simp only [wire_header_len_eq]
          scalar_tac
      cases refusal with
      | none =>
          simp only at pos_post1 pos_post2 ⊢
          rcases pos_post2 (by simp) with ⟨semantic, wire⟩
          rcases semantic with ⟨frame, hStations, hRuns, hCost, hCount⟩
          rcases wire with
            ⟨wireFrame, hWireStations, hWireRuns, hWireCount, hWireBytes,
              hWireAdmissible⟩
          have hConsumed := congrArg List.length hWireBytes
          simp only [List.length_take, Nat.min_eq_left pos_post1,
            List.length_append] at hConsumed
          have hHeaderWithin : HAVE_SET_WIRE_HEADER_LEN.val ≤
              bytes.length := by
            rw [wire_header_len_eq]
            scalar_tac
          rw [Nat.min_eq_left hHeaderWithin, wire_header_len_eq] at hConsumed
          refine ⟨pos_post1,
            ⟨frame, wireFrame, hStations, hRuns, hCost,
              hWireStations, hWireRuns, hConsumed, hWireAdmissible⟩, ?_⟩
          have hVersion : version = HAVE_SET_WIRE_V1 := by
            apply UScalar.eq_of_val_eq
            scalar_tac
          have hFirstByte : bytes.val.take 1 = [version] := by
            cases hBytes : bytes.val with
            | nil =>
                simp [hBytes] at hLength
            | cons first rest =>
                have firstExact : version = first := by
                  simpa [hBytes] using version_post
                rw [← firstExact]
                rfl
          have hFrameHeader :
              bytes.val.take HAVE_SET_WIRE_HEADER_LEN.val =
                HAVE_SET_WIRE_V1 ::
                  (core.num.U32.to_be_bytes station_count).val := by
            rw [wire_header_len_eq]
            apply (v1_header_bytes_iff bytes station_count (by
              simpa [wire_header_len_eq] using hHeaderWithin)).2
            exact ⟨by simpa [hVersion] using hFirstByte,
              station_count_post⟩
          have hTail : encodedStations stations.val runs.val =
              wireFrame.bytes := by
            rw [hWireStations, hWireRuns]
            exact wireFrame.encodedStations_eq
          have hCountWord : countWord stations.val.length = station_count := by
            rw [hWireStations, WireFrame.headers, List.length_map,
              hWireCount, countWord_u32]
          rw [hWireBytes, hFrameHeader]
          unfold encodedFrameBytes
          rw [hCountWord, hTail]
      | some error => simp

/-- Every successful decode splits the supplied bytes into its canonical
    frame spelling and the untouched suffix. -/
theorem decode_prefix_with_budget_decomposition
    (bytes : Slice Std.U8) (initialBudget : Std.U64) :
    decode_prefix_with_budget bytes initialBudget ⦃ result =>
      match result with
      | .Ok success =>
          bytes.val = encodedFrameBytes success.decoded ++
            bytes.val.drop success.decoded.consumed.val
      | .Err _ => True ⦄ := by
  apply WP.spec_mono (decode_prefix_with_budget_frame bytes initialBudget)
  intro result state
  cases result with
  | Err => simp
  | Ok success =>
      simp only
      rcases state with ⟨_, _, hPrefix⟩
      rw [← hPrefix]
      exact (List.take_append_drop success.decoded.consumed.val bytes.val).symm

/-- Re-encoding a successful decoded value reproduces exactly the accepted
    input prefix. -/
theorem decode_prefix_with_budget_reencode
    (bytes : Slice Std.U8) (initialBudget : Std.U64) :
    decode_prefix_with_budget bytes initialBudget ⦃ result =>
      match result with
      | .Ok success =>
          success.decoded.encode ⦃ encoded =>
            encoded.val = bytes.val.take success.decoded.consumed.val ⦄
      | .Err _ => True ⦄ := by
  apply WP.spec_mono (decode_prefix_with_budget_frame bytes initialBudget)
  intro result state
  cases result with
  | Err => simp
  | Ok success =>
      simp only
      rcases state with ⟨_, _, hPrefix⟩
      have capacity : (encodedFrameBytes success.decoded).length ≤
          Std.Usize.max := by
        rw [← hPrefix, List.length_take]
        exact (Nat.min_le_right _ _).trans bytes.property
      step with success.decoded.encode_exact capacity
      simp_all

end pure

/-! Decoder success reaches no quarantined generated external. -/

/-- info: 'pure.decode_prefix_with_budget_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.decode_prefix_with_budget_frame

/-- info: 'pure.decode_prefix_with_budget_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.decode_prefix_with_budget_decomposition

/-- info: 'pure.decode_prefix_with_budget_reencode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.decode_prefix_with_budget_reencode

/-- info: 'pure.CanonicalDecoded.fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.CanonicalDecoded.fits

/-- info: 'pure.CanonicalDecoded.admissionCost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.CanonicalDecoded.admissionCost
