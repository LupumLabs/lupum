/- Exact checked byte range of the public have-set codec. -/
import HaveSetAdapter.Completeness
import Pure.Prefix.Laws

open Aeneas Aeneas.Std Result WP
open minerva

namespace HaveSetAdapter

/-- Whole-frame acceptance at some caller-supplied budget. -/
def AcceptedWhole (bytes : Slice Std.U8) (dots : WholeState) : Prop :=
  ∃ budget : PublicBudget,
    metis.dot_set.wire.dot_set_from_bytes_with_budget_extraction_root
        bytes budget = ok (.Ok dots)

/-- Membership in one map's checked encoder byte range. -/
def InCheckedRange (dots : WholeState) (bytes : Slice Std.U8) : Prop :=
  metis.dot_set.wire.DotSet.encode_v1 dots ⦃ result =>
    ∃ encoded,
      result = .Ok encoded ∧ encoded.bytes.val = bytes.val ⦄

/-- A checked map has one canonical byte spelling. -/
theorem inCheckedRange_iff_canonicalBytes
    (dots : WholeState) (bytes : Slice Std.U8)
    (canonical : Station.WholeCanonical dots)
    (admissible : Station.EncoderPlan.Admissible dots.stations.entries) :
    InCheckedRange dots bytes ↔
      bytes.val = (Station.canonicalFrame dots canonical).encodedBytes := by
  unfold InCheckedRange
  have encodedExact :=
    Station.EncoderBytes.encode_v1_exact dots canonical admissible
  generalize encodeStep : metis.dot_set.wire.DotSet.encode_v1 dots = result
    at encodedExact ⊢
  cases result with
  | fail error => simp at encodedExact
  | div => simp at encodedExact
  | ok output =>
      rcases encodedExact with
        ⟨encoded, outputExact, bytesExact, _budgetExact⟩
      subst output
      simp only [WP.spec_ok]
      have bytesCanonical : encoded.bytes.val =
          (Station.canonicalFrame dots canonical).encodedBytes :=
        bytesExact.trans
          (Station.EncoderBytes.encodedFrame_canonicalBytes dots canonical)
      constructor
      · rintro ⟨candidate, candidateExact, candidateBytes⟩
        have candidateEq : encoded = candidate :=
          core.result.Result.Ok.inj candidateExact
        subst candidate
        exact candidateBytes.symm.trans bytesCanonical
      · intro canonicalBytes
        exact ⟨encoded, rfl, bytesCanonical.trans canonicalBytes.symm⟩

/-- On the checked canonical domain, public whole-frame acceptance and encoder
    range membership coincide exactly. -/
theorem acceptedWhole_iff_inCheckedRange
    (dots : WholeState) (bytes : Slice Std.U8)
    (canonical : Station.WholeCanonical dots)
    (admissible : Station.EncoderPlan.Admissible dots.stations.entries) :
    AcceptedWhole bytes dots ↔ InCheckedRange dots bytes := by
  constructor
  · rintro ⟨budget, decodedWhole⟩
    have wholeRelation := fromBytesWithBudget_relation bytes budget
      (.Ok dots) decodedWhole
    cases wholeRelation with
    | success _ tail prefixStep tailEmpty =>
        have prefixRoot :
            metis.dot_set.wire.dot_set_from_prefix_with_budget_extraction_root
                bytes budget =
              ok (.Ok (dots, tail)) := by
          exact prefixStep
        have related := extraction_root_relation bytes budget
          (.Ok (dots, tail)) prefixRoot
        change SuccessRelation bytes budget dots tail at related
        rcases related with
          ⟨success, frame, decoded, stations, runs, _allowance,
            collection, tailExact⟩
        have decodedRefines : Station.RefinesFrame dots frame :=
          FlatToMap.refinesFrame stations runs collection
        have frameExact :
            frame = Station.canonicalFrame dots canonical :=
          Station.refinesFrame_unique decodedRefines
            (Station.canonicalFrame_refines dots canonical)
        have decomposition := pure.decode_prefix_with_budget_decomposition
          bytes (decoderBudget budget)
        rw [decoded] at decomposition
        have decompositionExact :
            bytes.val = pure.encodedFrameBytes success.decoded ++
              bytes.val.drop success.decoded.consumed.val := by
          simpa only [WP.spec_ok] using decomposition
        have dropEmpty :
            bytes.val.drop success.decoded.consumed.val = [] :=
          tailExact.symm.trans tailEmpty
        rw [dropEmpty, List.append_nil] at decompositionExact
        have semanticBytes :=
          pure.CanonicalFrame.encodedFrameBytes_eq success.decoded frame
            stations runs
        rw [frameExact] at semanticBytes
        unfold InCheckedRange
        apply WP.spec_mono
          (Station.EncoderBytes.encode_v1_exact dots canonical admissible)
        intro result encodedExact
        rcases encodedExact with
          ⟨encoded, rfl, encodedBytes, _budgetExact⟩
        refine ⟨encoded, rfl, ?_⟩
        rw [encodedBytes,
          Station.EncoderBytes.encodedFrame_canonicalBytes dots canonical,
          ← semanticBytes, ← decompositionExact]
  · intro checked
    unfold InCheckedRange at checked
    have complete := checkedFrame_fromBytes_exact dots canonical admissible
    generalize encodeStep : metis.dot_set.wire.DotSet.encode_v1 dots =
        encodeResult at checked complete
    cases encodeResult with
    | fail error => simp at checked
    | div => simp at checked
    | ok result =>
        rcases checked with ⟨encoded, resultExact, bytesExact⟩
        rcases complete with
          ⟨completeEncoded, completeExact, decoded⟩
        rw [resultExact] at completeExact
        have encodedExact : encoded = completeEncoded :=
          core.result.Result.Ok.inj completeExact
        subst completeEncoded
        have sliceExact : bytes = alloc.vec.Vec.deref encoded.bytes := by
          apply Subtype.ext
          exact bytesExact.symm
        refine ⟨encoded.required_budget, ?_⟩
        rw [sliceExact]
        exact decoded

/-- Public whole-frame acceptance is equality with the map's canonical bytes. -/
theorem acceptedWhole_iff_canonicalBytes
    (dots : WholeState) (bytes : Slice Std.U8)
    (canonical : Station.WholeCanonical dots)
    (admissible : Station.EncoderPlan.Admissible dots.stations.entries) :
    AcceptedWhole bytes dots ↔
      bytes.val = (Station.canonicalFrame dots canonical).encodedBytes :=
  (acceptedWhole_iff_inCheckedRange dots bytes canonical admissible).trans
    (inCheckedRange_iff_canonicalBytes dots bytes canonical admissible)

/-- One canonical map cannot accept two distinct whole-frame byte strings. -/
theorem acceptedWhole_bytes_unique
    (dots : WholeState) (left right : Slice Std.U8)
    (canonical : Station.WholeCanonical dots)
    (admissible : Station.EncoderPlan.Admissible dots.stations.entries)
    (leftAccepted : AcceptedWhole left dots)
    (rightAccepted : AcceptedWhole right dots) :
    left.val = right.val := by
  have leftExact :=
    (acceptedWhole_iff_canonicalBytes dots left canonical admissible).mp
      leftAccepted
  have rightExact :=
    (acceptedWhole_iff_canonicalBytes dots right canonical admissible).mp
      rightAccepted
  exact leftExact.trans rightExact.symm

private theorem acceptedWhole_codecWitness
    {bytes : Slice Std.U8} {dots : WholeState}
    (accepted : AcceptedWhole bytes dots) :
    ∃ (budget : Std.U64) (value : pure.HaveSetCodec.Bounded.Value)
        (remainder : Std.U64) (frame : pure.CanonicalFrame),
      pure.HaveSetCodec.Bounded.codec.decode budget bytes =
          some (value, Aeneas.Std.Slice.new Std.U8, remainder) ∧
        pure.flatStationValues value.decoded.stations.val = frame.headers ∧
        pure.flatRunValues value.decoded.runs.val = frame.flatRuns ∧
        FlatToMap value.decoded dots := by
  rcases accepted with ⟨publicBudget, wholeDecoded⟩
  have wholeRelation := fromBytesWithBudget_relation bytes publicBudget
    (.Ok dots) wholeDecoded
  cases wholeRelation with
  | success _ tail prefixStep tailEmpty =>
      have prefixRoot :
          metis.dot_set.wire.dot_set_from_prefix_with_budget_extraction_root
              bytes publicBudget = ok (.Ok (dots, tail)) := by
        exact prefixStep
      have related := extraction_root_relation bytes publicBudget
        (.Ok (dots, tail)) prefixRoot
      change SuccessRelation bytes publicBudget dots tail at related
      rcases related with
        ⟨success, frame, decoded, stations, runs, _allowance,
          collection, tailExact⟩
      obtain ⟨value, codecDecoded, valueDecoded⟩ :=
        pure.HaveSetCodec.Bounded.decode_of_generated_success decoded
      have decodedTailEmpty :
          bytes.drop success.decoded.consumed =
            Aeneas.Std.Slice.new Std.U8 := by
        apply Subtype.ext
        simp only [Slice.getElem!_val_drop]
        simpa [Aeneas.Std.Slice.new] using
          tailExact.symm.trans tailEmpty
      rw [decodedTailEmpty] at codecDecoded
      have stationsValue :
          pure.flatStationValues value.decoded.stations.val =
            frame.headers := by
        simpa [valueDecoded] using stations
      have runsValue :
          pure.flatRunValues value.decoded.runs.val = frame.flatRuns := by
        simpa [valueDecoded] using runs
      have collectionValue : FlatToMap value.decoded dots := by
        rw [valueDecoded]
        exact collection
      exact ⟨decoderBudget publicBudget, value, success.remaining_budget,
        frame, codecDecoded, stationsValue, runsValue, collectionValue⟩

private theorem canonicalDecode_atBudget
    (dots : WholeState) (canonical : Station.WholeCanonical dots)
    (admissible : Station.EncoderPlan.Admissible dots.stations.entries)
    (budget : SufficientBudget dots) :
    ∃ encoded,
      metis.dot_set.wire.DotSet.encode_v1 dots = ok (.Ok encoded) ∧
        encoded.bytes.val =
          (Station.canonicalFrame dots canonical).encodedBytes ∧
        metis.dot_set.wire.dot_set_from_bytes_with_budget_extraction_root
            (alloc.vec.Vec.deref encoded.bytes) budget.word =
          ok (.Ok dots) := by
  have complete := checkedFrame_fromBytes_atBudget_exact dots canonical
    admissible budget
  generalize encodeStep : metis.dot_set.wire.DotSet.encode_v1 dots = result
    at complete
  cases result with
  | fail error => simp at complete
  | div => simp at complete
  | ok output =>
      rcases complete with
        ⟨encoded, outputExact, bytesExact, _requiredExact, decoded⟩
      subst output
      exact ⟨encoded, rfl, bytesExact, decoded⟩

/-- Canonical V1 bytes identify one canonical admissible map. -/
theorem canonicalBytes_injective
    (left right : WholeState)
    (leftCanonical : Station.WholeCanonical left)
    (rightCanonical : Station.WholeCanonical right)
    (leftAdmissible : Station.EncoderPlan.Admissible left.stations.entries)
    (rightAdmissible : Station.EncoderPlan.Admissible right.stations.entries)
    (bytesEqual :
      (Station.canonicalFrame left leftCanonical).encodedBytes =
        (Station.canonicalFrame right rightCanonical).encodedBytes) :
    left = right := by
  let budgetValue := max
    (Station.EncoderPlan.exceptionCount left.stations.entries)
    (Station.EncoderPlan.exceptionCount right.stations.entries)
  have budgetWithin : budgetValue < 2 ^ UScalarTy.Usize.numBits := by
    apply lt_of_le_of_lt
      (max_le leftAdmissible.exceptionCount rightAdmissible.exceptionCount)
    cases System.Platform.numBits_eq <;>
      simp_all [Std.Usize.max, Std.Usize.numBits, UScalarTy.numBits]
  let budget : PublicBudget := UScalar.ofNatCore budgetValue budgetWithin
  have budgetExact : budget.val = budgetValue := by
    simp [budget]
  have leftAffordable :
      Station.EncoderPlan.exceptionCount left.stations.entries ≤ budget.val := by
    rw [budgetExact]
    exact le_max_left _ _
  have rightAffordable :
      Station.EncoderPlan.exceptionCount right.stations.entries ≤ budget.val := by
    rw [budgetExact]
    exact le_max_right _ _
  obtain ⟨leftEncoded, _leftEncode, leftBytes, leftDecoded⟩ :=
    canonicalDecode_atBudget left leftCanonical leftAdmissible
      ⟨budget, leftAffordable⟩
  obtain ⟨rightEncoded, _rightEncode, rightBytes, rightDecoded⟩ :=
    canonicalDecode_atBudget right rightCanonical rightAdmissible
      ⟨budget, rightAffordable⟩
  have encodedSlicesEqual : alloc.vec.Vec.deref leftEncoded.bytes =
      alloc.vec.Vec.deref rightEncoded.bytes := by
    apply Subtype.ext
    exact leftBytes.trans (bytesEqual.trans rightBytes.symm)
  have sameDecode := congrArg
    (fun input =>
      metis.dot_set.wire.dot_set_from_bytes_with_budget_extraction_root
        input budget)
    encodedSlicesEqual
  have resultsEqual := leftDecoded.symm.trans (sameDecode.trans rightDecoded)
  simpa using resultsEqual

/-- One byte string cannot lie in two canonical checked encoder ranges. -/
theorem inCheckedRange_state_unique
    (left right : WholeState) (bytes : Slice Std.U8)
    (leftCanonical : Station.WholeCanonical left)
    (rightCanonical : Station.WholeCanonical right)
    (leftAdmissible : Station.EncoderPlan.Admissible left.stations.entries)
    (rightAdmissible : Station.EncoderPlan.Admissible right.stations.entries)
    (leftRange : InCheckedRange left bytes)
    (rightRange : InCheckedRange right bytes) :
    left = right := by
  have leftExact :=
    (inCheckedRange_iff_canonicalBytes left bytes leftCanonical
      leftAdmissible).mp leftRange
  have rightExact :=
    (inCheckedRange_iff_canonicalBytes right bytes rightCanonical
      rightAdmissible).mp rightRange
  exact canonicalBytes_injective left right leftCanonical rightCanonical
    leftAdmissible rightAdmissible (leftExact.symm.trans rightExact)

/-- Successful whole-frame decoding is functional across explicit caller
    budgets. -/
theorem fromBytesWithBudget_state_unique
    (bytes : Slice Std.U8) (left right : WholeState)
    (leftBudget rightBudget : PublicBudget)
    (leftDecoded :
      metis.dot_set.wire.dot_set_from_bytes_with_budget_extraction_root
          bytes leftBudget = ok (.Ok left))
    (rightDecoded :
      metis.dot_set.wire.dot_set_from_bytes_with_budget_extraction_root
          bytes rightBudget = ok (.Ok right)) :
    left = right := by
  obtain ⟨_leftCodecBudget, leftValue, _leftRemainder, leftFrame, leftDecoded,
      leftStations, leftRuns, leftCollection⟩ :=
    acceptedWhole_codecWitness ⟨leftBudget, leftDecoded⟩
  obtain ⟨_rightCodecBudget, rightValue, _rightRemainder, _rightFrame,
      rightDecoded, _rightStations, _rightRuns, rightCollection⟩ :=
    acceptedWhole_codecWitness ⟨rightBudget, rightDecoded⟩
  have valuesEqual : leftValue = rightValue :=
    MinervaExtract.SliceConsumingPrefixCodec.decode_whole_value_unique
      pure.HaveSetCodec.Bounded.laws leftDecoded rightDecoded
  subst rightValue
  exact Station.refinesFrame_inj
    (FlatToMap.refinesFrame leftStations leftRuns leftCollection)
    (FlatToMap.refinesFrame leftStations leftRuns rightCollection)

/-- Successful whole-frame decoding is functional after budget erasure. -/
theorem acceptedWhole_state_unique
    (left right : WholeState) (bytes : Slice Std.U8)
    (leftAccepted : AcceptedWhole bytes left)
    (rightAccepted : AcceptedWhole bytes right) :
    left = right := by
  rcases leftAccepted with ⟨leftBudget, leftDecoded⟩
  rcases rightAccepted with ⟨rightBudget, rightDecoded⟩
  exact fromBytesWithBudget_state_unique bytes left right
    leftBudget rightBudget leftDecoded rightDecoded

end HaveSetAdapter

/-! Checked byte-range exactness is theorem-only. -/

/-- info: 'HaveSetAdapter.acceptedWhole_iff_inCheckedRange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HaveSetAdapter.acceptedWhole_iff_inCheckedRange

/-- info: 'HaveSetAdapter.inCheckedRange_iff_canonicalBytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HaveSetAdapter.inCheckedRange_iff_canonicalBytes

/-- info: 'HaveSetAdapter.acceptedWhole_iff_canonicalBytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HaveSetAdapter.acceptedWhole_iff_canonicalBytes

/-- info: 'HaveSetAdapter.acceptedWhole_bytes_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HaveSetAdapter.acceptedWhole_bytes_unique

/-- info: 'HaveSetAdapter.canonicalBytes_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HaveSetAdapter.canonicalBytes_injective

/-- info: 'HaveSetAdapter.inCheckedRange_state_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HaveSetAdapter.inCheckedRange_state_unique

/-- info: 'HaveSetAdapter.fromBytesWithBudget_state_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HaveSetAdapter.fromBytesWithBudget_state_unique

/-- info: 'HaveSetAdapter.acceptedWhole_state_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HaveSetAdapter.acceptedWhole_state_unique
