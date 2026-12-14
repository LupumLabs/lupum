/- End-to-end completeness of checked have-set frames. -/
import HaveSetAdapter.Materialize
import HaveSetAdapter.Wrappers
import Pure.Prefix.Completeness
import Station.EncoderBytes
import Station.Extensionality

open Aeneas Aeneas.Std Result WP
open minerva

namespace HaveSetAdapter

/-- A public decoder allowance known to fund one checked map. -/
structure SufficientBudget (dots : WholeState) where
  word : PublicBudget
  affordable :
    Station.EncoderPlan.exceptionCount dots.stations.entries ≤ word.val

/-- The encoder's exact semantic budget represented in the public word type. -/
private def exactBudget (dots : WholeState)
    (admissible : Station.EncoderPlan.Admissible dots.stations.entries) :
    SufficientBudget dots where
  word := UScalar.ofNatCore
      (Station.EncoderPlan.exceptionCount dots.stations.entries) (by
        apply lt_of_le_of_lt admissible.exceptionCount
        cases System.Platform.numBits_eq <;>
          simp_all [Std.Usize.max, Std.Usize.numBits, UScalarTy.numBits])
  affordable := by simp

@[simp]
private theorem exactBudget_val (dots : WholeState)
    (admissible : Station.EncoderPlan.Admissible dots.stations.entries) :
    (exactBudget dots admissible).word.val =
      Station.EncoderPlan.exceptionCount dots.stations.entries := by
  simp [exactBudget]

/-- Any sufficient public budget accepts a checked canonical frame. -/
theorem checkedFrame_fromPrefix_atBudget_exact
    (dots : WholeState) (canonical : Station.WholeCanonical dots)
    (admissible : Station.EncoderPlan.Admissible dots.stations.entries)
    (budget : SufficientBudget dots) :
    metis.dot_set.wire.DotSet.encode_v1 dots ⦃ encodedResult =>
      ∃ encoded,
        encodedResult = .Ok encoded ∧
          encoded.bytes.val =
            (Station.canonicalFrame dots canonical).encodedBytes ∧
          encoded.required_budget.val =
            Station.EncoderPlan.exceptionCount dots.stations.entries ∧
          metis.dot_set.wire.dot_set_from_prefix_with_budget_extraction_root
              (alloc.vec.Vec.deref encoded.bytes) budget.word =
            ok (.Ok (dots, Aeneas.Std.Slice.new Std.U8)) ⦄ := by
  apply WP.spec_mono
    (Station.EncoderBytes.encode_v1_exact dots canonical admissible)
  intro encodedResult encodedExact
  rcases encodedExact with ⟨encoded, rfl, bytesExact, budgetExact⟩
  let semantic := Station.canonicalFrame dots canonical
  let raw := Station.EncoderBytes.wireFrame dots canonical
  let stationCount := pure.countWord raw.blocks.length
  let bytes := alloc.vec.Vec.deref encoded.bytes
  have stationWithin : raw.blocks.length ≤ Std.U32.max := by
    simpa [raw, Station.EncoderBytes.wireFrame] using
      admissible.stationCount
  have countExact : raw.blocks.length = stationCount.val := by
    simp [stationCount, pure.countWord_val,
      Nat.min_eq_right stationWithin]
  have source : bytes.val =
      _root_.pure.HAVE_SET_WIRE_V1 ::
        (core.num.U32.to_be_bytes stationCount).val ++ raw.bytes ++ [] := by
    have versionExact :
        minerva.metis.dot_set.wire.pure.HAVE_SET_WIRE_V1 =
          _root_.pure.HAVE_SET_WIRE_V1 := by
      unfold minerva.metis.dot_set.wire.pure.HAVE_SET_WIRE_V1
        _root_.pure.HAVE_SET_WIRE_V1
      rfl
    change encoded.bytes.val =
      _root_.pure.HAVE_SET_WIRE_V1 ::
        (core.num.U32.to_be_bytes stationCount).val ++ raw.bytes ++ []
    rw [bytesExact,
      ← Station.EncoderBytes.wireFrame_bytes dots canonical,
      versionExact]
    simp [stationCount, raw]
  have affordableRaw : pure.blockCost raw.runs ≤
      (decoderBudget budget.word).val := by
    rw [Station.EncoderBytes.wireFrame_cost, decoderBudget_val]
    exact budget.affordable
  have decoded := pure.decode_prefix_with_budget_complete bytes
    (decoderBudget budget.word) raw stationCount [] countExact
    (Station.EncoderBytes.wireFrame_runCounts dots canonical admissible)
    source affordableRaw
  generalize decodedEq : pure.decode_prefix_with_budget bytes
      (decoderBudget budget.word) = decodedResult at decoded
  cases decodedResult with
  | fail error => simp at decoded
  | div => simp at decoded
  | ok outcome =>
      rcases decoded with
        ⟨success, outcomeExact, stationsExact, runsExact, consumedExact,
          cursorBound, allowanceExact, tailExact⟩
      subst outcome
      have bytesCanonical : encoded.bytes.val =
          (Station.canonicalFrame dots canonical).encodedBytes :=
        bytesExact.trans
          (Station.EncoderBytes.encodedFrame_canonicalBytes dots canonical)
      refine ⟨encoded, rfl, bytesCanonical, budgetExact, ?_⟩
      unfold metis.dot_set.wire.dot_set_from_prefix_with_budget_extraction_root
        metis.dot_set.wire.DotSet.from_prefix_with_budget
        metis.dot_set.wire.error.HaveSetDecodeBudget.max_dots
      simp only [bind_tc_ok]
      rw [budget_conversion]
      simp only [bind_tc_ok, core.result.Result.unwrap_or]
      have decodedEncoded :
          pure.decode_prefix_with_budget (alloc.vec.Vec.deref encoded.bytes)
              (decoderBudget budget.word) =
            ok (.Ok success) := by
        exact decodedEq
      rw [decodedEncoded]
      simp only [bind_tc_ok,
        core.result.Result.map_err,
        core.result.Result.Insts.CoreOpsTry.branch,
        SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter,
        alloc.collections.btree.map.BTreeMapKVGlobal.new]
      have semanticStations :
          pure.flatStationValues success.decoded.stations.val =
            semantic.headers := by
        simpa [semantic] using
          ((congrArg pure.flatStationValues stationsExact).trans
            (Station.EncoderBytes.wireFrame_headers dots canonical))
      have semanticRuns :
          pure.flatRunValues success.decoded.runs.val =
            semantic.flatRuns := by
        simpa [semantic] using
          ((congrArg pure.flatRunValues runsExact).trans
            (Station.EncoderBytes.wireFrame_runs dots canonical))
      have materialized := materialize_refinesFrame semantic
        success.decoded.stations success.decoded.runs
        semanticStations semanticRuns
      generalize foldEq :
        metis.dot_set.wire.DotSet.from_prefix_with_budget_loop0
            { slice := alloc.vec.Vec.deref success.decoded.stations, i := 0 }
            success.decoded.runs ({ entries := [] }) 0#usize = foldResult
          at materialized ⊢
      cases foldResult with
      | fail error => simp at materialized
      | div => simp at materialized
      | ok output =>
          have outputExact :
              ({ stations := output } : WholeState) = dots :=
            Station.refinesFrame_inj materialized
              (Station.canonicalFrame_refines dots canonical)
          have cursorEncoded : success.decoded.consumed.val ≤
              (alloc.vec.Vec.deref encoded.bytes).val.length := by
            exact cursorBound
          have tailEncoded :
              (alloc.vec.Vec.deref encoded.bytes).drop
                  success.decoded.consumed =
                Aeneas.Std.Slice.new Std.U8 := by
            apply Subtype.ext
            exact tailExact
          simp [core.slice.Slice.get,
            core.slice.index.SliceIndexRangeFromUsizeSlice.get,
            cursorEncoded, Aeneas.Std.lift, outputExact, tailEncoded]

/-- The encoder-derived budget is the exact sufficient-budget instance. -/
theorem checkedFrame_fromPrefix_exact
    (dots : WholeState) (canonical : Station.WholeCanonical dots)
    (admissible : Station.EncoderPlan.Admissible dots.stations.entries) :
    metis.dot_set.wire.DotSet.encode_v1 dots ⦃ encodedResult =>
      ∃ encoded,
        encodedResult = .Ok encoded ∧
          metis.dot_set.wire.dot_set_from_prefix_with_budget_extraction_root
              (alloc.vec.Vec.deref encoded.bytes) encoded.required_budget =
            ok (.Ok (dots, Aeneas.Std.Slice.new Std.U8)) ⦄ := by
  apply WP.spec_mono
    (checkedFrame_fromPrefix_atBudget_exact dots canonical admissible
      (exactBudget dots admissible))
  intro encodedResult encodedExact
  rcases encodedExact with
    ⟨encoded, rfl, _bytesExact, requiredExact, decoded⟩
  refine ⟨encoded, rfl, ?_⟩
  have requiredEq : encoded.required_budget =
      (exactBudget dots admissible).word :=
    UScalar.eq_of_val_eq (requiredExact.trans (exactBudget_val _ _).symm)
  rw [requiredEq]
  exact decoded

/-- Any sufficient public budget accepts the checked whole frame. -/
theorem checkedFrame_fromBytes_atBudget_exact
    (dots : WholeState) (canonical : Station.WholeCanonical dots)
    (admissible : Station.EncoderPlan.Admissible dots.stations.entries)
    (budget : SufficientBudget dots) :
    metis.dot_set.wire.DotSet.encode_v1 dots ⦃ encodedResult =>
      ∃ encoded,
        encodedResult = .Ok encoded ∧
          encoded.bytes.val =
            (Station.canonicalFrame dots canonical).encodedBytes ∧
          encoded.required_budget.val =
            Station.EncoderPlan.exceptionCount dots.stations.entries ∧
          metis.dot_set.wire.dot_set_from_bytes_with_budget_extraction_root
              (alloc.vec.Vec.deref encoded.bytes) budget.word =
            ok (.Ok dots) ⦄ := by
  apply WP.spec_mono
    (checkedFrame_fromPrefix_atBudget_exact dots canonical admissible budget)
  intro encodedResult encodedExact
  rcases encodedExact with
    ⟨encoded, rfl, bytesExact, requiredExact, prefixExact⟩
  refine ⟨encoded, rfl, bytesExact, requiredExact, ?_⟩
  have prefixInner :
      metis.dot_set.wire.DotSet.from_prefix_with_budget
          (alloc.vec.Vec.deref encoded.bytes) budget.word =
        ok (.Ok (dots, Aeneas.Std.Slice.new Std.U8)) := by
    exact prefixExact
  unfold metis.dot_set.wire.dot_set_from_bytes_with_budget_extraction_root
    metis.dot_set.wire.DotSet.from_bytes_with_budget
  rw [prefixInner]
  simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.slice.Slice.is_empty, Aeneas.Std.Slice.new]

/-- A checked canonical frame is accepted by the public whole-frame decoder. -/
theorem checkedFrame_fromBytes_exact
    (dots : WholeState) (canonical : Station.WholeCanonical dots)
    (admissible : Station.EncoderPlan.Admissible dots.stations.entries) :
    metis.dot_set.wire.DotSet.encode_v1 dots ⦃ encodedResult =>
      ∃ encoded,
        encodedResult = .Ok encoded ∧
          metis.dot_set.wire.dot_set_from_bytes_with_budget_extraction_root
              (alloc.vec.Vec.deref encoded.bytes) encoded.required_budget =
            ok (.Ok dots) ⦄ := by
  apply WP.spec_mono
    (checkedFrame_fromPrefix_exact dots canonical admissible)
  intro encodedResult encodedExact
  rcases encodedExact with ⟨encoded, rfl, prefixExact⟩
  refine ⟨encoded, rfl, ?_⟩
  have prefixInner :
      metis.dot_set.wire.DotSet.from_prefix_with_budget
          (alloc.vec.Vec.deref encoded.bytes) encoded.required_budget =
        ok (.Ok (dots, Aeneas.Std.Slice.new Std.U8)) := by
    exact prefixExact
  unfold metis.dot_set.wire.dot_set_from_bytes_with_budget_extraction_root
    metis.dot_set.wire.DotSet.from_bytes_with_budget
  rw [prefixInner]
  simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.slice.Slice.is_empty, Aeneas.Std.Slice.new]

end HaveSetAdapter

/-! Checked-frame completeness is theorem-only. -/

/-- info: 'HaveSetAdapter.checkedFrame_fromPrefix_atBudget_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HaveSetAdapter.checkedFrame_fromPrefix_atBudget_exact

/-- info: 'HaveSetAdapter.checkedFrame_fromPrefix_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HaveSetAdapter.checkedFrame_fromPrefix_exact

/-- info: 'HaveSetAdapter.checkedFrame_fromBytes_atBudget_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HaveSetAdapter.checkedFrame_fromBytes_atBudget_exact

/-- info: 'HaveSetAdapter.checkedFrame_fromBytes_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HaveSetAdapter.checkedFrame_fromBytes_exact
