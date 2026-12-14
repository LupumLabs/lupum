/- Generated acceptance decomposition for the VersionVector prefix selector. -/
import VersionVector.WireRows
import ScalarCasts
import WireWords

open Aeneas Aeneas.Std Result ControlFlow Error
open minerva

namespace VersionVector.Wire

abbrev Vector := minerva.metis.version_vector.VersionVector
abbrev DecodeError := minerva.metis.version_vector.wire.DecodeError
abbrev WireFrame := minerva.metis.version_vector.wire.WireFrame

private theorem wire_header_len :
    minerva.metis.version_vector.wire.VV_WIRE_HEADER_LEN = 5#usize := by
  unfold minerva.metis.version_vector.wire.VV_WIRE_HEADER_LEN
  rfl

private theorem wire_entry_len :
    minerva.metis.version_vector.wire.VV_WIRE_ENTRY_LEN = 12#usize := by
  unfold minerva.metis.version_vector.wire.VV_WIRE_ENTRY_LEN
  rfl

private theorem usize_le_max (value : Std.Usize) :
    value.val ≤ core.num.Usize.MAX.val := by
  have bound := value.hBounds
  have maxValue : core.num.Usize.MAX.val = Std.Usize.max := by
    exact UScalar.ofNatCore_val_eq _
  have maximum : Std.Usize.max = 2 ^ UScalarTy.Usize.numBits - 1 := by
    simp [Std.Usize.max, Std.Usize.numBits, UScalarTy.numBits]
  rw [maxValue, maximum]
  omega

/-- Canonical semantics of the fixed five-byte frame header. -/
def HeaderSem (header : Array Std.U8 5#usize) (rowCount : Nat) : Prop :=
  ∃ version c0 c1 c2 c3,
    header.val = [version, c0, c1, c2, c3] ∧
      version = 1#u8 ∧
      (core.num.U32.from_be_bytes
        (Array.make 4#usize [c0, c1, c2, c3])).val = rowCount

/-- A canonical header is determined by its semantic row count. -/
theorem header_bytes_eq (left right : Array Std.U8 5#usize) (rowCount : Nat)
    (leftSem : HeaderSem left rowCount) (rightSem : HeaderSem right rowCount) :
    left.val = right.val := by
  rcases leftSem with
    ⟨leftVersion, l0, l1, l2, l3, leftBytes, leftTag, leftCount⟩
  rcases rightSem with
    ⟨rightVersion, r0, r1, r2, r3, rightBytes, rightTag, rightCount⟩
  have decodedEqual :
      core.num.U32.from_be_bytes (Array.make 4#usize [l0, l1, l2, l3]) =
        core.num.U32.from_be_bytes (Array.make 4#usize [r0, r1, r2, r3]) :=
    UScalar.eq_of_val_eq (leftCount.trans rightCount.symm)
  have components := MinervaExtract.BigEndian.u32_from_be_components_injective
    l0 l1 l2 l3 r0 r1 r2 r3 decodedEqual
  rw [leftBytes, rightBytes, leftTag, rightTag, components.1,
    components.2.1, components.2.2.1, components.2.2.2]

/-- A validated frame is one exact canonical prefix of its source. -/
def FrameSem (source : Slice Std.U8) (frame : WireFrame) : Prop :=
  ∃ header : Array Std.U8 5#usize,
    HeaderSem header frame.entry_count.val ∧
      source.val = header.val ++ frame.entries.val ++ frame.tail.val

/-- A semantic vector determines one canonical consumed wire prefix. -/
def CanonicalRep (vector : Vector) (wireBytes : List Std.U8) : Prop :=
  ∃ header : Array Std.U8 5#usize, ∃ rows : CanonicalRows,
    HeaderSem header rows.rows.length ∧
      wireBytes = header.val ++ rows.bytes ∧
      vector.counters.entries = rows.entries

/-- The canonical wire relation is functional in its byte representation. -/
theorem canonical_rep_functional (vector : Vector) (left right : List Std.U8)
    (leftRep : CanonicalRep vector left)
    (rightRep : CanonicalRep vector right) : left = right := by
  rcases leftRep with
    ⟨leftHeader, leftRows, leftHeaderSem, leftPrefix, leftEntries⟩
  rcases rightRep with
    ⟨rightHeader, rightRows, rightHeaderSem, rightPrefix, rightEntries⟩
  have entriesEqual : leftRows.entries = rightRows.entries :=
    leftEntries.symm.trans rightEntries
  have rowCountsEqual : leftRows.rows.length = rightRows.rows.length := by
    have lengths := congrArg List.length entriesEqual
    simpa only [CanonicalRows.entries, List.length_map] using lengths
  have headersEqual := header_bytes_eq leftHeader rightHeader
    leftRows.rows.length leftHeaderSem (by simpa only [rowCountsEqual] using rightHeaderSem)
  have rowsEqual := CanonicalRows.bytes_eq_of_entries_eq
    leftRows rightRows entriesEqual
  rw [leftPrefix, rightPrefix, headersEqual, rowsEqual]

private theorem inspect_frame_rows_length (bytes : Slice Std.U8) :
    minerva.metis.version_vector.wire.inspect_frame bytes
      ⦃ result =>
        match result with
        | core.result.Result.Ok frame =>
            frame.entries.length = frame.entry_count.val * 12 ∧
              FrameSem bytes frame
        | core.result.Result.Err _ => True ⦄ := by
  unfold minerva.metis.version_vector.wire.inspect_frame
  unfold core.slice.Slice.split_first_chunk
  split
  · simp only [bind_tc_ok]
    rename_i headerWithin
    step* +splitIte +splitMatch
    all_goals
      simp only [wire_header_len, wire_entry_len] at *
      simp only [lift, bind_tc_ok]
      step* +splitIte +splitMatch
      all_goals
        unfold minerva.metis.version_vector.wire.usize_saturating_from_u64
        simp only [lift]
        split
        · simp only [bind_tc_ok]
          split <;> simp
        · rename_i enoughBytes
          have notSaturated :
              ¬frame_len > UScalar.cast .U64 core.num.Usize.MAX := by
            intro saturated
            have bytesBound := usize_le_max bytes.len
            have bytesCast :=
              MinervaExtract.ScalarCasts.usize_to_u64_val bytes.len
            have maxCast :=
              MinervaExtract.ScalarCasts.usize_to_u64_val core.num.Usize.MAX
            scalar_tac
          have frameWithin :
              frame_len.val < 2 ^ UScalarTy.Usize.numBits := by
            have maxCast :=
              MinervaExtract.ScalarCasts.usize_to_u64_val core.num.Usize.MAX
            have maxValue : core.num.Usize.MAX.val = Std.Usize.max := by
              exact UScalar.ofNatCore_val_eq _
            simp only [UScalar.lt_equiv, maxCast] at notSaturated
            rw [maxValue] at notSaturated
            have maxSucc := Usize.max_succ_eq_pow
            change frame_len.val < 2 ^ System.Platform.numBits
            omega
          have frameCast :
              (UScalar.cast .Usize frame_len).val = frame_len.val :=
            UScalar.cast_val_mod_pow_of_inBounds_eq .Usize frame_len frameWithin
          simp only [notSaturated, ↓reduceIte, bind_tc_ok]
          step* +splitIte +splitMatch
          all_goals
            unfold core.slice.Slice.split_at_checked
            split
            · rename_i entriesWithin
              simp only [bind_tc_ok]
              constructor
              · simp [MinervaExtract.SliceModel.takeView]
                scalar_tac
              · let header := MinervaExtract.SliceModel.chunk bytes 5#usize
                    headerWithin
                refine ⟨header, ?_, ?_⟩
                · refine ⟨version, c0, c1, c2, c3, ?_, ?_, ?_⟩
                  · apply (List.eq_iff_forall_eq_getElem!
                        header.val [version, c0, c1, c2, c3]).2
                    constructor
                    · simp [header]
                    · intro index within
                      have headerLength : header.val.length = 5 := by
                        simp [header]
                      rw [headerLength] at within
                      have cases : index = 0 ∨ index = 1 ∨ index = 2 ∨
                          index = 3 ∨ index = 4 := by omega
                      rcases cases with rfl | rfl | rfl | rfl | rfl <;>
                        simp_all [header]
                  · apply UScalar.eq_of_val_eq
                    simp_all [minerva.metis.version_vector.wire.VV_WIRE_V1]
                  · have countValue : count = core.num.U32.from_be_bytes
                          (Array.make 4#usize [c0, c1, c2, c3]) := by
                        apply U32.bv_eq_imp_eq
                        simpa only [core.num.U32.from_be_bytes] using count_post
                    simp only [countValue]
                · change bytes.val = header.val ++ _ ++ _
                  simp [header, MinervaExtract.SliceModel.chunk,
                    MinervaExtract.SliceModel.takeView,
                    MinervaExtract.SliceModel.dropView,
                    List.take_append_drop, List.append_assoc]
            · simp
  · simp

/-- The selector observes only the owned value and nested tail length. -/
theorem extraction_root_success (bytes tail : Slice Std.U8) (vector : Vector)
    (accepted :
      minerva.metis.version_vector.wire.VersionVector.from_prefix bytes =
        ok (core.result.Result.Ok (vector, tail))) :
    minerva.metis.version_vector.wire.version_vector_prefix_extraction_root
        bytes =
      ok (core.result.Result.Ok (vector, Slice.len tail)) := by
  unfold minerva.metis.version_vector.wire.version_vector_prefix_extraction_root
  rw [accepted]
  simp

/-- Refusal is preserved exactly by the tail-length observation boundary. -/
theorem extraction_root_refusal (bytes : Slice Std.U8) (error : DecodeError)
    (refused :
      minerva.metis.version_vector.wire.VersionVector.from_prefix bytes =
        ok (core.result.Result.Err error)) :
    minerva.metis.version_vector.wire.version_vector_prefix_extraction_root
        bytes = ok (core.result.Result.Err error) := by
  unfold minerva.metis.version_vector.wire.version_vector_prefix_extraction_root
  rw [refused]
  simp

/-- Every generated success factors through the validated frame split and the
    exact row loop selected from production. -/
theorem from_prefix_success_decomposes (bytes tail : Slice Std.U8)
    (vector : Vector)
    (accepted :
      minerva.metis.version_vector.wire.VersionVector.from_prefix bytes =
        ok (core.result.Result.Ok (vector, tail))) :
    ∃ frame : WireFrame,
      minerva.metis.version_vector.wire.inspect_frame bytes =
        ok (core.result.Result.Ok frame) ∧
      minerva.metis.version_vector.wire.VersionVector.from_prefix_loop
          frame.entries frame.tail { entries := [] } none =
        ok (core.result.Result.Ok (vector, tail)) := by
  unfold minerva.metis.version_vector.wire.VersionVector.from_prefix at accepted
  generalize frameResultEq :
    minerva.metis.version_vector.wire.inspect_frame bytes = frameResult
      at accepted ⊢
  cases frameResult with
  | fail error => simp at accepted
  | div => simp at accepted
  | ok result =>
      cases result with
      | Err error =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
            at accepted
      | Ok frame =>
          refine ⟨frame, rfl, ?_⟩
          simpa [core.result.Result.Insts.CoreOpsTry.branch,
            alloc.collections.btree.map.BTreeMapKVGlobal.new] using accepted

/-- A generated parser success returns the exact canonical rows selected by the
    validated frame and preserves that frame's affine tail. -/
theorem from_prefix_success_rows (bytes tail : Slice Std.U8) (vector : Vector)
    (accepted :
      minerva.metis.version_vector.wire.VersionVector.from_prefix bytes =
        ok (core.result.Result.Ok (vector, tail))) :
    ∃ frame : WireFrame,
      minerva.metis.version_vector.wire.inspect_frame bytes =
        ok (core.result.Result.Ok frame) ∧
      FrameSem bytes frame ∧
      tail = frame.tail ∧ RowsSem frame.entries vector := by
  rcases from_prefix_success_decomposes bytes tail vector accepted with
    ⟨frame, frameAccepted, loopAccepted⟩
  have framed := inspect_frame_rows_length bytes
  rw [frameAccepted] at framed
  have rowsLength :
      frame.entries.length = frame.entry_count.val * 12 := framed.1
  have rows := from_prefix_loop_rows frame.entries frame.tail
    frame.entry_count.val rowsLength
  rw [loopAccepted] at rows
  simpa using ⟨frame, frameAccepted, framed.2, rows⟩

/-- Every parser success decomposes at the unique canonical representation of
    the returned vector. -/
theorem from_prefix_success_canonical (bytes tail : Slice Std.U8)
    (vector : Vector)
    (accepted :
      minerva.metis.version_vector.wire.VersionVector.from_prefix bytes =
        ok (core.result.Result.Ok (vector, tail))) :
    ∃ wireBytes : List Std.U8,
      bytes.val = wireBytes ++ tail.val ∧ CanonicalRep vector wireBytes := by
  rcases from_prefix_success_rows bytes tail vector accepted with
    ⟨frame, inspected, framed, tailEq, rowsSem⟩
  have frameFacts := inspect_frame_rows_length bytes
  rw [inspected] at frameFacts
  rcases framed with ⟨header, headerSem, decomposition⟩
  rcases rowsSem with ⟨rows, entriesBytes, vectorEntries⟩
  have entryLengths := congrArg List.length entriesBytes
  have rowCount : frame.entry_count.val = rows.rows.length := by
    rw [CanonicalRows.bytes_length] at entryLengths
    have frameLength := frameFacts.1
    have products : frame.entry_count.val * 12 = rows.rows.length * 12 := by
      calc
        frame.entry_count.val * 12 = frame.entries.length := frameLength.symm
        _ = frame.entries.val.length := rfl
        _ = rows.rows.length * 12 := entryLengths
    omega
  let wireBytes := header.val ++ rows.bytes
  refine ⟨wireBytes, ?_, header, rows, ?_, rfl, vectorEntries⟩
  · simp only [wireBytes, ← entriesBytes, tailEq]
    simpa only [List.append_assoc] using decomposition
  · simpa only [rowCount] using headerSem

/-- Two successes returning the same vector share one exact consumed prefix. -/
theorem accepted_prefix_unique (left leftTail right rightTail : Slice Std.U8)
    (vector : Vector)
    (leftAccepted :
      minerva.metis.version_vector.wire.VersionVector.from_prefix left =
        ok (core.result.Result.Ok (vector, leftTail)))
    (rightAccepted :
      minerva.metis.version_vector.wire.VersionVector.from_prefix right =
        ok (core.result.Result.Ok (vector, rightTail))) :
    ∃ wireBytes : List Std.U8,
      CanonicalRep vector wireBytes ∧
        left.val = wireBytes ++ leftTail.val ∧
        right.val = wireBytes ++ rightTail.val := by
  rcases from_prefix_success_canonical left leftTail vector leftAccepted with
    ⟨leftPrefix, leftDecomposition, leftRep⟩
  rcases from_prefix_success_canonical right rightTail vector rightAccepted with
    ⟨rightPrefix, rightDecomposition, rightRep⟩
  have prefixesEqual := canonical_rep_functional vector
    leftPrefix rightPrefix leftRep rightRep
  subst rightPrefix
  exact ⟨leftPrefix, leftRep, leftDecomposition, rightDecomposition⟩

/-- info: 'VersionVector.Wire.extraction_root_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.Wire.extraction_root_success

/-- info: 'VersionVector.Wire.extraction_root_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.Wire.extraction_root_refusal

/-- info: 'VersionVector.Wire.from_prefix_success_decomposes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.Wire.from_prefix_success_decomposes

/-- info: 'VersionVector.Wire.from_prefix_success_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.Wire.from_prefix_success_rows

/-- info: 'VersionVector.Wire.header_bytes_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.Wire.header_bytes_eq

/-- info: 'VersionVector.Wire.canonical_rep_functional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.Wire.canonical_rep_functional

/-- info: 'VersionVector.Wire.from_prefix_success_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.Wire.from_prefix_success_canonical

/-- info: 'VersionVector.Wire.accepted_prefix_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.Wire.accepted_prefix_unique

end VersionVector.Wire
