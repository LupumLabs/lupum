/- Generated snapshot-reader cursor laws over the executable slice model. -/
import Reader.Funs
import ScalarCasts

open Aeneas Aeneas.Std Result ControlFlow Error
open minerva

namespace Reader

abbrev Cursor := minerva.metis.epoch.snapshot.decode.reader.Cursor
abbrev Collection := minerva.metis.epoch.snapshot.error.EpochLedgerCollection

def saturatedNeed (count : Std.U64) (minRow : Std.Usize) : Nat :=
  min Std.U64.max (count.val * minRow.val)

/-- The executable external model saturates multiplication at `u64::MAX`. -/
theorem saturating_mul_val (left right : Std.U64) :
    ∃ product,
      core.num.U64.saturating_mul left right = ok product ∧
      product.val = min Std.U64.max (left.val * right.val) := by
  refine ⟨⟨BitVec.ofNat _ (min Std.U64.max (left.val * right.val))⟩, rfl, ?_⟩
  simp only [UScalar.val, BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have maximum : Std.U64.max < 2 ^ UScalarTy.U64.numBits := by
    simp [Std.U64.max, Std.U64.numBits, UScalarTy.numBits]
  exact Nat.lt_of_le_of_lt (min_le_left _ _) maximum

/-- The semantic byte lower bound used by collection preflight. -/
theorem preflight_too_many (count : Std.U64) (max minRow remaining : Std.Usize)
    (overBudget : max.val < count.val) :
    minerva.metis.epoch.snapshot.decode.reader.preflight_count
        count max minRow remaining =
      ok (core.result.Result.Err
        minerva.metis.epoch.snapshot.decode.reader.CountPreflightError.TooMany) := by
  unfold minerva.metis.epoch.snapshot.decode.reader.preflight_count
  simp only [lift, bind_tc_ok]
  simp [UScalar.lt_equiv, overBudget]

theorem preflight_insufficient (count : Std.U64)
    (max minRow remaining : Std.Usize)
    (withinBudget : count.val ≤ max.val)
    (insufficient : remaining.val < saturatedNeed count minRow) :
    ∃ needed,
      minerva.metis.epoch.snapshot.decode.reader.preflight_count
          count max minRow remaining =
        ok (core.result.Result.Err
          (minerva.metis.epoch.snapshot.decode.reader.CountPreflightError.InsufficientBytes
            needed)) ∧
      needed.val = saturatedNeed count minRow := by
  rcases saturating_mul_val count (UScalar.cast .U64 minRow) with
    ⟨needed, multiplied, neededValue⟩
  have minRowCast : (UScalar.cast .U64 minRow).val = minRow.val :=
    MinervaExtract.ScalarCasts.usize_to_u64_val minRow
  have remainingCast : (UScalar.cast .U64 remaining).val = remaining.val :=
    MinervaExtract.ScalarCasts.usize_to_u64_val remaining
  have withinComparison : ¬max.val < count.val := Nat.not_lt.mpr withinBudget
  have insufficientComparison :
      remaining.val < min Std.U64.max (count.val * minRow.val) :=
    insufficient
  have insufficientPair :
      remaining.val < Std.U64.max ∧
        remaining.val < count.val * minRow.val := by
    simpa only [lt_min_iff] using insufficientComparison
  refine ⟨needed, ?_, ?_⟩
  · unfold minerva.metis.epoch.snapshot.decode.reader.preflight_count
    simp only [lift, bind_tc_ok]
    rw [multiplied]
    simp [UScalar.lt_equiv, neededValue, minRowCast,
      remainingCast, withinComparison, insufficientPair]
  · simpa [saturatedNeed, minRowCast] using neededValue

theorem preflight_accepts (count : Std.U64) (max minRow remaining : Std.Usize)
    (withinBudget : count.val ≤ max.val)
    (backed : saturatedNeed count minRow ≤ remaining.val) :
    minerva.metis.epoch.snapshot.decode.reader.preflight_count
        count max minRow remaining = ok (core.result.Result.Ok ()) := by
  rcases saturating_mul_val count (UScalar.cast .U64 minRow) with
    ⟨needed, multiplied, neededValue⟩
  have minRowCast : (UScalar.cast .U64 minRow).val = minRow.val :=
    MinervaExtract.ScalarCasts.usize_to_u64_val minRow
  have remainingCast : (UScalar.cast .U64 remaining).val = remaining.val :=
    MinervaExtract.ScalarCasts.usize_to_u64_val remaining
  have withinComparison : ¬max.val < count.val := Nat.not_lt.mpr withinBudget
  have backedComparison :
      ¬remaining.val < min Std.U64.max (count.val * minRow.val) :=
    Nat.not_lt.mpr backed
  have notInsufficientPair :
      ¬(remaining.val < Std.U64.max ∧
        remaining.val < count.val * minRow.val) := by
    simpa only [lt_min_iff] using backedComparison
  unfold minerva.metis.epoch.snapshot.decode.reader.preflight_count
  simp only [lift, bind_tc_ok]
  rw [multiplied]
  simp [UScalar.lt_equiv, neededValue, minRowCast,
    remainingCast, withinComparison, notInsufficientPair]

/-- The rejected byte requirement is narrowed only for diagnostics, saturating
    at `usize::MAX`. -/
theorem diagnostic_needed_val (value : Std.U64) :
    ∃ diagnostic,
      minerva.metis.epoch.snapshot.decode.reader.usize_saturating_from_u64
          value = ok diagnostic ∧
      diagnostic.val = min value.val Std.Usize.max := by
  have maxValue : core.num.Usize.MAX.val = Std.Usize.max := by
    exact UScalar.ofNatCore_val_eq _
  by_cases over : Std.Usize.max < value.val
  · refine ⟨core.num.Usize.MAX, ?_, ?_⟩
    · unfold minerva.metis.epoch.snapshot.decode.reader.usize_saturating_from_u64
      simp only [lift, bind_tc_ok]
      simp [UScalar.lt_equiv, maxValue, over]
    · rw [maxValue]
      exact (min_eq_right (Nat.le_of_lt over)).symm
  · have within : value.val < 2 ^ UScalarTy.Usize.numBits := by
      have maximum : Std.Usize.max = 2 ^ UScalarTy.Usize.numBits - 1 := by
        simp [Std.Usize.max, Std.Usize.numBits, UScalarTy.numBits]
      have positive : 0 < 2 ^ UScalarTy.Usize.numBits := by positivity
      omega
    have castValue : (UScalar.cast .Usize value).val = value.val :=
      UScalar.cast_val_mod_pow_of_inBounds_eq .Usize value within
    refine ⟨UScalar.cast .Usize value, ?_, ?_⟩
    · unfold minerva.metis.epoch.snapshot.decode.reader.usize_saturating_from_u64
      simp only [lift, bind_tc_ok]
      simp [UScalar.lt_equiv, maxValue, over]
    · rw [castValue]
      exact (min_eq_left (Nat.le_of_not_gt over)).symm

/-- A cursor denotes exactly one suffix of its original frame. -/
def CursorRep (frame : Slice Std.U8) (consumed : Nat) (cursor : Cursor) : Prop :=
  cursor.frame_len = Slice.len frame ∧
    consumed ≤ frame.length ∧
    cursor.remaining.val = frame.val.drop consumed

/-- Construction establishes the zero-consumption representation. -/
theorem new_rep (frame : Slice Std.U8) :
    ∃ cursor,
      minerva.metis.epoch.snapshot.decode.reader.Cursor.new frame = ok cursor ∧
      CursorRep frame 0 cursor := by
  unfold minerva.metis.epoch.snapshot.decode.reader.Cursor.new CursorRep
  simp

private theorem checked_sub_exact (left right : Std.Usize)
    (within : right.val ≤ left.val) :
    ∃ difference,
      Usize.checked_sub left right = some difference ∧
      difference.val = left.val - right.val := by
  have specification := Usize.checked_sub_bv_spec left right
  generalize resultEq : Usize.checked_sub left right = result at specification
  cases result with
  | none => simp at specification; omega
  | some difference =>
      refine ⟨difference, rfl, ?_⟩
      simpa using specification.2.1

private theorem checked_sub_none (left right : Std.Usize)
    (outside : left.val < right.val) :
    Usize.checked_sub left right = none := by
  have specification := Usize.checked_sub_bv_spec left right
  generalize resultEq : Usize.checked_sub left right = result at specification
  cases result with
  | none => rfl
  | some difference => simp at specification; omega

/-- Checked splitting returns the exact prefix and suffix when the index fits. -/
theorem split_at_checked_success (slice : Slice T) (splitAt : Std.Usize)
    (within : splitAt.val ≤ slice.length) :
    ∃ firstPart rest,
      core.slice.Slice.split_at_checked slice splitAt =
        ok (some (firstPart, rest)) ∧
      firstPart.val = slice.val.take splitAt.val ∧
      rest.val = slice.val.drop splitAt.val ∧
      slice.val = firstPart.val ++ rest.val := by
  simp [core.slice.Slice.split_at_checked, MinervaExtract.SliceModel.takeView,
    MinervaExtract.SliceModel.dropView, within]

/-- Checked splitting refuses exactly the out-of-bounds indices. -/
theorem split_at_checked_refusal (slice : Slice T) (splitAt : Std.Usize)
    (outside : slice.length < splitAt.val) :
    core.slice.Slice.split_at_checked slice splitAt = ok none := by
  simp [core.slice.Slice.split_at_checked, Nat.not_le.mpr outside]

/-- Fixed-width splitting returns an array with the exact prefix bytes and the
    exact remaining suffix. -/
theorem split_first_chunk_success (slice : Slice T) (width : Std.Usize)
    (within : width.val ≤ slice.length) :
    ∃ chunk suffix,
      core.slice.Slice.split_first_chunk width slice =
        ok (some (chunk, suffix)) ∧
      chunk.val = slice.val.take width.val ∧
      suffix.val = slice.val.drop width.val ∧
      slice.val = chunk.val ++ suffix.val := by
  simp [core.slice.Slice.split_first_chunk, MinervaExtract.SliceModel.chunk,
    MinervaExtract.SliceModel.dropView, within]

/-- Fixed-width splitting refuses exactly widths larger than the input. -/
theorem split_first_chunk_refusal (slice : Slice T) (width : Std.Usize)
    (outside : slice.length < width.val) :
    core.slice.Slice.split_first_chunk width slice = ok none := by
  simp [core.slice.Slice.split_first_chunk, Nat.not_le.mpr outside]

/-- The generated offset is the unique consumed-prefix length. -/
theorem offset_exact (frame : Slice Std.U8) (consumed : Nat) (cursor : Cursor)
    (represented : CursorRep frame consumed cursor) :
    ∃ offset,
      minerva.metis.epoch.snapshot.decode.reader.Cursor.offset cursor =
        ok offset ∧
      offset.val = consumed := by
  rcases represented with ⟨frameLength, consumedBound, remaining⟩
  have remainingLength : cursor.remaining.length = frame.length - consumed := by
    calc
      cursor.remaining.length = (frame.val.drop consumed).length := by
        exact congrArg List.length remaining
      _ = frame.length - consumed := List.length_drop
  have subtraction :=
    UScalar.sub_equiv (Slice.len frame) (Slice.len cursor.remaining)
  generalize resultEq : Slice.len frame - Slice.len cursor.remaining = result at subtraction
  cases result with
  | fail error => simp [remainingLength] at subtraction; omega
  | div => simp at subtraction
  | ok offset =>
      refine ⟨offset, ?_, ?_⟩
      · unfold minerva.metis.epoch.snapshot.decode.reader.Cursor.offset
        simpa only [frameLength] using resultEq
      · simp [remainingLength] at subtraction
        have frameDecomp := Nat.sub_add_cancel consumedBound
        have sameSum :
            offset.val + (frame.length - consumed) =
              consumed + (frame.length - consumed) := by
          calc
            offset.val + (frame.length - consumed) = frame.length :=
              subtraction.1.symm
            _ = (frame.length - consumed) + consumed := frameDecomp.symm
            _ = consumed + (frame.length - consumed) := Nat.add_comm _ _
        exact Nat.add_right_cancel sameSum

/-- A successful generated fixed-width read returns the exact prefix and the
    sole cursor for the exact remaining suffix. -/
theorem take_array_success (frame : Slice Std.U8) (consumed : Nat)
    (cursor : Cursor) (width : Std.Usize)
    (represented : CursorRep frame consumed cursor)
    (within : width.val ≤ cursor.remaining.length) :
    ∃ bytes next,
      minerva.metis.epoch.snapshot.decode.reader.Cursor.take_array
          width cursor = ok (core.result.Result.Ok (bytes, next)) ∧
      bytes.val = cursor.remaining.val.take width.val ∧
      next.frame_len = cursor.frame_len ∧
      next.remaining.val = cursor.remaining.val.drop width.val ∧
      CursorRep frame (consumed + width.val) next := by
  rcases offset_exact frame consumed cursor represented with
    ⟨offset, offsetResult, offsetValue⟩
  rcases represented with ⟨frameLength, consumedBound, remaining⟩
  have remainingLength : cursor.remaining.length = frame.length - consumed := by
    calc
      cursor.remaining.length = (frame.val.drop consumed).length := by
        exact congrArg List.length remaining
      _ = frame.length - consumed := List.length_drop
  have nextBound : consumed + width.val ≤ frame.length := by
    omega
  have withinFrame : width.val ≤ frame.length - consumed := by
    rw [← remainingLength]
    exact within
  unfold minerva.metis.epoch.snapshot.decode.reader.Cursor.take_array
  rw [offsetResult]
  simp [core.slice.Slice.split_first_chunk, MinervaExtract.SliceModel.chunk,
    MinervaExtract.SliceModel.dropView, withinFrame, CursorRep, frameLength,
    remaining, List.drop_drop, nextBound]

/-- Eight available bytes decode to one scalar and advance the represented
    cursor exactly once. -/
theorem read_u64_success (frame : Slice Std.U8) (consumed : Nat)
    (cursor : Cursor) (represented : CursorRep frame consumed cursor)
    (within : 8 ≤ cursor.remaining.length) :
    ∃ count next,
      minerva.metis.epoch.snapshot.decode.reader.read_u64 cursor =
        ok (core.result.Result.Ok (count, next)) ∧
      CursorRep frame (consumed + 8) next := by
  rcases take_array_success frame consumed cursor 8#usize represented
      (by simpa using within) with
    ⟨bytes, next, taken, _, _, _, nextRepresented⟩
  refine ⟨core.num.U64.from_be_bytes bytes, next, ?_, nextRepresented⟩
  unfold minerva.metis.epoch.snapshot.decode.reader.read_u64
  rw [taken]
  simp [core.result.Result.Insts.CoreOpsTry.branch, lift]

/-- A refused generated read returns the production error and no successor
    cursor. -/
theorem take_array_refusal (frame : Slice Std.U8) (consumed : Nat)
    (cursor : Cursor) (width : Std.Usize)
    (represented : CursorRep frame consumed cursor)
    (outside : cursor.remaining.length < width.val) :
    ∃ offset,
      minerva.metis.epoch.snapshot.decode.reader.Cursor.take_array
          width cursor =
        ok (core.result.Result.Err
          (minerva.metis.epoch.snapshot.error.EpochLedgerDecodeError.UnexpectedLength
            offset width
            (Slice.len cursor.remaining))) ∧
      offset.val = consumed := by
  rcases offset_exact frame consumed cursor represented with
    ⟨offset, offsetResult, offsetValue⟩
  refine ⟨offset, ?_, offsetValue⟩
  unfold minerva.metis.epoch.snapshot.decode.reader.Cursor.take_array
  rw [offsetResult]
  simp [core.slice.Slice.split_first_chunk, Nat.not_le.mpr outside]

/-- A short count prefix refuses before collection policy is evaluated. -/
theorem read_count_prefix_refusal (frame : Slice Std.U8) (consumed : Nat)
    (cursor : Cursor) (collection : Collection) (max minRow : Std.Usize)
    (represented : CursorRep frame consumed cursor)
    (short : cursor.remaining.length < 8) :
    ∃ offset,
      minerva.metis.epoch.snapshot.decode.reader.read_count
          cursor collection max minRow =
        ok (core.result.Result.Err
          (minerva.metis.epoch.snapshot.error.EpochLedgerDecodeError.UnexpectedLength
            offset 8#usize (Slice.len cursor.remaining))) ∧
      offset.val = consumed := by
  rcases take_array_refusal frame consumed cursor 8#usize represented
      (by simpa using short) with ⟨offset, refused, offsetValue⟩
  refine ⟨offset, ?_, offsetValue⟩
  unfold minerva.metis.epoch.snapshot.decode.reader.read_count
    minerva.metis.epoch.snapshot.decode.reader.read_u64
  rw [refused]
  simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

/-- After the count prefix decodes, the item ceiling has strict precedence
    over the byte lower bound. -/
theorem read_count_too_many (cursor next : Cursor) (collection : Collection)
    (max minRow : Std.Usize) (count : Std.U64)
    (decoded :
      minerva.metis.epoch.snapshot.decode.reader.read_u64 cursor =
        ok (core.result.Result.Ok (count, next)))
    (overBudget : max.val < count.val) :
    minerva.metis.epoch.snapshot.decode.reader.read_count
        cursor collection max minRow =
      ok (core.result.Result.Err
        (minerva.metis.epoch.snapshot.error.EpochLedgerDecodeError.TooMany
          collection count (UScalar.cast .U64 max))) := by
  unfold minerva.metis.epoch.snapshot.decode.reader.read_count
  rw [decoded]
  simp [core.result.Result.Insts.CoreOpsTry.branch,
    minerva.metis.epoch.snapshot.decode.reader.Cursor.remaining_len,
    preflight_too_many, overBudget, lift]

/-- Once the item ceiling passes, an unbacked declaration returns the exact
    byte requirement and current cursor diagnostics. -/
theorem read_count_insufficient (frame : Slice Std.U8) (consumed : Nat)
    (cursor next : Cursor) (collection : Collection)
    (max minRow : Std.Usize) (count : Std.U64)
    (decoded :
      minerva.metis.epoch.snapshot.decode.reader.read_u64 cursor =
        ok (core.result.Result.Ok (count, next)))
    (represented : CursorRep frame consumed next)
    (withinBudget : count.val ≤ max.val)
    (insufficient : next.remaining.length < saturatedNeed count minRow) :
    ∃ (needed : Std.U64) (diagnostic offset : Std.Usize),
      minerva.metis.epoch.snapshot.decode.reader.read_count
          cursor collection max minRow =
        ok (core.result.Result.Err
          (minerva.metis.epoch.snapshot.error.EpochLedgerDecodeError.UnexpectedLength
            offset diagnostic (Slice.len next.remaining))) ∧
      needed.val = saturatedNeed count minRow ∧
      diagnostic.val = min (saturatedNeed count minRow) Std.Usize.max ∧
      offset.val = consumed := by
  rcases preflight_insufficient count max minRow (Slice.len next.remaining)
      withinBudget (by simpa using insufficient) with
    ⟨needed, preflightResult, neededValue⟩
  rcases diagnostic_needed_val needed with
    ⟨diagnostic, diagnosticResult, diagnosticValue⟩
  rcases offset_exact frame consumed next represented with
    ⟨offset, offsetResult, offsetValue⟩
  have diagnosticExact :
      diagnostic.val = min (saturatedNeed count minRow) Std.Usize.max := by
    rw [diagnosticValue, neededValue]
  refine ⟨needed, diagnostic, offset, ?_, neededValue,
    diagnosticExact, offsetValue⟩
  unfold minerva.metis.epoch.snapshot.decode.reader.read_count
  rw [decoded]
  simp [core.result.Result.Insts.CoreOpsTry.branch,
    minerva.metis.epoch.snapshot.decode.reader.Cursor.remaining_len,
    preflightResult, offsetResult, diagnosticResult]

/-- A byte-backed, within-budget count returns the decoded count and the same
    successor cursor produced by the scalar read. -/
theorem read_count_accepts (cursor next : Cursor) (collection : Collection)
    (max minRow : Std.Usize) (count : Std.U64)
    (decoded :
      minerva.metis.epoch.snapshot.decode.reader.read_u64 cursor =
        ok (core.result.Result.Ok (count, next)))
    (withinBudget : count.val ≤ max.val)
    (backed : saturatedNeed count minRow ≤ next.remaining.length) :
    minerva.metis.epoch.snapshot.decode.reader.read_count
        cursor collection max minRow =
      ok (core.result.Result.Ok (count, next)) := by
  unfold minerva.metis.epoch.snapshot.decode.reader.read_count
  rw [decoded]
  simp [core.result.Result.Insts.CoreOpsTry.branch,
    minerva.metis.epoch.snapshot.decode.reader.Cursor.remaining_len,
    preflight_accepts, withinBudget, backed]

/-- A valid nested suffix length advances by the complementary prefix and
    rebuilds that exact suffix from the current cursor. -/
theorem retain_suffix_success (frame : Slice Std.U8) (consumed : Nat)
    (cursor : Cursor) (suffixLength : Std.Usize)
    (represented : CursorRep frame consumed cursor)
    (within : suffixLength.val ≤ cursor.remaining.length) :
    let advanced := cursor.remaining.length - suffixLength.val
    ∃ next,
      minerva.metis.epoch.snapshot.decode.reader.Cursor.retain_suffix
          cursor suffixLength = ok (core.result.Result.Ok next) ∧
      next.frame_len = cursor.frame_len ∧
      next.remaining.val = cursor.remaining.val.drop advanced ∧
      cursor.remaining.val =
        cursor.remaining.val.take advanced ++ next.remaining.val ∧
      CursorRep frame (consumed + advanced) next := by
  dsimp only
  rcases represented with ⟨frameLength, consumedBound, remaining⟩
  have remainingLength : cursor.remaining.length = frame.length - consumed := by
    calc
      cursor.remaining.length = (frame.val.drop consumed).length := by
        exact congrArg List.length remaining
      _ = frame.length - consumed := List.length_drop
  rcases checked_sub_exact (Slice.len cursor.remaining) suffixLength within with
    ⟨advanced, checkedResult, advancedValue⟩
  have advancedNat :
      advanced.val = cursor.remaining.length - suffixLength.val := by
    simpa only [Slice.len_val] using advancedValue
  have advancedWithin : advanced.val ≤ cursor.remaining.length := by
    rw [advancedNat]
    exact Nat.sub_le _ _
  have nextBound :
      consumed + (cursor.remaining.length - suffixLength.val) ≤ frame.length := by
    calc
      consumed + (cursor.remaining.length - suffixLength.val) ≤
          consumed + cursor.remaining.length :=
        Nat.add_le_add_left (Nat.sub_le _ _) consumed
      _ = consumed + (frame.length - consumed) := by rw [remainingLength]
      _ = frame.length := Nat.add_sub_of_le consumedBound
  have nextBoundFrame :
      consumed + (frame.length - consumed - suffixLength.val) ≤ frame.length := by
    simpa only [remainingLength] using nextBound
  unfold minerva.metis.epoch.snapshot.decode.reader.Cursor.retain_suffix
  simp only [checkedResult, lift, bind_tc_ok]
  simp [core.slice.Slice.split_at_checked, MinervaExtract.SliceModel.takeView,
    MinervaExtract.SliceModel.dropView, advancedNat, CursorRep, frameLength,
    remaining, List.drop_drop, nextBoundFrame]

/-- An oversized nested suffix report is rejected at the current offset and
    yields no successor cursor. -/
theorem retain_suffix_refusal (frame : Slice Std.U8) (consumed : Nat)
    (cursor : Cursor) (suffixLength : Std.Usize)
    (represented : CursorRep frame consumed cursor)
    (outside : cursor.remaining.length < suffixLength.val) :
    ∃ offset,
      minerva.metis.epoch.snapshot.decode.reader.Cursor.retain_suffix
          cursor suffixLength =
        ok (core.result.Result.Err
          (minerva.metis.epoch.snapshot.error.EpochLedgerDecodeError.UnexpectedLength
            offset suffixLength (Slice.len cursor.remaining))) ∧
      offset.val = consumed := by
  rcases offset_exact frame consumed cursor represented with
    ⟨offset, offsetResult, offsetValue⟩
  have checkedNone :
      Usize.checked_sub (Slice.len cursor.remaining) suffixLength = none := by
    apply checked_sub_none
    simpa only [Slice.len_val] using outside
  refine ⟨offset, ?_, offsetValue⟩
  unfold minerva.metis.epoch.snapshot.decode.reader.Cursor.retain_suffix
  simp [checkedNone, offsetResult, lift, bind_tc_ok]

/-- Finish accepts an exactly exhausted represented frame. -/
theorem finish_success (frame : Slice Std.U8) (consumed : Nat)
    (cursor : Cursor) (represented : CursorRep frame consumed cursor)
    (exhausted : consumed = frame.length) :
    minerva.metis.epoch.snapshot.decode.reader.Cursor.finish cursor =
      ok (core.result.Result.Ok ()) := by
  rcases represented with ⟨_, _, remaining⟩
  have remainingEmpty : cursor.remaining.length = 0 := by
    calc
      cursor.remaining.length = (frame.val.drop consumed).length := by
        exact congrArg List.length remaining
      _ = frame.length - consumed := List.length_drop
      _ = 0 := by omega
  unfold minerva.metis.epoch.snapshot.decode.reader.Cursor.finish
  simp [core.slice.Slice.is_empty, remainingEmpty]

/-- Finish reports the exact current offset and trailing byte count otherwise. -/
theorem finish_trailing (frame : Slice Std.U8) (consumed : Nat)
    (cursor : Cursor) (represented : CursorRep frame consumed cursor)
    (trailing : consumed < frame.length) :
    ∃ offset,
      minerva.metis.epoch.snapshot.decode.reader.Cursor.finish cursor =
        ok (core.result.Result.Err
          (minerva.metis.epoch.snapshot.error.EpochLedgerDecodeError.UnexpectedLength
            offset 0#usize (Slice.len cursor.remaining))) ∧
      offset.val = consumed := by
  rcases offset_exact frame consumed cursor represented with
    ⟨offset, offsetResult, offsetValue⟩
  have remainingNonempty : cursor.remaining.length ≠ 0 := by
    rcases represented with ⟨_, consumedBound, remaining⟩
    have remainingLength : cursor.remaining.length = frame.length - consumed := by
      calc
        cursor.remaining.length = (frame.val.drop consumed).length := by
          exact congrArg List.length remaining
        _ = frame.length - consumed := List.length_drop
    omega
  refine ⟨offset, ?_, offsetValue⟩
  unfold minerva.metis.epoch.snapshot.decode.reader.Cursor.finish
  simp [core.slice.Slice.is_empty, remainingNonempty, offsetResult]

/-- Finish succeeds exactly at the end of the represented frame. -/
theorem finish_iff (frame : Slice Std.U8) (consumed : Nat)
    (cursor : Cursor) (represented : CursorRep frame consumed cursor) :
    minerva.metis.epoch.snapshot.decode.reader.Cursor.finish cursor =
        ok (core.result.Result.Ok ()) ↔
      consumed = frame.length := by
  constructor
  · intro finished
    by_contra notExhausted
    have trailing : consumed < frame.length :=
      Nat.lt_of_le_of_ne represented.2.1 notExhausted
    rcases finish_trailing frame consumed cursor represented trailing with
      ⟨offset, refused, _⟩
    rw [finished] at refused
    simp at refused
  · exact finish_success frame consumed cursor represented

/-- The exact-decomposition clause rejects a one-byte tail skip. -/
theorem off_by_one_tail_breaks_decomposition :
    ([0, 1] : List Nat) ≠
      ([0, 1] : List Nat).take 1 ++ ([0, 1] : List Nat).drop 2 := by
  decide

/-- Byte decomposition rejects a same-length remainder from different bytes. -/
theorem foreign_tail_breaks_decomposition :
    ([0, 1] : List Nat) ≠ [0] ++ [9] := by
  decide

end Reader

/-- info: 'Reader.new_rep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Reader.new_rep

/-- info: 'Reader.split_at_checked_success' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Reader.split_at_checked_success

/-- info: 'Reader.split_at_checked_refusal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Reader.split_at_checked_refusal

/-- info: 'Reader.split_first_chunk_success' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Reader.split_first_chunk_success

/-- info: 'Reader.split_first_chunk_refusal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Reader.split_first_chunk_refusal

/-- info: 'Reader.offset_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Reader.offset_exact

/-- info: 'Reader.take_array_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Reader.take_array_success

/-- info: 'Reader.take_array_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Reader.take_array_refusal

/-- info: 'Reader.retain_suffix_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Reader.retain_suffix_success

/-- info: 'Reader.retain_suffix_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Reader.retain_suffix_refusal

/-- info: 'Reader.finish_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Reader.finish_success

/-- info: 'Reader.finish_trailing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Reader.finish_trailing

/-- info: 'Reader.finish_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Reader.finish_iff

/-- info: 'Reader.saturating_mul_val' depends on axioms: [propext] -/
#guard_msgs in #print axioms Reader.saturating_mul_val

/-- info: 'Reader.preflight_too_many' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Reader.preflight_too_many

/-- info: 'Reader.preflight_insufficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Reader.preflight_insufficient

/-- info: 'Reader.preflight_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Reader.preflight_accepts

/-- info: 'Reader.diagnostic_needed_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Reader.diagnostic_needed_val

/-- info: 'Reader.read_u64_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Reader.read_u64_success

/-- info: 'Reader.read_count_prefix_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Reader.read_count_prefix_refusal

/-- info: 'Reader.read_count_too_many' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Reader.read_count_too_many

/-- info: 'Reader.read_count_insufficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Reader.read_count_insufficient

/-- info: 'Reader.read_count_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Reader.read_count_accepts

/-- info: 'Reader.off_by_one_tail_breaks_decomposition' does not depend on any axioms -/
#guard_msgs in #print axioms Reader.off_by_one_tail_breaks_decomposition

/-- info: 'Reader.foreign_tail_breaks_decomposition' does not depend on any axioms -/
#guard_msgs in #print axioms Reader.foreign_tail_breaks_decomposition
