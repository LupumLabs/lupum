/- Production nested-vector admission and affine cursor composition. -/
import DecodeVector.Funs
import Reader.VersionVector
import ScalarCasts

open Aeneas Aeneas.Std Result ControlFlow Error
open minerva

namespace DecodeVector

abbrev Cursor := minerva.metis.epoch.snapshot.decode.reader.Cursor
abbrev Vector := minerva.metis.version_vector.VersionVector

private theorem decode_vector_frame_success_decomposes
    (cursor next : Cursor) (maxEntries : Std.Usize) (vector : Vector)
    (accepted :
      minerva.metis.epoch.snapshot.decode.decode_vector_frame
          cursor maxEntries =
        ok (core.result.Result.Ok (vector, next))) :
    ∃ entries : Std.U32, ∃ tail : Slice Std.U8,
      minerva.metis.version_vector.wire.VersionVector.wire_entry_count
          cursor.remaining = ok (core.result.Result.Ok entries) ∧
      entries.val ≤ maxEntries.val ∧
      minerva.metis.version_vector.wire.VersionVector.from_prefix
          cursor.remaining = ok (core.result.Result.Ok (vector, tail)) ∧
      minerva.metis.epoch.snapshot.decode.reader.Cursor.retain_suffix
          cursor (Slice.len tail) = ok (core.result.Result.Ok next) := by
  unfold minerva.metis.epoch.snapshot.decode.decode_vector_frame at accepted
  unfold minerva.metis.epoch.snapshot.decode.reader.Cursor.impl.remaining at accepted
  simp only [bind_tc_ok] at accepted
  generalize countResultEq :
    minerva.metis.version_vector.wire.VersionVector.wire_entry_count
        cursor.remaining = countResult at accepted
  cases countResult with
  | fail error => simp at accepted
  | div => simp at accepted
  | ok result =>
      cases result with
      | Err error => simp at accepted
      | Ok entries =>
          simp only [lift, bind_tc_ok] at accepted
          split at accepted
          · simp at accepted
          · rename_i withinBudget
            have entryBound : entries.val ≤ maxEntries.val := by
              have maxCast :=
                MinervaExtract.ScalarCasts.usize_to_u64_val maxEntries
              simp only [UScalar.lt_equiv] at withinBudget
              scalar_tac
            generalize parserResultEq :
              minerva.metis.version_vector.wire.VersionVector.from_prefix
                  cursor.remaining = parserResult at accepted
            cases parserResult with
            | fail error => simp at accepted
            | div => simp at accepted
            | ok parserResult =>
                cases parserResult with
                | Err error => simp at accepted
                | Ok decoded =>
                    rcases decoded with ⟨decodedVector, tail⟩
                    simp only [bind_tc_ok] at accepted
                    generalize retainedEq :
                      minerva.metis.epoch.snapshot.decode.reader.Cursor.retain_suffix
                          cursor (Slice.len tail) = retained at accepted
                    cases retained with
                    | fail error => simp [retainedEq] at accepted
                    | div => simp [retainedEq] at accepted
                    | ok retained =>
                        cases retained with
                        | Err error => simp [retainedEq] at accepted
                        | Ok decodedNext =>
                            simp [retainedEq] at accepted
                            rcases accepted with ⟨vectorEq, nextEq⟩
                            subst decodedVector
                            subst decodedNext
                            exact ⟨entries, tail, rfl, entryBound, rfl,
                              retainedEq⟩

/-- Structural count refusal is returned before budget or row decoding. -/
theorem decode_vector_frame_count_refusal
    (cursor : Cursor) (maxEntries : Std.Usize)
    (source : minerva.metis.version_vector.wire.DecodeError)
    (refused :
      minerva.metis.version_vector.wire.VersionVector.wire_entry_count
          cursor.remaining = ok (core.result.Result.Err source)) :
    minerva.metis.epoch.snapshot.decode.decode_vector_frame
        cursor maxEntries =
      ok (core.result.Result.Err
        (minerva.metis.epoch.snapshot.decode.DecodeVectorError.Wire source)) := by
  unfold minerva.metis.epoch.snapshot.decode.decode_vector_frame
  unfold minerva.metis.epoch.snapshot.decode.reader.Cursor.impl.remaining
  simp only [bind_tc_ok, refused]

/-- An over-budget structural count is returned before canonical row decoding. -/
theorem decode_vector_frame_too_many
    (cursor : Cursor) (maxEntries : Std.Usize) (entries : Std.U32)
    (counted :
      minerva.metis.version_vector.wire.VersionVector.wire_entry_count
          cursor.remaining = ok (core.result.Result.Ok entries))
    (overBudget : maxEntries.val < entries.val) :
    ∃ count budget : Std.U64,
      minerva.metis.epoch.snapshot.decode.decode_vector_frame
          cursor maxEntries =
        ok (core.result.Result.Err
          (minerva.metis.epoch.snapshot.decode.DecodeVectorError.TooMany
            count budget)) ∧
      count.val = entries.val ∧ budget.val = maxEntries.val := by
  unfold minerva.metis.epoch.snapshot.decode.decode_vector_frame
  unfold minerva.metis.epoch.snapshot.decode.reader.Cursor.impl.remaining
  simp only [bind_tc_ok, counted, lift]
  split
  · simp_all [UScalar.lt_equiv]
  · simp_all [UScalar.lt_equiv]

/-- Within budget, canonical parser refusal is returned before cursor retention. -/
theorem decode_vector_frame_parser_refusal
    (cursor : Cursor) (maxEntries : Std.Usize) (entries : Std.U32)
    (source : minerva.metis.version_vector.wire.DecodeError)
    (counted :
      minerva.metis.version_vector.wire.VersionVector.wire_entry_count
          cursor.remaining = ok (core.result.Result.Ok entries))
    (withinBudget : entries.val ≤ maxEntries.val)
    (refused :
      minerva.metis.version_vector.wire.VersionVector.from_prefix
          cursor.remaining = ok (core.result.Result.Err source)) :
    minerva.metis.epoch.snapshot.decode.decode_vector_frame
        cursor maxEntries =
      ok (core.result.Result.Err
        (minerva.metis.epoch.snapshot.decode.DecodeVectorError.Wire source)) := by
  unfold minerva.metis.epoch.snapshot.decode.decode_vector_frame
  unfold minerva.metis.epoch.snapshot.decode.reader.Cursor.impl.remaining
  simp only [bind_tc_ok, counted, lift]
  split
  · simp_all [UScalar.lt_equiv]
    scalar_tac
  · simp only [bind_tc_ok, refused]

/-- After canonical parsing, suffix-retention refusal remains a cursor error. -/
theorem decode_vector_frame_cursor_refusal
    (cursor : Cursor) (maxEntries : Std.Usize) (entries : Std.U32)
    (vector : Vector) (tail : Slice Std.U8)
    (error : minerva.metis.epoch.snapshot.error.EpochLedgerDecodeError)
    (counted :
      minerva.metis.version_vector.wire.VersionVector.wire_entry_count
          cursor.remaining = ok (core.result.Result.Ok entries))
    (withinBudget : entries.val ≤ maxEntries.val)
    (accepted :
      minerva.metis.version_vector.wire.VersionVector.from_prefix
          cursor.remaining = ok (core.result.Result.Ok (vector, tail)))
    (refused :
      minerva.metis.epoch.snapshot.decode.reader.Cursor.retain_suffix
          cursor (Slice.len tail) = ok (core.result.Result.Err error)) :
    minerva.metis.epoch.snapshot.decode.decode_vector_frame
        cursor maxEntries =
      ok (core.result.Result.Err
        (minerva.metis.epoch.snapshot.decode.DecodeVectorError.Cursor error)) := by
  unfold minerva.metis.epoch.snapshot.decode.decode_vector_frame
  unfold minerva.metis.epoch.snapshot.decode.reader.Cursor.impl.remaining
  simp only [bind_tc_ok, counted, lift]
  split
  · simp_all [UScalar.lt_equiv]
    scalar_tac
  · simp only [bind_tc_ok, accepted]
    change (do
      let result ←
        minerva.metis.epoch.snapshot.decode.reader.Cursor.retain_suffix
          cursor (Slice.len tail)
      match result with
      | core.result.Result.Ok next =>
          ok (core.result.Result.Ok (vector, next))
      | core.result.Result.Err source =>
          ok (core.result.Result.Err
            (minerva.metis.epoch.snapshot.decode.DecodeVectorError.Cursor
              source))) = _
    simp only [bind_tc_ok, refused]

/-- Production nested-vector success respects the entry budget and carries the
    parser's canonical representation through the affine cursor transition. -/
theorem decode_vector_frame_success
    (frame : Slice Std.U8) (consumed : Nat) (cursor next : Cursor)
    (maxEntries : Std.Usize) (vector : Vector)
    (represented : Reader.CursorRep frame consumed cursor)
    (accepted :
      minerva.metis.epoch.snapshot.decode.decode_vector_frame
          cursor maxEntries =
        ok (core.result.Result.Ok (vector, next))) :
    ∃ entries : Std.U32, ∃ tail : Slice Std.U8, ∃ wireBytes : List Std.U8,
      minerva.metis.version_vector.wire.VersionVector.wire_entry_count
          cursor.remaining = ok (core.result.Result.Ok entries) ∧
      entries.val ≤ maxEntries.val ∧
      minerva.metis.version_vector.wire.VersionVector.from_prefix
          cursor.remaining = ok (core.result.Result.Ok (vector, tail)) ∧
      VersionVector.Wire.CanonicalRep vector wireBytes ∧
      cursor.remaining.val = wireBytes ++ tail.val ∧
      next.remaining.val = tail.val ∧
      Reader.CursorRep frame (consumed + wireBytes.length) next := by
  rcases decode_vector_frame_success_decomposes cursor next maxEntries vector
      accepted with
    ⟨entries, tail, countResultEq, entryBound, parserResultEq, retainedEq⟩
  rcases Reader.VersionVector.from_prefix_retain_suffix
      frame consumed cursor vector tail represented parserResultEq with
    ⟨wireFrame, inspected, framed, tailEq, rows, wireBytes, canonical,
      decomposition, composedNext, retained, nextTail, nextRep⟩
  have composedNextEq : composedNext = next := by
    rw [retainedEq] at retained
    simp at retained
    exact retained.symm
  subst composedNext
  have prefixLength :
      cursor.remaining.length - tail.length = wireBytes.length := by
    have lengths := congrArg List.length decomposition
    simp only [List.length_append] at lengths
    change cursor.remaining.length = wireBytes.length + tail.length at lengths
    omega
  refine ⟨entries, tail, wireBytes, countResultEq, entryBound, parserResultEq,
    canonical, decomposition, nextTail, ?_⟩
  simpa only [prefixLength] using nextRep

/-- info: 'DecodeVector.decode_vector_frame_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms DecodeVector.decode_vector_frame_success

/-- info: 'DecodeVector.decode_vector_frame_count_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms DecodeVector.decode_vector_frame_count_refusal

/-- info: 'DecodeVector.decode_vector_frame_too_many' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms DecodeVector.decode_vector_frame_too_many

/-- info: 'DecodeVector.decode_vector_frame_parser_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms DecodeVector.decode_vector_frame_parser_refusal

/-- info: 'DecodeVector.decode_vector_frame_cursor_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms DecodeVector.decode_vector_frame_cursor_refusal

end DecodeVector
