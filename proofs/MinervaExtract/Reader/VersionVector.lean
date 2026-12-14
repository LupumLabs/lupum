/- Affine cursor composition for canonical VersionVector prefixes. -/
import Reader.Proofs
import VersionVector.WireProofs

open Aeneas Aeneas.Std Result ControlFlow Error
open minerva

namespace Reader.VersionVector

abbrev Cursor := minerva.metis.epoch.snapshot.decode.reader.Cursor
abbrev Vector := minerva.metis.version_vector.VersionVector
abbrev WireFrame := minerva.metis.version_vector.wire.WireFrame

/-- A canonical nested prefix advances the outer cursor by exactly that prefix
    and reconstructs the parser's borrowed tail from the outer frame. -/
theorem from_prefix_retain_suffix (frame : Slice Std.U8) (consumed : Nat)
    (cursor : Cursor) (vector : Vector) (tail : Slice Std.U8)
    (represented : Reader.CursorRep frame consumed cursor)
    (accepted :
      minerva.metis.version_vector.wire.VersionVector.from_prefix
          cursor.remaining =
        ok (core.result.Result.Ok (vector, tail))) :
    ∃ wireFrame : WireFrame,
      minerva.metis.version_vector.wire.inspect_frame cursor.remaining =
          ok (core.result.Result.Ok wireFrame) ∧
      VersionVector.Wire.FrameSem cursor.remaining wireFrame ∧
      tail = wireFrame.tail ∧
      VersionVector.Wire.RowsSem wireFrame.entries vector ∧
      ∃ wireBytes : List Std.U8,
        VersionVector.Wire.CanonicalRep vector wireBytes ∧
          cursor.remaining.val = wireBytes ++ tail.val ∧
          ∃ next,
            minerva.metis.epoch.snapshot.decode.reader.Cursor.retain_suffix
                cursor (Slice.len tail) = ok (core.result.Result.Ok next) ∧
            next.remaining.val = tail.val ∧
            Reader.CursorRep frame
              (consumed + (cursor.remaining.length - tail.length)) next := by
  rcases VersionVector.Wire.from_prefix_success_canonical
      cursor.remaining tail vector accepted with
    ⟨wireBytes, wireDecomposition, canonical⟩
  rcases VersionVector.Wire.from_prefix_success_rows
      cursor.remaining tail vector accepted with
    ⟨wireFrame, inspected, framed, tailEq, rows⟩
  rcases framed with ⟨header, headerSem, decomposition⟩
  let consumedPrefix := header.val ++ wireFrame.entries.val
  have exactSuffix :
      cursor.remaining.val = consumedPrefix ++ tail.val := by
    simpa only [consumedPrefix, List.append_assoc, tailEq] using decomposition
  have lengths := congrArg List.length exactSuffix
  simp only [List.length_append] at lengths
  change cursor.remaining.length = consumedPrefix.length + tail.length at lengths
  have tailWithin : tail.length ≤ cursor.remaining.length := by
    omega
  have advanced :
      cursor.remaining.length - tail.length = consumedPrefix.length := by
    omega
  rcases Reader.retain_suffix_success frame consumed cursor (Slice.len tail)
      represented (by simpa only [Slice.len_val] using tailWithin) with
    ⟨next, retained, _frameLength, nextRemaining, _partition, nextRep⟩
  have nextTail : next.remaining.val = tail.val := by
    rw [nextRemaining]
    simp only [Slice.len_val, exactSuffix, advanced]
    simp
  refine ⟨wireFrame, inspected, ⟨header, headerSem, decomposition⟩, tailEq, rows,
    wireBytes, canonical, wireDecomposition, next, retained, nextTail, ?_⟩
  simpa only [Slice.len_val] using nextRep

/-- info: 'Reader.VersionVector.from_prefix_retain_suffix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Reader.VersionVector.from_prefix_retain_suffix

end Reader.VersionVector
