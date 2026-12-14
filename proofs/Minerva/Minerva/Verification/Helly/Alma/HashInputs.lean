import Helly.Alma.Extracted.Funs
import Mathlib.Tactic.IntervalCases

open Aeneas Aeneas.Std Result
open Helly.Alma (Digest)
open alma.collab.shared_text

namespace Minerva.Verification.Helly.Alma.HashInputs

/-- ASCII domain separator `alma-collab-document-binding-v1`. -/
def documentDomain : List Std.U8 :=
    [97#u8, 108#u8, 109#u8, 97#u8, 45#u8, 99#u8, 111#u8, 108#u8, 108#u8, 97#u8, 98#u8, 45#u8,
    100#u8, 111#u8, 99#u8, 117#u8, 109#u8, 101#u8, 110#u8, 116#u8, 45#u8, 98#u8, 105#u8, 110#u8,
    100#u8, 105#u8, 110#u8, 103#u8, 45#u8, 118#u8, 49#u8]

/-- ASCII domain separator `alma-collab-cursor-binding-v1`. -/
def cursorDomain : List Std.U8 :=
    [97#u8, 108#u8, 109#u8, 97#u8, 45#u8, 99#u8, 111#u8, 108#u8, 108#u8, 97#u8, 98#u8, 45#u8,
    99#u8, 117#u8, 114#u8, 115#u8, 111#u8, 114#u8, 45#u8, 98#u8, 105#u8, 110#u8, 100#u8, 105#u8,
    110#u8, 103#u8, 45#u8, 118#u8, 49#u8]

def dotBytes (station : Std.U32) (counter : Std.U64) : List Std.U8 :=
  (core.num.U32.to_le_bytes station).val ++ (core.num.U64.to_le_bytes counter).val

def rankBytes (rank : Std.U128) : List Std.U8 :=
  1#u8 :: (core.num.U128.to_be_bytes rank).val

def rankWire (rank : Std.U128) : Array Std.U8 17#usize :=
  ⟨rankBytes rank, by simp [rankBytes]⟩

theorem rank_exact (rank : Std.U128) :
    alma.minerva.kairos.stamp.wire.Kairos.to_bytes rank = ok (rankWire rank) := by
  simp [alma.minerva.kairos.stamp.wire.Kairos.to_bytes, Array.index_usize, lift]
  apply Subtype.ext
  dsimp [Array.make, rankWire, rankBytes, alma.minerva.kairos.stamp.wire.KAIROS_WIRE_V1]
  apply congrArg₂ List.cons
  · unfold alma.minerva.kairos.stamp.wire.KAIROS_WIRE_V1
    rfl
  apply List.ext_getElem
  · simp
  · intro index inList _inBytes
    have bound : index < 16 := by simpa using inList
    interval_cases index <;> rfl

theorem dot_exact (state : blake3.Hasher) (station : Std.U32) (counter : Std.U64) :
    hash_dot state (station, counter) = ok ⟨state.input ++ dotBytes station counter⟩ := by
  simp [hash_dot, blake3.Hasher.update, Array.to_slice, lift, dotBytes, List.append_assoc]

def anchorBytes (anchor : _root_.minerva.metis.rhapsody.placement.Anchor) : List Std.U8 :=
  match anchor with
  | .Origin => [0#u8]
  | .After dot => 1#u8 :: dotBytes dot.station dot.counter
  | .Before dot => 2#u8 :: dotBytes dot.station dot.counter

def locusBytes (locus : _root_.minerva.metis.rhapsody.placement.Locus) : List Std.U8 :=
  anchorBytes locus.anchor ++ rankBytes locus.rank

theorem locus_exact (state : blake3.Hasher)
    (locus : _root_.minerva.metis.rhapsody.placement.Locus) :
    hash_locus state locus = ok ⟨state.input ++ locusBytes locus⟩ := by
  cases locus with
  | mk anchor rank =>
    cases anchor <;>
      simp [hash_locus, blake3.Hasher.update, Array.to_slice, Array.make, lift,
        core.convert.IntoFrom.into,
        alma.PairU32U64.Insts.CoreConvertFromRawDot.from, dot_exact, rank_exact,
        rankWire, locusBytes, anchorBytes, List.append_assoc]

def identityBytes (dot : _root_.minerva.metis.dot.Dot) : List Std.U8 :=
  dotBytes dot.station dot.counter.val

def documentBytes (dot : _root_.minerva.metis.dot.Dot) (content : DocumentPayload) : List Std.U8 :=
  documentDomain ++
    match content with
    | .Text locus => [0#u8] ++ identityBytes dot ++ locusBytes locus
    | .Movement testimony => [1#u8] ++ identityBytes dot ++
        dotBytes testimony.target.station testimony.target.counter ++ locusBytes testimony.«to»

def documentKind (content : DocumentPayload) : DocumentBindingKind :=
  match content with
  | .Text _ => .Text
  | .Movement _ => .Movement

theorem document_exact (digest : Digest) (dot : _root_.minerva.metis.dot.Dot)
    (content : DocumentPayload) :
    document_binding digest dot content =
      ok ⟨documentKind content, digest (documentBytes dot content), none⟩ := by
  cases content <;>
    simp [document_binding, blake3.Hasher.new, blake3.Hasher.update,
      blake3.Hasher.finalize, blake3.Hash.as_bytes, Array.to_slice, Array.make, lift,
      core.convert.IntoFrom.into,
      alma.PairU32U64.Insts.CoreConvertFromDot.from,
      alma.PairU32U64.Insts.CoreConvertFromRawDot.from,
      core.num.nonzero.NonZero.get, dot_exact, locus_exact,
      documentBytes, documentKind, identityBytes, documentDomain, List.append_assoc] <;> rfl

def cursorAnchorBytes (anchor : alma.collab.CursorAnchor) : List Std.U8 :=
  match anchor with
  | .Origin => [0#u8]
  | .After dot => 1#u8 :: identityBytes dot

def cursorBytes (dot : _root_.minerva.metis.dot.Dot) (station : Std.U32)
    (anchor : alma.collab.CursorAnchor) : List Std.U8 :=
  cursorDomain ++ identityBytes dot ++
    (core.num.U32.to_le_bytes station).val ++ cursorAnchorBytes anchor

theorem cursor_exact (digest : Digest) (dot : _root_.minerva.metis.dot.Dot)
    (station : Std.U32) (anchor : alma.collab.CursorAnchor) :
    cursor_binding digest dot station anchor = ok (digest (cursorBytes dot station anchor)) := by
  cases anchor <;>
    simp [cursor_binding, blake3.Hasher.new, blake3.Hasher.update,
      blake3.Hasher.finalize, blake3.Hash.as_bytes, Array.to_slice, Array.make, lift,
      core.convert.IntoFrom.into,
      alma.PairU32U64.Insts.CoreConvertFromDot.from,
      core.num.nonzero.NonZero.get, alma.collab.ParticipantDot.dot, dot_exact,
      cursorBytes, cursorAnchorBytes, identityBytes, cursorDomain, List.append_assoc] <;> rfl

end Minerva.Verification.Helly.Alma.HashInputs

/-- info: 'Minerva.Verification.Helly.Alma.HashInputs.rank_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Helly.Alma.HashInputs.rank_exact

/-- info: 'Minerva.Verification.Helly.Alma.HashInputs.dot_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Helly.Alma.HashInputs.dot_exact

/-- info: 'Minerva.Verification.Helly.Alma.HashInputs.locus_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Helly.Alma.HashInputs.locus_exact

/-- info: 'Minerva.Verification.Helly.Alma.HashInputs.document_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Helly.Alma.HashInputs.document_exact

/-- info: 'Minerva.Verification.Helly.Alma.HashInputs.cursor_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Helly.Alma.HashInputs.cursor_exact
