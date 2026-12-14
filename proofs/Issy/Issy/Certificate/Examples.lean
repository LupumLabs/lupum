import Issy.Certificate.Replay

namespace Issy.Certificate

open Aeneas Aeneas.Std Result issy_certificate

/-- A concrete transport fixture, independent of any external prover run. -/
def canonicalPacket : Slice U8 :=
  ⟨[73#u8, 83#u8, 83#u8, 89#u8, 1#u8, 2#u8, 20#u8,
    40#u8, 112#u8, 97#u8, 114#u8, 97#u8, 109#u8, 32#u8,
    40#u8, 102#u8, 115#u8, 117#u8, 99#u8, 32#u8, 102#u8, 122#u8, 101#u8,
    114#u8, 111#u8, 41#u8, 41#u8, 0#u8, 1#u8, 0#u8, 1#u8],
    by change 31 ≤ Usize.max; scalar_tac⟩

def canonicalCandidate : certificate.Candidate :=
  ⟨2#usize, alloc.vec.Vec.deref Issy.Subject.bytes, ⟨false, true, false, true⟩⟩

private theorem add_eq (left right result : Usize)
    (sum : left.val + right.val = result.val) : left + right = ok result := by
  obtain ⟨value, returned, exactValue⟩ := WP.spec_imp_exists
    (Usize.add_spec (x := left) (y := right) (by scalar_tac))
  have same : value = result := by scalar_tac
  simpa only [same] using returned

theorem canonical_decoded :
    certificate.decode canonicalPacket = ok (.Ok canonicalCandidate) := by
  have cast20 : UScalar.cast .Usize 20#u8 = 20#usize := by scalar_tac
  have cast2 : UScalar.cast .Usize 2#u8 = 2#usize := by scalar_tac
  have end27 := add_eq 7#usize 20#usize 27#usize (by decide)
  have size31 := add_eq 27#usize 4#usize 31#usize (by decide)
  have next28 := add_eq 27#usize 1#usize 28#usize (by decide)
  have next29 := add_eq 27#usize 2#usize 29#usize (by decide)
  have next30 := add_eq 27#usize 3#usize 30#usize (by decide)
  have falsity (offset : Usize) : certificate.boolean 0#u8 offset = ok (.Ok false) := by rfl
  have truth (offset : Usize) : certificate.boolean 1#u8 offset = ok (.Ok true) := by rfl
  simp [certificate.decode, certificate.MAX_BYTES, canonicalPacket, Slice.index_usize]
  rw [cast20]
  simp only [lift, bind_tc_ok, end27, size31]
  simp
  rw [falsity]
  simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, next28]
  simp
  rw [truth]
  simp only [bind_tc_ok, next29]
  simp
  rw [falsity]
  simp only [bind_tc_ok, next30]
  simp
  rw [truth]
  simp only [bind_tc_ok, cast2]
  simp (disch := scalar_tac) [core.slice.index.SliceIndexRangeUsizeSlice.index,
    canonicalCandidate, Issy.Subject.bytes, List.slice]
  rfl

theorem canonical_accepted : validate canonicalPacket = ok (.Ok canonicalCandidate) :=
  (validate_accepts _ _).mpr ⟨canonical_decoded, Issy.Replay.canonical_accepted⟩

theorem canonical_replayed : replay canonicalPacket =
    ok (.Ok ⟨canonicalCandidate, ofAccepted _ _ canonical_accepted⟩) :=
  replay_return _ _ canonical_accepted

end Issy.Certificate

/-- info: 'Issy.Certificate.canonicalPacket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Certificate.canonicalPacket
/-- info: 'Issy.Certificate.canonicalCandidate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Certificate.canonicalCandidate
/-- info: 'Issy.Certificate.canonical_decoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Certificate.canonical_decoded
/-- info: 'Issy.Certificate.canonical_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Certificate.canonical_accepted
/-- info: 'Issy.Certificate.canonical_replayed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Certificate.canonical_replayed
