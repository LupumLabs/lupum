import Issy.Certificate.Funs

/-! Exact acceptance and refusal for the extracted Boolean certificate decoder. -/

namespace Issy.Certificate

open Aeneas Aeneas.Std Result WP issy_certificate

def booleanByte (value : Bool) : U8 := if value then 1#u8 else 0#u8

@[local simp]
private theorem booleanByte_valid (value : Bool) :
    (booleanByte value).val = 0 ∨ (booleanByte value).val = 1 := by
  cases value <;> decide

private theorem boolean_eq (byte : U8) (offset : Usize) :
    certificate.boolean byte offset = ok
      (if byte = 0#u8 then .Ok false else if byte = 1#u8 then .Ok true
       else .Err ⟨.Boolean, offset⟩) := by
  have zero : (0#8#uscalar : U8) = 0#u8 := rfl
  have one : (1#8#uscalar : U8) = 1#u8 := rfl
  unfold certificate.boolean
  split <;> simp_all [certificate.DecodeError.new]

@[local step]
private theorem boolean_spec (byte : U8) (offset : Usize) :
    certificate.boolean byte offset ⦃ result =>
      match result with
      | .Ok value => byte = booleanByte value
      | .Err error => error = ⟨.Boolean, offset⟩ ∧ byte ≠ 0#u8 ∧ byte ≠ 1#u8 ⦄ := by
  rw [boolean_eq]
  split_ifs <;> simp_all [booleanByte]

/-- Framing preserves sender data; none of these fields asserts program meaning. -/
structure Framed (bytes : Slice U8) (candidate : certificate.Candidate) : Prop where
  bounded : bytes.length ≤ 266
  magic : (bytes.val[0]?, bytes.val[1]?, bytes.val[2]?, bytes.val[3]?, bytes.val[4]?) =
    (some 73#u8, some 83#u8, some 83#u8, some 89#u8, some 1#u8)
  arity : (bytes.val[5]?).map UScalar.val = some candidate.arity.val
  size : (bytes.val[6]?).map UScalar.val = some candidate.quotation.length
  quotation : candidate.quotation.val = bytes.val.slice 7 (7 + candidate.quotation.length)
  length : bytes.length = 11 + candidate.quotation.length
  ff : bytes.val[7 + candidate.quotation.length]? = some (booleanByte candidate.outcomes.ff)
  ft : bytes.val[8 + candidate.quotation.length]? = some (booleanByte candidate.outcomes.ft)
  tf : bytes.val[9 + candidate.quotation.length]? = some (booleanByte candidate.outcomes.tf)
  tt : bytes.val[10 + candidate.quotation.length]? = some (booleanByte candidate.outcomes.tt)

set_option maxHeartbeats 1000000 in
private theorem framing_spec (bytes : Slice U8) :
    certificate.decode bytes ⦃ result =>
      match result with
      | .Ok candidate => Framed bytes candidate
      | .Err _ => True ⦄ := by
  unfold certificate.decode
  by_cases oversized : bytes.len > certificate.MAX_BYTES
  · rw [if_pos oversized]
    simp [certificate.DecodeError.new]
  · rw [if_neg oversized]
    by_cases short : bytes.len < 7#usize
    · rw [if_pos short]
      simp [certificate.DecodeError.new]
    · rw [if_neg short]
      repeat' first | step | split
      all_goals simp_all [certificate.DecodeError.new]
      cases r <;> cases r1 <;> cases r2 <;> cases r3 <;>
        simp_all [certificate.MAX_BYTES, Nat.add_comm]
      constructor <;> simp (disch := scalar_tac) [*, Slice.length]
      all_goals first
        | scalar_tac
        | simpa only [← Nat.add_assoc] using r1_post
        | simpa only [← Nat.add_assoc] using r2_post
        | simpa only [← Nat.add_assoc] using r3_post

private def byteAt (bytes : Slice U8) (offset : Nat) : Nat :=
  ((bytes.val[offset]?).map UScalar.val).getD 0

private def firstNonBoolean (bytes : List Nat) (offset : Nat) : Option Nat :=
  match bytes with
  | [] => none
  | byte :: rest =>
      if byte = 0 ∨ byte = 1 then firstNonBoolean rest (offset + 1)
      else some offset

/-- The first violated wire invariant, independent of modeled execution. -/
def refusal (bytes : Slice U8) : Option (certificate.DecodeErrorKind × Nat) :=
  if 266 < bytes.length then some (.ByteLimit, 0)
  else if bytes.length < 7 then some (.Truncated, bytes.length)
  else if (byteAt bytes 0, byteAt bytes 1, byteAt bytes 2, byteAt bytes 3) ≠
      (73, 83, 83, 89) then some (.Magic, 0)
  else if byteAt bytes 4 ≠ 1 then some (.Version, 4)
  else
    let endOffset := 7 + byteAt bytes 6
    if bytes.length < endOffset + 4 then some (.Truncated, bytes.length)
    else if endOffset + 4 < bytes.length then some (.TrailingInput, endOffset + 4)
    else (firstNonBoolean [byteAt bytes endOffset, byteAt bytes (endOffset + 1),
      byteAt bytes (endOffset + 2), byteAt bytes (endOffset + 3)] endOffset).map (.Boolean, ·)

set_option maxHeartbeats 1000000 in
theorem refusal_spec (bytes : Slice U8) :
    certificate.decode bytes ⦃ result =>
      refusal bytes = match result with
      | .Ok _ => none
      | .Err error => some (error.kind, error.offset.val) ⦄ := by
  unfold certificate.decode
  by_cases oversized : bytes.len > certificate.MAX_BYTES
  · rw [if_pos oversized]
    have bound : 266 < bytes.length := by simpa [certificate.MAX_BYTES] using oversized
    simp [certificate.DecodeError.new, refusal, bound]
  · rw [if_neg oversized]
    by_cases short : bytes.len < 7#usize
    · rw [if_pos short]
      have bound : ¬266 < bytes.length := by simpa [certificate.MAX_BYTES] using oversized
      have small : bytes.length < 7 := by simpa using short
      simp [certificate.DecodeError.new, refusal, bound, small]
    · rw [if_neg short]
      have headerLength : 7 ≤ bytes.length := by simpa using short
      repeat' first | step | split
      all_goals simp_all [certificate.DecodeError.new]
      all_goals try cases r
      all_goals try cases r1
      all_goals try cases r2
      all_goals try cases r3
      all_goals try have packetLength : bytes.length = i10.val := by scalar_tac
      all_goals simp_all [certificate.MAX_BYTES]
      all_goals simp (disch := omega) [refusal, byteAt, firstNonBoolean, *, Slice.length]
      all_goals split_ifs <;> (try simp_all) <;> omega

/-- The generated decoder retains successful fields and reports the first framing violation. -/
theorem decode_spec (bytes : Slice U8) :
    certificate.decode bytes ⦃ result =>
      match result with
      | .Ok candidate => Framed bytes candidate
      | .Err error => refusal bytes = some (error.kind, error.offset.val) ⦄ := by
  obtain ⟨result, returned, framed⟩ := WP.spec_imp_exists (framing_spec bytes)
  have refused := refusal_spec bytes
  rw [returned] at refused ⊢
  cases result <;> simp_all only [WP.spec_ok]

theorem decode_total (bytes : Slice U8) :
    ∃ result, certificate.decode bytes = ok result := by
  obtain ⟨result, returned, _⟩ := WP.spec_imp_exists (decode_spec bytes)
  exact ⟨result, returned⟩

theorem decode_framed (bytes : Slice U8) (candidate : certificate.Candidate)
    (accepted : certificate.decode bytes = ok (.Ok candidate)) : Framed bytes candidate := by
  have framed := decode_spec bytes
  simpa only [accepted, WP.spec_ok] using framed

theorem decode_refused_iff (bytes : Slice U8) (error : certificate.DecodeError) :
    certificate.decode bytes = ok (.Err error) ↔
      refusal bytes = some (error.kind, error.offset.val) := by
  constructor
  · intro returned
    have classified := refusal_spec bytes
    simpa only [returned, WP.spec_ok] using classified
  · intro classified
    obtain ⟨result, returned, exactResult⟩ := WP.spec_imp_exists (refusal_spec bytes)
    rw [classified] at exactResult
    cases result with
    | Ok candidate => cases exactResult
    | Err actual =>
      cases error with | mk kind offset =>
        cases actual with | mk actualKind actualOffset =>
          simp only [Option.some.injEq, Prod.mk.injEq] at exactResult
          have sameOffset : offset = actualOffset := UScalar.val_eq_imp _ _ exactResult.2
          cases exactResult.1
          cases sameOffset
          exact returned

theorem refusal_unique (bytes : Slice U8) (left right : certificate.DecodeError)
    (hl : refusal bytes = some (left.kind, left.offset.val))
    (hr : refusal bytes = some (right.kind, right.offset.val)) : left = right := by
  have fields := Option.some.inj (hl.symm.trans hr)
  cases left with | mk leftKind leftOffset =>
    cases right with | mk rightKind rightOffset =>
      have kinds := congrArg Prod.fst fields
      have offsets := UScalar.val_eq_imp leftOffset rightOffset (congrArg Prod.snd fields)
      cases kinds
      cases offsets
      rfl

theorem decode_accepts_iff (bytes : Slice U8) :
    (∃ candidate, certificate.decode bytes = ok (.Ok candidate)) ↔ refusal bytes = none := by
  constructor
  · rintro ⟨candidate, returned⟩
    have classified := refusal_spec bytes
    simpa only [returned, WP.spec_ok] using classified
  · intro classified
    obtain ⟨result, returned, exactResult⟩ := WP.spec_imp_exists (refusal_spec bytes)
    rw [classified] at exactResult
    cases result with
    | Ok candidate => exact ⟨candidate, returned⟩
    | Err error => cases exactResult

private theorem booleanByte_injective (left right : Bool)
    (same : booleanByte left = booleanByte right) : left = right := by
  cases left <;> cases right <;> simp_all [booleanByte]

theorem framed_unique (bytes : Slice U8) (left right : certificate.Candidate)
    (hl : Framed bytes left) (hr : Framed bytes right) : left = right := by
  have arities := UScalar.val_eq_imp left.arity right.arity
    (Option.some.inj (hl.arity.symm.trans hr.arity))
  have sizes := Option.some.inj (hl.size.symm.trans hr.size)
  have quotations : left.quotation = right.quotation := by
    apply Subtype.ext
    rw [hl.quotation, hr.quotation, sizes]
  have ff := booleanByte_injective _ _
    (Option.some.inj (hl.ff.symm.trans (by simpa only [sizes] using hr.ff)))
  have ft := booleanByte_injective _ _
    (Option.some.inj (hl.ft.symm.trans (by simpa only [sizes] using hr.ft)))
  have tf := booleanByte_injective _ _
    (Option.some.inj (hl.tf.symm.trans (by simpa only [sizes] using hr.tf)))
  have tt := booleanByte_injective _ _
    (Option.some.inj (hl.tt.symm.trans (by simpa only [sizes] using hr.tt)))
  cases left with | mk la lq lo =>
    cases right with | mk ra rq ro =>
      cases lo
      cases ro
      simp_all

theorem framed_no_refusal (bytes : Slice U8) (candidate : certificate.Candidate)
    (framed : Framed bytes candidate) : refusal bytes = none := by
  rcases framed with ⟨bounded, magic, arity, size, quotation, length, ff, ft, tf, tt⟩
  simp only [Prod.mk.injEq] at magic
  rcases magic with ⟨m0, m1, m2, m3, version⟩
  have observed (index : Nat) (value : U8) (h : bytes.val[index]? = some value) :
      byteAt bytes index = value.val := by
    unfold byteAt
    rw [h]
    rfl
  have declared : byteAt bytes 6 = candidate.quotation.length := by
    simp only [byteAt, size, Option.getD_some]
  have a0 := observed 0 _ m0
  have a1 := observed 1 _ m1
  have a2 := observed 2 _ m2
  have a3 := observed 3 _ m3
  have a4 := observed 4 _ version
  have a7 := observed _ _ ff
  have a8 := observed _ _ ft
  have a9 := observed _ _ tf
  have a10 := observed _ _ tt
  have header : ¬bytes.length < 7 := by omega
  have o1 : 7 + candidate.quotation.length + 1 = 8 + candidate.quotation.length := by omega
  have o2 : 7 + candidate.quotation.length + 2 = 9 + candidate.quotation.length := by omega
  have o3 : 7 + candidate.quotation.length + 3 = 10 + candidate.quotation.length := by omega
  have whole : 7 + candidate.quotation.length + 4 = bytes.length := by omega
  simp [refusal, Nat.not_lt_of_ge bounded, header, a0, a1, a2, a3, a4, declared,
    whole, o1, o2, o3, firstNonBoolean, a7, a8, a9, a10]

theorem decode_framed_iff (bytes : Slice U8) (candidate : certificate.Candidate) :
    certificate.decode bytes = ok (.Ok candidate) ↔ Framed bytes candidate := by
  constructor
  · exact decode_framed bytes candidate
  · intro framed
    obtain ⟨actual, returned⟩ := (decode_accepts_iff bytes).mpr
      (framed_no_refusal bytes candidate framed)
    have same := framed_unique bytes actual candidate (decode_framed bytes actual returned) framed
    simpa only [same] using returned

end Issy.Certificate
/-- info: 'Issy.Certificate.booleanByte' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Certificate.booleanByte
/-- info: 'Issy.Certificate.Framed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Certificate.Framed
/-- info: 'Issy.Certificate.refusal' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Issy.Certificate.refusal
/-- info: 'Issy.Certificate.refusal_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Certificate.refusal_spec
/-- info: 'Issy.Certificate.decode_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Certificate.decode_spec
/-- info: 'Issy.Certificate.decode_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Certificate.decode_total
/-- info: 'Issy.Certificate.decode_framed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Certificate.decode_framed
/-- info: 'Issy.Certificate.decode_refused_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Certificate.decode_refused_iff
/-- info: 'Issy.Certificate.refusal_unique' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Issy.Certificate.refusal_unique
/-- info: 'Issy.Certificate.decode_accepts_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Certificate.decode_accepts_iff

/-- info: 'Issy.Certificate.framed_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Certificate.framed_unique

/-- info: 'Issy.Certificate.framed_no_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Certificate.framed_no_refusal

/-- info: 'Issy.Certificate.decode_framed_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Certificate.decode_framed_iff
