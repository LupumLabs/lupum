/- Fixed-width big-endian words shared by wire-format proofs. -/
import Aeneas

open Aeneas Aeneas.Std

namespace MinervaExtract.BigEndian

private theorem fromLEBytes_injective (width : Nat) (left right : List Byte)
    (sameLength : left.length = right.length)
    (leftWidth : 8 * left.length = width)
    (rightWidth : 8 * right.length = width)
    (equal : (BitVec.fromLEBytes left).cast leftWidth =
      (BitVec.fromLEBytes right).cast rightWidth) : left = right := by
  apply (List.eq_iff_forall_eq_getElem! left right).2
  refine ⟨sameLength, ?_⟩
  intro index indexWithin
  rw [Byte.eq_iff]
  intro bit bitWithin
  have selected := congrArg
    (fun value : BitVec width => value[8 * index + bit]!) equal
  have divEq : (8 * index + bit) / 8 = index := by omega
  have modEq : (8 * index + bit) % 8 = bit := by omega
  simpa only [BitVec.getElem!_cast, BitVec.fromLEBytes_getElem!, divEq, modEq,
    List.Inhabited_getElem_eq_getElem! left index indexWithin,
    List.Inhabited_getElem_eq_getElem! right index (by omega)] using selected

private theorem fromLEBytes_cons_toNat (byte : Byte) (rest : List Byte) :
    (BitVec.fromLEBytes (byte :: rest)).toNat =
      byte.toNat + 256 * (BitVec.fromLEBytes rest).toNat := by
  simp only [BitVec.fromLEBytes, BitVec.toNat_or, BitVec.toNat_setWidth,
    BitVec.toNat_shiftLeft]
  have byteBound : byte.toNat < 2 ^ 8 := byte.isLt
  have restBound : (BitVec.fromLEBytes rest).toNat <
      2 ^ (8 * rest.length) := (BitVec.fromLEBytes rest).isLt
  have byteCurrentBound : byte.toNat < 2 ^ (8 * (byte :: rest).length) :=
    byteBound.trans_le (Nat.pow_le_pow_right (by norm_num) (by simp))
  have restCurrentBound : (BitVec.fromLEBytes rest).toNat <
      2 ^ (8 * (byte :: rest).length) :=
    restBound.trans_le (Nat.pow_le_pow_right (by norm_num) (by simp))
  rw [Nat.mod_eq_of_lt byteCurrentBound,
    Nat.mod_eq_of_lt restCurrentBound]
  have shiftedBound :
      (BitVec.fromLEBytes rest).toNat * 2 ^ 8 <
        2 ^ (8 * (byte :: rest).length) := by
    simp only [List.length_cons]
    rw [show 8 * (rest.length + 1) = 8 * rest.length + 8 by omega,
      pow_add]
    nlinarith
  have shiftedBound' : (BitVec.fromLEBytes rest).toNat <<< 8 <
      2 ^ (8 * (byte :: rest).length) := by
    simpa only [Nat.shiftLeft_eq] using shiftedBound
  rw [Nat.mod_eq_of_lt shiftedBound']
  rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt byteBound]
  norm_num [Nat.shiftLeft_eq]
  omega

/-- The four scalar components of an equal decoded `u32` are equal. -/
theorem u32_from_be_components_injective
    (l0 l1 l2 l3 r0 r1 r2 r3 : Std.U8)
    (equal :
      core.num.U32.from_be_bytes (Array.make 4#usize [l0, l1, l2, l3]) =
        core.num.U32.from_be_bytes (Array.make 4#usize [r0, r1, r2, r3])) :
    l0 = r0 ∧ l1 = r1 ∧ l2 = r2 ∧ l3 = r3 := by
  have decoded := congrArg UScalar.bv equal
  have bytes : [l3.bv, l2.bv, l1.bv, l0.bv] =
      [r3.bv, r2.bv, r1.bv, r0.bv] := by
    apply fromLEBytes_injective 32 <;> try rfl
    change (BitVec.fromLEBytes [l3.bv, l2.bv, l1.bv, l0.bv]).cast (by simp) =
      (BitVec.fromLEBytes [r3.bv, r2.bv, r1.bv, r0.bv]).cast (by simp) at decoded
    exact decoded
  simp only [List.cons.injEq] at bytes
  exact ⟨U8.bv_eq_imp_eq _ _ bytes.2.2.2.1,
    U8.bv_eq_imp_eq _ _ bytes.2.2.1,
    U8.bv_eq_imp_eq _ _ bytes.2.1,
    U8.bv_eq_imp_eq _ _ bytes.1⟩

/-- The eight scalar components of an equal decoded `u64` are equal. -/
theorem u64_from_be_components_injective
    (l0 l1 l2 l3 l4 l5 l6 l7 r0 r1 r2 r3 r4 r5 r6 r7 : Std.U8)
    (equal : core.num.U64.from_be_bytes
        (Array.make 8#usize [l0, l1, l2, l3, l4, l5, l6, l7]) =
      core.num.U64.from_be_bytes
        (Array.make 8#usize [r0, r1, r2, r3, r4, r5, r6, r7])) :
    l0 = r0 ∧ l1 = r1 ∧ l2 = r2 ∧ l3 = r3 ∧
      l4 = r4 ∧ l5 = r5 ∧ l6 = r6 ∧ l7 = r7 := by
  have decoded := congrArg UScalar.bv equal
  have bytes : [l7.bv, l6.bv, l5.bv, l4.bv, l3.bv, l2.bv, l1.bv, l0.bv] =
      [r7.bv, r6.bv, r5.bv, r4.bv, r3.bv, r2.bv, r1.bv, r0.bv] := by
    apply fromLEBytes_injective 64 <;> try rfl
    change (BitVec.fromLEBytes
        [l7.bv, l6.bv, l5.bv, l4.bv, l3.bv, l2.bv, l1.bv, l0.bv]).cast (by simp) =
      (BitVec.fromLEBytes
        [r7.bv, r6.bv, r5.bv, r4.bv, r3.bv, r2.bv, r1.bv, r0.bv]).cast (by simp) at decoded
    exact decoded
  simp only [List.cons.injEq] at bytes
  exact ⟨U8.bv_eq_imp_eq _ _ bytes.2.2.2.2.2.2.2.1,
    U8.bv_eq_imp_eq _ _ bytes.2.2.2.2.2.2.1,
    U8.bv_eq_imp_eq _ _ bytes.2.2.2.2.2.1,
    U8.bv_eq_imp_eq _ _ bytes.2.2.2.2.1,
    U8.bv_eq_imp_eq _ _ bytes.2.2.2.1,
    U8.bv_eq_imp_eq _ _ bytes.2.2.1,
    U8.bv_eq_imp_eq _ _ bytes.2.1,
    U8.bv_eq_imp_eq _ _ bytes.1⟩

/-- A four-byte array is determined by its indexed components. -/
theorem array_four_rebuild (bytes : Array Std.U8 4#usize) :
    bytes.val = [bytes.val[0]!, bytes.val[1]!, bytes.val[2]!, bytes.val[3]!] := by
  apply (List.eq_iff_forall_eq_getElem! _ _).2
  constructor
  · simp
  · intro index within
    have length : bytes.val.length = 4 := by simp
    rw [length] at within
    have cases : index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 := by omega
    rcases cases with rfl | rfl | rfl | rfl <;> simp

/-- An eight-byte array is determined by its indexed components. -/
theorem array_eight_rebuild (bytes : Array Std.U8 8#usize) :
    bytes.val = [bytes.val[0]!, bytes.val[1]!, bytes.val[2]!, bytes.val[3]!,
      bytes.val[4]!, bytes.val[5]!, bytes.val[6]!, bytes.val[7]!] := by
  apply (List.eq_iff_forall_eq_getElem! _ _).2
  constructor
  · simp
  · intro index within
    have length : bytes.val.length = 8 := by simp
    rw [length] at within
    have cases : index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 ∨
        index = 4 ∨ index = 5 ∨ index = 6 ∨ index = 7 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- Fixed-width big-endian `u32` decoding is injective. -/
theorem u32_from_be_injective (left right : Array Std.U8 4#usize)
    (equal : core.num.U32.from_be_bytes left =
      core.num.U32.from_be_bytes right) : left = right := by
  have leftRebuilt :
      Array.make 4#usize [left.val[0]!, left.val[1]!, left.val[2]!,
        left.val[3]!] = left := by
    apply Subtype.ext
    exact (array_four_rebuild left).symm
  have rightRebuilt :
      Array.make 4#usize [right.val[0]!, right.val[1]!, right.val[2]!,
        right.val[3]!] = right := by
    apply Subtype.ext
    exact (array_four_rebuild right).symm
  have components := u32_from_be_components_injective
    left.val[0]! left.val[1]! left.val[2]! left.val[3]!
    right.val[0]! right.val[1]! right.val[2]! right.val[3]! (by
      rw [leftRebuilt, rightRebuilt]
      exact equal)
  apply Subtype.ext
  rw [array_four_rebuild left, array_four_rebuild right, components.1,
    components.2.1, components.2.2.1, components.2.2.2]

/-- Fixed-width big-endian `u64` decoding is injective. -/
theorem u64_from_be_injective (left right : Array Std.U8 8#usize)
    (equal : core.num.U64.from_be_bytes left =
      core.num.U64.from_be_bytes right) : left = right := by
  have leftRebuilt : Array.make 8#usize
      [left.val[0]!, left.val[1]!, left.val[2]!, left.val[3]!,
        left.val[4]!, left.val[5]!, left.val[6]!, left.val[7]!] = left := by
    apply Subtype.ext
    exact (array_eight_rebuild left).symm
  have rightRebuilt : Array.make 8#usize
      [right.val[0]!, right.val[1]!, right.val[2]!, right.val[3]!,
        right.val[4]!, right.val[5]!, right.val[6]!, right.val[7]!] = right := by
    apply Subtype.ext
    exact (array_eight_rebuild right).symm
  have components := u64_from_be_components_injective
    left.val[0]! left.val[1]! left.val[2]! left.val[3]!
    left.val[4]! left.val[5]! left.val[6]! left.val[7]!
    right.val[0]! right.val[1]! right.val[2]! right.val[3]!
    right.val[4]! right.val[5]! right.val[6]! right.val[7]! (by
      rw [leftRebuilt, rightRebuilt]
      exact equal)
  apply Subtype.ext
  rw [array_eight_rebuild left, array_eight_rebuild right, components.1,
    components.2.1, components.2.2.1, components.2.2.2.1,
    components.2.2.2.2.1, components.2.2.2.2.2.1,
    components.2.2.2.2.2.2.1, components.2.2.2.2.2.2.2]

private theorem from_be_bytes_to_be_bytes {width : Nat} (value : BitVec width)
    (multiple : width % 8 = 0) :
    (BitVec.fromBEBytes value.toBEBytes).cast (by
      simp only [BitVec.toBEBytes_length]
      omega) = value := by
  rw [BitVec.eq_iff]
  intro index within
  simp only [BitVec.getElem!_cast]
  unfold BitVec.fromBEBytes BitVec.toBEBytes
  simp only [BitVec.getElem!_cast, List.reverse_reverse,
    BitVec.fromLEBytes_getElem!]
  rw [BitVec.toLEBytes_getElem!_testBit value (index / 8) (index % 8)
    (Nat.mod_lt _ (by omega))]
  congr 1
  omega

private theorem from_be_bytes_of_eq {width : Nat} (value : BitVec width)
    (bytes : List Byte) (equal : bytes = value.toBEBytes)
    (size : 8 * bytes.length = width) :
    (BitVec.fromBEBytes bytes).cast size = value := by
  subst bytes
  exact from_be_bytes_to_be_bytes value (by
    simp only [BitVec.toBEBytes_length] at size
    omega)

/-- Encoding then decoding a `u32` preserves the scalar. -/
theorem u32_from_to_be (value : Std.U32) :
    core.num.U32.from_be_bytes (core.num.U32.to_be_bytes value) = value := by
  apply U32.bv_eq_imp_eq
  have mapBytes :
      (value.bv.toBEBytes.map (@UScalar.mk .U8)).map U8.bv =
        value.bv.toBEBytes := by
    rw [List.map_map, U8.bv_UScalar_mk]
    simp
  apply from_be_bytes_of_eq value.bv
    ((core.num.U32.to_be_bytes value).val.map U8.bv)
  · exact mapBytes
  · simp

/-- Encoding then decoding a `u64` preserves the scalar. -/
theorem u64_from_to_be (value : Std.U64) :
    core.num.U64.from_be_bytes (core.num.U64.to_be_bytes value) = value := by
  apply U64.bv_eq_imp_eq
  have mapBytes :
      (value.bv.toBEBytes.map (@UScalar.mk .U8)).map U8.bv =
        value.bv.toBEBytes := by
    rw [List.map_map, U8.bv_UScalar_mk]
    simp
  apply from_be_bytes_of_eq value.bv
    ((core.num.U64.to_be_bytes value).val.map U8.bv)
  · exact mapBytes
  · simp

/-- Decoding then encoding preserves every four-byte input. -/
theorem u32_to_from_be (bytes : Array Std.U8 4#usize) :
    core.num.U32.to_be_bytes (core.num.U32.from_be_bytes bytes) = bytes := by
  apply u32_from_be_injective
  rw [u32_from_to_be]

/-- Decoding then encoding preserves every eight-byte input. -/
theorem u64_to_from_be (bytes : Array Std.U8 8#usize) :
    core.num.U64.to_be_bytes (core.num.U64.from_be_bytes bytes) = bytes := by
  apply u64_from_be_injective
  rw [u64_from_to_be]

/-- Numeric interpretation of a four-byte big-endian word. -/
theorem u32_from_be_val (b0 b1 b2 b3 : Std.U8) :
    (core.num.U32.from_be_bytes
      (Array.make 4#usize [b0, b1, b2, b3])).val =
        b0.val * 16777216 + b1.val * 65536 + b2.val * 256 + b3.val := by
  simp only [core.num.U32.from_be_bytes, Array.make, List.map_cons,
    List.map_nil, BitVec.fromBEBytes]
  change (BitVec.fromLEBytes [b3.bv, b2.bv, b1.bv, b0.bv]).toNat = _
  rw [fromLEBytes_cons_toNat, fromLEBytes_cons_toNat,
    fromLEBytes_cons_toNat, fromLEBytes_cons_toNat]
  simp only [BitVec.fromLEBytes, BitVec.toNat_ofNat, U8.bv_toNat]
  norm_num
  ring

/-- Numeric interpretation of an eight-byte big-endian word. -/
theorem u64_from_be_val (b0 b1 b2 b3 b4 b5 b6 b7 : Std.U8) :
    (core.num.U64.from_be_bytes
      (Array.make 8#usize [b0, b1, b2, b3, b4, b5, b6, b7])).val =
        b0.val * 72057594037927936 + b1.val * 281474976710656 +
          b2.val * 1099511627776 + b3.val * 4294967296 +
          b4.val * 16777216 + b5.val * 65536 + b6.val * 256 + b7.val := by
  simp only [core.num.U64.from_be_bytes, Array.make, List.map_cons,
    List.map_nil, BitVec.fromBEBytes]
  change (BitVec.fromLEBytes
    [b7.bv, b6.bv, b5.bv, b4.bv, b3.bv, b2.bv, b1.bv, b0.bv]).toNat = _
  rw [fromLEBytes_cons_toNat, fromLEBytes_cons_toNat,
    fromLEBytes_cons_toNat, fromLEBytes_cons_toNat,
    fromLEBytes_cons_toNat, fromLEBytes_cons_toNat,
    fromLEBytes_cons_toNat, fromLEBytes_cons_toNat]
  simp only [BitVec.fromLEBytes, BitVec.toNat_ofNat, U8.bv_toNat]
  norm_num
  ring

end MinervaExtract.BigEndian

/-! The fixed-width word laws use only the standard extensionality footprint. -/

/-- info: 'MinervaExtract.BigEndian.u32_from_be_components_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MinervaExtract.BigEndian.u32_from_be_components_injective

/-- info: 'MinervaExtract.BigEndian.u64_from_be_components_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MinervaExtract.BigEndian.u64_from_be_components_injective

/-- info: 'MinervaExtract.BigEndian.array_four_rebuild' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MinervaExtract.BigEndian.array_four_rebuild

/-- info: 'MinervaExtract.BigEndian.array_eight_rebuild' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MinervaExtract.BigEndian.array_eight_rebuild

/-- info: 'MinervaExtract.BigEndian.u32_from_be_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MinervaExtract.BigEndian.u32_from_be_injective

/-- info: 'MinervaExtract.BigEndian.u64_from_be_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MinervaExtract.BigEndian.u64_from_be_injective

/-- info: 'MinervaExtract.BigEndian.u32_from_to_be' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MinervaExtract.BigEndian.u32_from_to_be

/-- info: 'MinervaExtract.BigEndian.u64_from_to_be' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MinervaExtract.BigEndian.u64_from_to_be

/-- info: 'MinervaExtract.BigEndian.u32_to_from_be' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MinervaExtract.BigEndian.u32_to_from_be

/-- info: 'MinervaExtract.BigEndian.u64_to_from_be' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MinervaExtract.BigEndian.u64_to_from_be

/-- info: 'MinervaExtract.BigEndian.u32_from_be_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MinervaExtract.BigEndian.u32_from_be_val

/-- info: 'MinervaExtract.BigEndian.u64_from_be_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MinervaExtract.BigEndian.u64_from_be_val
