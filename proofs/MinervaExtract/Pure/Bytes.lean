/- Exact byte observations for the generated have-set decoder. -/
import Pure.Proofs
import WireWords

open Aeneas Aeneas.Std Result

namespace pure

/-- Four source bytes beginning at `offset`. -/
def u32BytesAt (bytes : Slice Std.U8) (offset : Std.Usize) :
    Array Std.U8 4#usize :=
  Array.make 4#usize [bytes.val[offset.val]!, bytes.val[offset.val + 1]!,
    bytes.val[offset.val + 2]!, bytes.val[offset.val + 3]!]

/-- Eight source bytes beginning at `offset`. -/
def u64BytesAt (bytes : Slice Std.U8) (offset : Std.Usize) :
    Array Std.U8 8#usize :=
  Array.make 8#usize [bytes.val[offset.val]!, bytes.val[offset.val + 1]!,
    bytes.val[offset.val + 2]!, bytes.val[offset.val + 3]!,
    bytes.val[offset.val + 4]!, bytes.val[offset.val + 5]!,
    bytes.val[offset.val + 6]!, bytes.val[offset.val + 7]!]

/-- The four-byte array is the corresponding source window. -/
theorem u32BytesAt_val (bytes : Slice Std.U8) (offset : Std.Usize)
    (within : offset.val + 4 ≤ bytes.length) :
    (u32BytesAt bytes offset).val = (bytes.val.drop offset.val).take 4 := by
  change [bytes.val[offset.val]!, bytes.val[offset.val + 1]!,
    bytes.val[offset.val + 2]!, bytes.val[offset.val + 3]!] = _
  apply (List.eq_iff_forall_eq_getElem! _ _).2
  constructor
  · simp [Slice.length] at within ⊢
    omega
  · intro index indexWithin
    have cases : index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 := by
      simp at indexWithin
      omega
    rcases cases with rfl | rfl | rfl | rfl <;>
      simp [List.getElem!_eq_getElem?_getD, Slice.length] at within ⊢

/-- The eight-byte array is the corresponding source window. -/
theorem u64BytesAt_val (bytes : Slice Std.U8) (offset : Std.Usize)
    (within : offset.val + 8 ≤ bytes.length) :
    (u64BytesAt bytes offset).val = (bytes.val.drop offset.val).take 8 := by
  change [bytes.val[offset.val]!, bytes.val[offset.val + 1]!,
    bytes.val[offset.val + 2]!, bytes.val[offset.val + 3]!,
    bytes.val[offset.val + 4]!, bytes.val[offset.val + 5]!,
    bytes.val[offset.val + 6]!, bytes.val[offset.val + 7]!] = _
  apply (List.eq_iff_forall_eq_getElem! _ _).2
  constructor
  · simp [Slice.length] at within ⊢
    omega
  · intro index indexWithin
    have cases : index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 ∨
        index = 4 ∨ index = 5 ∨ index = 6 ∨ index = 7 := by
      simp at indexWithin
      omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [List.getElem!_eq_getElem?_getD, Slice.length] at within ⊢

/-- Extending a prefix by four bytes appends the modeled source window. -/
theorem take_add_u32BytesAt (bytes : Slice Std.U8) (offset : Std.Usize)
    (within : offset.val + 4 ≤ bytes.length) :
    bytes.val.take (offset.val + 4) =
      bytes.val.take offset.val ++ (u32BytesAt bytes offset).val := by
  rw [List.take_add, u32BytesAt_val bytes offset within]

/-- Extending a prefix by eight bytes appends the modeled source window. -/
theorem take_add_u64BytesAt (bytes : Slice Std.U8) (offset : Std.Usize)
    (within : offset.val + 8 ≤ bytes.length) :
    bytes.val.take (offset.val + 8) =
      bytes.val.take offset.val ++ (u64BytesAt bytes offset).val := by
  rw [List.take_add, u64BytesAt_val bytes offset within]

/-- A canonical four-byte prefix of the remaining input is its modeled
    source window. -/
theorem u32BytesAt_of_drop (bytes : Slice Std.U8) (offset : Std.Usize)
    (word : Std.U32) (suffix : List Std.U8)
    (within : offset.val + 4 ≤ bytes.length)
    (remaining : bytes.val.drop offset.val =
      (core.num.U32.to_be_bytes word).val ++ suffix) :
    core.num.U32.to_be_bytes word = u32BytesAt bytes offset := by
  apply Subtype.ext
  rw [u32BytesAt_val bytes offset within, remaining]
  simp

/-- A canonical eight-byte prefix of the remaining input is its modeled
    source window. -/
theorem u64BytesAt_of_drop (bytes : Slice Std.U8) (offset : Std.Usize)
    (word : Std.U64) (suffix : List Std.U8)
    (within : offset.val + 8 ≤ bytes.length)
    (remaining : bytes.val.drop offset.val =
      (core.num.U64.to_be_bytes word).val ++ suffix) :
    core.num.U64.to_be_bytes word = u64BytesAt bytes offset := by
  apply Subtype.ext
  rw [u64BytesAt_val bytes offset within, remaining]
  simp

set_option maxRecDepth 8192 in
/-- The generated `u32` reader returns the word denoted by its four bytes. -/
theorem be_u32_value (bytes : Slice Std.U8) (offset : Std.Usize)
    (within : offset.val + 4 ≤ bytes.length) :
    be_u32 bytes offset ⦃ value =>
      value = core.num.U32.from_be_bytes (u32BytesAt bytes offset) ⦄ := by
  have withinVal : offset.val + 4 ≤ bytes.val.length := by
    simpa [Slice.length] using within
  unfold be_u32 u32BytesAt
  step*
  apply UScalar.eq_of_val_eq
  rw [MinervaExtract.BigEndian.u32_from_be_val]
  rw [← List.Inhabited_getElem_eq_getElem! bytes.val offset.val (by omega),
    ← List.Inhabited_getElem_eq_getElem! bytes.val (offset.val + 1) (by omega),
    ← List.Inhabited_getElem_eq_getElem! bytes.val (offset.val + 2) (by omega),
    ← List.Inhabited_getElem_eq_getElem! bytes.val (offset.val + 3) (by omega)]
  scalar_tac

set_option maxRecDepth 8192 in
/-- The generated `u64` reader returns the word denoted by its eight bytes. -/
theorem be_u64_value (bytes : Slice Std.U8) (offset : Std.Usize)
    (within : offset.val + 8 ≤ bytes.length) :
    be_u64 bytes offset ⦃ value =>
      value = core.num.U64.from_be_bytes (u64BytesAt bytes offset) ⦄ := by
  have withinVal : offset.val + 8 ≤ bytes.val.length := by
    simpa [Slice.length] using within
  unfold be_u64 u64BytesAt
  step*
  apply UScalar.eq_of_val_eq
  rw [MinervaExtract.BigEndian.u64_from_be_val]
  rw [← List.Inhabited_getElem_eq_getElem! bytes.val offset.val (by omega),
    ← List.Inhabited_getElem_eq_getElem! bytes.val (offset.val + 1) (by omega),
    ← List.Inhabited_getElem_eq_getElem! bytes.val (offset.val + 2) (by omega),
    ← List.Inhabited_getElem_eq_getElem! bytes.val (offset.val + 3) (by omega),
    ← List.Inhabited_getElem_eq_getElem! bytes.val (offset.val + 4) (by omega),
    ← List.Inhabited_getElem_eq_getElem! bytes.val (offset.val + 5) (by omega),
    ← List.Inhabited_getElem_eq_getElem! bytes.val (offset.val + 6) (by omega),
    ← List.Inhabited_getElem_eq_getElem! bytes.val (offset.val + 7) (by omega)]
  scalar_tac

/-- The four bytes accepted by the generated reader are the canonical
    big-endian spelling of its result. -/
theorem be_u32_bytes (bytes : Slice Std.U8) (offset : Std.Usize)
    (within : offset.val + 4 ≤ bytes.length) :
    be_u32 bytes offset ⦃ value =>
      core.num.U32.to_be_bytes value = u32BytesAt bytes offset ⦄ := by
  step with be_u32_value
  rw [value_post, MinervaExtract.BigEndian.u32_to_from_be]

/-- The eight bytes accepted by the generated reader are the canonical
    big-endian spelling of its result. -/
theorem be_u64_bytes (bytes : Slice Std.U8) (offset : Std.Usize)
    (within : offset.val + 8 ≤ bytes.length) :
    be_u64 bytes offset ⦃ value =>
      core.num.U64.to_be_bytes value = u64BytesAt bytes offset ⦄ := by
  step with be_u64_value
  rw [value_post, MinervaExtract.BigEndian.u64_to_from_be]

/-- A canonical four-byte source window decodes to its originating word. -/
theorem be_u32_of_bytes (bytes : Slice Std.U8) (offset : Std.Usize)
    (word : Std.U32) (within : offset.val + 4 ≤ bytes.length)
    (spelling : core.num.U32.to_be_bytes word = u32BytesAt bytes offset) :
    be_u32 bytes offset ⦃ value => value = word ⦄ := by
  step with (be_u32_value bytes offset within)
  rw [value_post, ← spelling, MinervaExtract.BigEndian.u32_from_to_be]

/-- A canonical eight-byte source window decodes to its originating word. -/
theorem be_u64_of_bytes (bytes : Slice Std.U8) (offset : Std.Usize)
    (word : Std.U64) (within : offset.val + 8 ≤ bytes.length)
    (spelling : core.num.U64.to_be_bytes word = u64BytesAt bytes offset) :
    be_u64 bytes offset ⦃ value => value = word ⦄ := by
  step with (be_u64_value bytes offset within)
  rw [value_post, ← spelling, MinervaExtract.BigEndian.u64_from_to_be]

end pure

/-! The fixed-width byte observations reach no generated external. -/

/-- info: 'pure.u32BytesAt_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.u32BytesAt_val

/-- info: 'pure.u64BytesAt_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.u64BytesAt_val

/-- info: 'pure.take_add_u32BytesAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.take_add_u32BytesAt

/-- info: 'pure.take_add_u64BytesAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.take_add_u64BytesAt

/-- info: 'pure.u32BytesAt_of_drop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.u32BytesAt_of_drop

/-- info: 'pure.u64BytesAt_of_drop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.u64BytesAt_of_drop

/-- info: 'pure.be_u32_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.be_u32_value

/-- info: 'pure.be_u64_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.be_u64_value

/-- info: 'pure.be_u32_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.be_u32_bytes

/-- info: 'pure.be_u64_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.be_u64_bytes

/-- info: 'pure.be_u32_of_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.be_u32_of_bytes

/-- info: 'pure.be_u64_of_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.be_u64_of_bytes
