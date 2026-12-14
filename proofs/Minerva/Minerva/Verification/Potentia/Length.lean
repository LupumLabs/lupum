import Minerva.Verification.Potentia.Admission

/-! Complete preflight of word substitution against actual generated functions. -/
namespace Minerva.Verification.Potentia
open Aeneas Aeneas.Std Result ControlFlow WP potentia word_substitution

/-- Every occurrence names an available source generator. -/
def WordValid (A : Std.Usize) (input : List Std.Usize) : Prop :=
  ∀ arrow ∈ input, arrow.val < A.val

/-- Declared image length, with zero used only outside the source alphabet. -/
def weight {A IMAGE : Std.Usize} (s : WordSubstitution A IMAGE) (arrow : Std.Usize) : Nat :=
  if bound : arrow.val < A.val then (s.lengths.val[arrow.val]'(by simpa using bound)).val else 0

/-- Full occurrence-weighted output size; repeated generators count repeatedly. -/
def expandedLength {A IMAGE : Std.Usize} (s : WordSubstitution A IMAGE)
    (input : List Std.Usize) : Nat := (input.map (weight s)).sum

/-- Output lengths add across concatenation, including empty images. -/
theorem expandedLength_append {A IMAGE : Std.Usize} (s : WordSubstitution A IMAGE)
    (left right : List Std.Usize) :
    expandedLength s (left ++ right) = expandedLength s left + expandedLength s right := by
  simp [expandedLength]

private theorem length_loop_complete {A IMAGE : Std.Usize}
    (s : WordSubstitution A IMAGE) (input : Slice Std.Usize)
    (valid : WordValid A input.val) (length position : Std.Usize)
    (fits : length.val + expandedLength s (input.val.drop position.val) ≤ Std.Usize.max) :
    ∃ output, WordSubstitution.expanded_len_loop s input length position = ok (.Ok output) ∧
      output.val = length.val + expandedLength s (input.val.drop position.val) := by
  rw [WordSubstitution.expanded_len_loop, loop.eq_1]
  simp only [WordSubstitution.expanded_len_loop.body]
  by_cases before : position < Slice.len input
  · have bound : position.val < input.val.length := by simpa using before
    obtain ⟨arrow, indexed, rfl⟩ := spec_imp_exists (Slice.index_usize_spec input position bound)
    have arrowBound := valid _ (List.getElem_mem bound)
    have lengthBound : (input.val[position.val]).val < s.lengths.val.length := by simpa using arrowBound
    have inRange : ¬ input.val[position.val] ≥ A := by scalar_tac
    obtain ⟨amount, lookup, rfl⟩ := spec_imp_exists
      (Array.index_usize_spec s.lengths input.val[position.val] (by simpa using arrowBound))
    have suffix : expandedLength s (input.val.drop position.val) =
        (s.lengths.val[(input.val[position.val]).val]'(by simpa using arrowBound)).val +
          expandedLength s (input.val.drop (position.val + 1)) := by
      rw [List.drop_eq_getElem_cons bound]
      simp only [expandedLength, List.map_cons, List.sum_cons, weight, dif_pos arrowBound]
    obtain ⟨added, addRun, addValue⟩ := spec_imp_exists
      (Std.Usize.add_spec (x := length)
        (y := s.lengths.val[(input.val[position.val]).val]) (by scalar_tac))
    have checked : Std.Usize.checked_add length s.lengths.val[(input.val[position.val]).val] =
        some added := by
      simp [Std.Usize.checked_add, core.num.checked_add_UScalar, addRun, Option.ofResult]
    obtain ⟨next, increment, nextValue⟩ := spec_imp_exists
      (Std.Usize.add_spec (x := position) (y := 1#usize) (by have := input.property; scalar_tac))
    have nextVal : next.val = position.val + 1 := by simpa using nextValue
    obtain ⟨output, returned, outputValue⟩ := length_loop_complete s input valid added next (by
      rw [nextVal]
      scalar_tac)
    refine ⟨output, ?_, ?_⟩
    · simp only [if_pos before, indexed, bind_tc_ok, if_neg inRange, lookup,
        checked, lift, increment]
      exact returned
    · rw [nextVal] at outputValue
      scalar_tac
  · have after : input.val.length ≤ position.val := by simpa using before
    refine ⟨length, ?_, ?_⟩
    · simp [before]
    · simp [List.drop_of_length_le after, expandedLength]
termination_by input.val.length - position.val
decreasing_by scalar_tac

/-- A valid word with a representable full length completes the actual preflight.
No image-incidence or image-capacity hypothesis is needed to compute its size. -/
theorem expanded_len_complete {A IMAGE : Std.Usize}
    (s : WordSubstitution A IMAGE) (input : Slice Std.Usize)
    (valid : WordValid A input.val) (fits : expandedLength s input.val ≤ Std.Usize.max) :
    ∃ output, WordSubstitution.expanded_len s input = ok (.Ok output) ∧
      output.val = expandedLength s input.val := by
  simpa [WordSubstitution.expanded_len] using length_loop_complete s input valid
    0#usize 0#usize (by simpa using fits)

private theorem length_loop_success {A IMAGE : Std.Usize}
    (s : WordSubstitution A IMAGE) (input : Slice Std.Usize)
    (length position output : Std.Usize)
    (returned : WordSubstitution.expanded_len_loop s input length position = ok (.Ok output)) :
    WordValid A (input.val.drop position.val) ∧
      output.val = length.val + expandedLength s (input.val.drop position.val) := by
  rw [WordSubstitution.expanded_len_loop, loop.eq_1] at returned
  simp only [WordSubstitution.expanded_len_loop.body] at returned
  by_cases before : position < Slice.len input
  · have bound : position.val < input.val.length := by simpa using before
    obtain ⟨arrow, indexed, rfl⟩ := spec_imp_exists (Slice.index_usize_spec input position bound)
    simp only [if_pos before, indexed, bind_tc_ok] at returned
    by_cases bad : input.val[position.val] ≥ A
    · simp [bad] at returned
    · have arrowBound : (input.val[position.val]).val < A.val := by scalar_tac
      have lengthBound : (input.val[position.val]).val < s.lengths.val.length := by simpa using arrowBound
      obtain ⟨amount, lookup, rfl⟩ := spec_imp_exists
        (Array.index_usize_spec s.lengths input.val[position.val] lengthBound)
      simp only [if_neg bad, lookup, bind_tc_ok, lift] at returned
      cases checked : Std.Usize.checked_add length s.lengths.val[(input.val[position.val]).val] with
      | none => simp [checked] at returned
      | some added =>
        have addSpec := Std.Usize.checked_add_bv_spec length s.lengths.val[(input.val[position.val]).val]
        rw [checked] at addSpec
        obtain ⟨next, increment, nextValue⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := position) (y := 1#usize) (by have := input.property; scalar_tac))
        have nextVal : next.val = position.val + 1 := by simpa using nextValue
        simp only [checked, increment, bind_tc_ok] at returned
        have tail := length_loop_success s input added next output returned
        rw [nextVal] at tail
        rw [List.drop_eq_getElem_cons bound]
        constructor
        · intro item member
          rcases List.mem_cons.mp member with same | rest
          · subst item; exact arrowBound
          · exact tail.1 item rest
        · simp only [expandedLength, List.map_cons, List.sum_cons, weight, dif_pos arrowBound]
          change output.val = length.val + (s.lengths.val[(input.val[position.val]).val].val +
            expandedLength s (input.val.drop (position.val + 1)))
          omega
  · have after : input.val.length ≤ position.val := by simpa using before
    simp only [if_neg before, Result.ok.injEq, core.result.Result.Ok.injEq] at returned
    subst output
    simp [List.drop_of_length_le after, WordValid, expandedLength]
termination_by input.val.length - position.val
decreasing_by scalar_tac

/-- Every successful preflight validates all source occurrences and returns the
full mathematical sum, without assuming input validity in advance. -/
theorem expanded_len_success {A IMAGE : Std.Usize}
    (s : WordSubstitution A IMAGE) (input : Slice Std.Usize) (output : Std.Usize)
    (returned : WordSubstitution.expanded_len s input = ok (.Ok output)) :
    WordValid A input.val ∧ output.val = expandedLength s input.val := by
  simpa using length_loop_success s input 0#usize 0#usize output returned

/-- Capacity refusal reports the entire expanded size, before any output copy. -/
theorem expand_capacity {A IMAGE : Std.Usize} (OUTPUT : Std.Usize)
    (s : WordSubstitution A IMAGE) (input : Slice Std.Usize)
    (valid : WordValid A input.val) (fits : expandedLength s input.val ≤ Std.Usize.max)
    (tooLong : OUTPUT.val < expandedLength s input.val) :
    ∃ needed, needed.val = expandedLength s input.val ∧
      WordSubstitution.expand OUTPUT s input = ok (.Err (.Capacity needed OUTPUT)) := by
  obtain ⟨needed, returned, exactLength⟩ := expanded_len_complete s input valid fits
  refine ⟨needed, exactLength, ?_⟩
  have over : needed > OUTPUT := by scalar_tac
  simp only [WordSubstitution.expand, returned, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, if_pos over]

end Minerva.Verification.Potentia

/-- info: 'Minerva.Verification.Potentia.WordValid' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.WordValid
/-- info: 'Minerva.Verification.Potentia.weight' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.weight
/-- info: 'Minerva.Verification.Potentia.expandedLength' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.expandedLength
/-- info: 'Minerva.Verification.Potentia.expandedLength_append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.expandedLength_append
/-- info: 'Minerva.Verification.Potentia.expanded_len_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.expanded_len_complete
/-- info: 'Minerva.Verification.Potentia.expand_capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.expand_capacity

/-- info: 'Minerva.Verification.Potentia.expanded_len_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.expanded_len_success
