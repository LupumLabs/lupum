import Minerva.Verification.PetriEventAdmission

/-! Inclusive word bounds, independent arc sides, and a nonzero accumulation base. -/

namespace Minerva.Verification.PetriEventAdmission.Examples

open Aeneas Aeneas.Std Result
open minerva.metis.petri.assembly
open Minerva.Petri MinervaOrder.PetriNet
open Minerva.Verification.PetriAssembly Minerva.Verification.PetriEvent

private def word (value : Std.U64) : Slice Std.U64 := ⟨[value], by simp; scalar_tac⟩
private def mapping : Slice Std.Usize := ⟨[0#usize], by simp; scalar_tac⟩
private def zeroRows : Rows := (word 0#u64, word 0#u64)
private theorem mapping_length : mapping.val.length = 1 := rfl
private def localZero : Fin mapping.val.length := ⟨0, by rw [mapping_length]; decide⟩
private def globalZero : Fin (1#usize).val := ⟨0, by scalar_tac⟩

private theorem accepted (pre : Std.U64) :
    check_place_map 0#usize (Slice.len (word pre)) mapping 1#usize = ok (.Ok ()) := by
  apply (place_map_success_iff 0#usize (Slice.len (word pre)) mapping 1#usize).mpr
  refine ⟨rfl, ?_, ?_⟩
  · intro i
    have hi : i.val = 0 := by have h := i.isLt; have length := mapping_length; omega
    rw [hi]
    simp [placeAt, mapping]
  · intro i j _
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    have length := mapping_length
    omega

private noncomputable def part (pre post : Std.U64) : AdmittedRows 1#usize :=
  AdmittedRows.ofChecked 1#usize 0#usize mapping (word pre) (word post) rfl (accepted pre)

private theorem part_pre (pre post : Std.U64) (p : Fin (1#usize).val) :
    (part pre post).net.pre p () = pre.val := by
  have position : (part pre post).place localZero = p := by
    apply Fin.ext
    have hp := p.isLt
    have hq := ((part pre post).place localZero).isLt
    scalar_tac
  change extendRow (part pre post).place (fun q => (cell (word pre) 0#u64 q.val).val) p = pre.val
  rw [← position, extendRow_at]
  rfl

private theorem part_post (pre post : Std.U64) (p : Fin (1#usize).val) :
    (part pre post).net.post p () = post.val := by
  have position : (part pre post).place localZero = p := by
    apply Fin.ext
    have hp := p.isLt
    have hq := ((part pre post).place localZero).isLt
    scalar_tac
  change extendRow (part pre post).place (fun q => (cell (word post) 0#u64 q.val).val) p = post.val
  rw [← position, extendRow_at]
  rfl

private theorem zero_cell (p : Fin (1#usize).val) :
    cell (word 0#u64) 0#u64 p.val = 0#u64 := by
  simp [word, cell]

theorem maximum_is_admitted :
    ∃ after, RowTrace (1#usize).val 0#usize
      ([part 18446744073709551615#u64 0#u64, part 0#u64 0#u64].map AdmittedRows.net)
      zeroRows after := by
  apply trace_exists _ _ _ rfl rfl
  intro p
  simp only [List.map_cons, List.map_nil, synchronizeAll, synchronize, part_pre, part_post,
    zeroRows, zero_cell]
  constructor <;> scalar_tac

theorem input_overflow_has_no_successful_trace :
    ¬∃ after, RowTrace (1#usize).val 0#usize
      ([part 18446744073709551615#u64 0#u64, part 1#u64 0#u64].map AdmittedRows.net)
      zeroRows after := by
  rintro ⟨after, trace⟩
  have impossible := (trace_fits trace globalZero).1
  simp only [List.map_cons, List.map_nil, synchronizeAll, synchronize, part_pre,
    zeroRows, zero_cell] at impossible
  scalar_tac

theorem output_overflow_has_no_successful_trace :
    ¬∃ after, RowTrace (1#usize).val 0#usize
      ([part 0#u64 18446744073709551615#u64, part 0#u64 1#u64].map AdmittedRows.net)
      zeroRows after := by
  rintro ⟨after, trace⟩
  have impossible := (trace_fits trace globalZero).2
  simp only [List.map_cons, List.map_nil, synchronizeAll, synchronize, part_post,
    zeroRows, zero_cell] at impossible
  scalar_tac

theorem existing_rows_count_toward_capacity :
    ¬∃ after, RowTrace (1#usize).val 0#usize
      ([part 1#u64 0#u64].map AdmittedRows.net)
      (word 18446744073709551615#u64, word 0#u64) after := by
  rintro ⟨after, trace⟩
  have impossible := (trace_fits trace globalZero).1
  simp only [List.map_cons, List.map_nil, synchronizeAll, synchronize, part_pre] at impossible
  simp only [globalZero, cell, word, List.getElem?_cons_zero, Option.getD_some] at impossible
  scalar_tac

end Minerva.Verification.PetriEventAdmission.Examples

/-- info: 'Minerva.Verification.PetriEventAdmission.Examples.maximum_is_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriEventAdmission.Examples.maximum_is_admitted

/-- info: 'Minerva.Verification.PetriEventAdmission.Examples.input_overflow_has_no_successful_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriEventAdmission.Examples.input_overflow_has_no_successful_trace

/-- info: 'Minerva.Verification.PetriEventAdmission.Examples.output_overflow_has_no_successful_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriEventAdmission.Examples.output_overflow_has_no_successful_trace

/-- info: 'Minerva.Verification.PetriEventAdmission.Examples.existing_rows_count_toward_capacity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriEventAdmission.Examples.existing_rows_count_toward_capacity
