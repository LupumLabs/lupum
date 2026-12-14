import Minerva.Verification.VavSequenceFamily.Construction
import Minerva.Verification.VavSequenceFamily.Api

/-! Opt-in controls for actual construction, refusal precedence and retained binding.
The empty captured source has no record selectors; the runtime bridge owns the
separate admitted nonempty-source and receipt controls.
-/

open Aeneas Aeneas.Std Result vav_core
open Minerva.Affect.DependentCode

namespace Minerva.Verification.VavSequenceFamily.Examples

private def emptySource : owned.sequence.Captured :=
  ⟨⟨⟨0#u8, ⟨.Append, .Constant false⟩, alloc.vec.Vec.new owned.sequence.Tail⟩⟩,
    alloc.vec.Vec.new Bool⟩

private def ordinal (width : Usize) : finite.Code := ⟨.Fin width⟩

private theorem ordinal_wf (width : Usize) : VavFinite.Code.Wf (ordinal width) :=
  VavFinite.Node.Wf.fin width

private theorem empty_total : SelectorsTotal emptySource := by
  intro tail member
  simp only [emptySource, alloc.vec.Vec.new, List.mem_nil_iff] at member

private theorem empty_row (readout : Bool) :
    sequence_family.row emptySource readout = ok (alloc.vec.Vec.new Bool) := by
  obtain ⟨bits, returned, complete⟩ := row_total emptySource empty_total readout
  have length : bits.val.length = 0 := complete.length
  have same : bits = alloc.vec.Vec.new Bool := Subtype.ext (List.eq_nil_of_length_eq_zero length)
  exact same ▸ returned

theorem zero_entries (limit : Usize) :
    sequence_family.entry_count 0#usize limit = ok (.Ok 0#usize) :=
  (entry_count_success_iff _ _ _).mpr ⟨by simp, by simp⟩

theorem overflow_precedes_allowance (tails limit : Usize)
    (outside : Usize.max < tails.val * 2) :
    sequence_family.entry_count tails limit = ok (.Err .ProfileOverflow) :=
  entry_count_overflow tails limit outside

theorem ordered_rows_not_aggregate :
    sequence_family.same_rows
      (⟨[false, true], by simp; scalar_tac⟩ : Slice Bool)
      (⟨[true, false], by simp; scalar_tac⟩ : Slice Bool) = ok false ∧
      [false, true].any id = [true, false].any id := by
  constructor
  · simpa using same_rows_eq
      (⟨[false, true], by simp; scalar_tac⟩ : Slice Bool)
      (⟨[true, false], by simp; scalar_tac⟩ : Slice Bool)
  · decide

/-- No selector-totality or code-validity premise is needed for this early refusal. -/
theorem entry_refusal_keeps_operands (source : owned.sequence.Captured)
    (even odd : finite.Code) (one_tail : source.program.source.tails.val.length = 1) :
    sequence_family.Family.new source even odd 0#usize =
      ok (.Err ⟨.ProfileEntries 2#usize 0#usize, even, odd⟩) := by
  have count : alloc.vec.Vec.len source.program.source.tails = 1#usize :=
    UScalar.eq_of_val_eq one_tail
  apply new_entry_refusal
  rw [count]
  obtain ⟨required, size, refused⟩ := entry_count_exhausted 1#usize 0#usize
    (by scalar_tac) (by decide)
  have same : required = 2#usize := UScalar.eq_of_val_eq (by simpa using size)
  exact same ▸ refused

theorem empty_source_accepts (width : Usize) :
    ∃ family, sequence_family.Family.new emptySource (ordinal width) (ordinal width) 0#usize =
      ok (.Ok family) ∧ family.source = emptySource ∧
      family.even = ordinal width ∧ family.odd = ordinal width ∧ Family.Wf family ∧
      family.even_row.val = [] ∧ family.odd_row.val = [] ∧ family.collapsed = true := by
  obtain ⟨family, returned, source, even, odd, wf⟩ := new_complete emptySource empty_total
    (ordinal width) (ordinal width) (ordinal_wf width) (ordinal_wf width) 0#usize
    (by simp [emptySource, alloc.vec.Vec.new]) (fun _ _ _ _ _ => rfl)
  have even_empty : family.even_row.val = [] := List.eq_nil_of_length_eq_zero (by
    rw [wf.even_row.length, source]; rfl)
  have odd_empty : family.odd_row.val = [] := List.eq_nil_of_length_eq_zero (by
    rw [wf.odd_row.length, source]; rfl)
  exact ⟨family, returned, source, even, odd, wf, even_empty, odd_empty, by
    simpa only [even_empty, odd_empty, decide_true] using wf.collapsed_eq⟩

theorem empty_source_incompatible :
    sequence_family.Family.new emptySource (ordinal 1#usize) (ordinal 2#usize) 0#usize =
      ok (.Err ⟨.IncompatibleWidths 1#usize 2#usize, ordinal 1#usize, ordinal 2#usize⟩) := by
  simp only [sequence_family.Family.new, owned.sequence.Captured.impl.program,
    owned.sequence.Program.impl.source, bind_tc_ok]
  rw [show alloc.vec.Vec.len emptySource.program.source.tails = 0#usize from rfl, zero_entries]
  simp only [bind_tc_ok, empty_row, same_rows_eq]
  simp [alloc.vec.Vec.new, ordinal, finite.Code.width, finite.Node.metrics]

theorem actual_binding_roundtrip :
    ∃ family bound,
      sequence_family.Family.new emptySource (ordinal 2#usize) (ordinal 2#usize) 0#usize =
        ok (.Ok family) ∧
      sequence_family.Family.normalize family true 3#usize (.Index 1#usize) = ok (.Ok bound) ∧
      bound.family = family ∧ bound.witness = true ∧ bound.count = 3#usize ∧
      sequence_family.BoundNormal.decode bound = ok (.Ok (.Index 1#usize)) := by
  obtain ⟨family, constructed, _, even, odd, wf, _, _, _⟩ := empty_source_accepts 2#usize
  let bound : sequence_family.BoundNormal Bool := ⟨family, true, 3#usize, ⟨2#usize, 1#usize⟩⟩
  have normalized : sequence_family.Family.normalize family true 3#usize (.Index 1#usize) =
      ok (.Ok bound) := by
    apply (normalize_success_iff _ _ _ _ _).mpr
    refine ⟨rfl, rfl, rfl, ?_⟩
    simp [selectedCode, odd, ordinal, finite_normalize, finite.Code.normalize,
      finite.Node.rank, finite.Code.index, finite.Code.width, finite.Node.metrics, bound,
      core.result.Result.Insts.CoreOpsTry.branch]
  exact ⟨family, bound, constructed, normalized, rfl, rfl, rfl,
    normalize_decode family wf true 3#usize (.Index 1#usize) bound normalized⟩

theorem zero_fibre_has_no_payload :
    ∃ family, sequence_family.Family.new emptySource (ordinal 0#usize) (ordinal 0#usize) 0#usize =
      ok (.Ok family) ∧
      sequence_family.Family.normalize family () 0#usize (.Index 0#usize) = ok (.Err .Index) := by
  obtain ⟨family, constructed, _, even, odd, _, _, _, _⟩ := empty_source_accepts 0#usize
  refine ⟨family, constructed, (normalize_refusal_iff _ _ _ _ _).mpr ?_⟩
  simp [selectedCode, even, ordinal, finite_normalize, finite.Code.normalize, finite.Node.rank,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame.from]

end Minerva.Verification.VavSequenceFamily.Examples

/-- info: 'Minerva.Verification.VavSequenceFamily.Examples.zero_entries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.Examples.zero_entries

/-- info: 'Minerva.Verification.VavSequenceFamily.Examples.overflow_precedes_allowance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.Examples.overflow_precedes_allowance

/-- info: 'Minerva.Verification.VavSequenceFamily.Examples.ordered_rows_not_aggregate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.Examples.ordered_rows_not_aggregate

/-- info: 'Minerva.Verification.VavSequenceFamily.Examples.entry_refusal_keeps_operands' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.Examples.entry_refusal_keeps_operands

/-- info: 'Minerva.Verification.VavSequenceFamily.Examples.empty_source_accepts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.Examples.empty_source_accepts

/-- info: 'Minerva.Verification.VavSequenceFamily.Examples.empty_source_incompatible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.Examples.empty_source_incompatible

/-- info: 'Minerva.Verification.VavSequenceFamily.Examples.actual_binding_roundtrip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.Examples.actual_binding_roundtrip

/-- info: 'Minerva.Verification.VavSequenceFamily.Examples.zero_fibre_has_no_payload' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.Examples.zero_fibre_has_no_payload
