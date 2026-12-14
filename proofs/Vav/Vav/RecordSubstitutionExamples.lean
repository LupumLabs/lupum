import Vav.RecordSubstitution
import Vav.Checker.Canonical

/-! Diagonal construction preserves entries selected by the label, including empty records. -/

namespace Vav.RecordSubstitutionExamples

open Aeneas Aeneas.Std Result vav_core Indexed Observation

private def lowered : term.Term := ⟨3#usize, .Parameter 1#usize⟩

private def bytes : alloc.vec.Vec U8 :=
  ⟨targetCanonicalBytes lowered.body, by change 20 ≤ Usize.max; scalar_tac⟩

private def condition : encoding.Quotation :=
  ⟨⟨3#usize, .Parameter 1#usize⟩, lowered, bytes⟩

private def declaration (length : Usize) : assignment.Declaration :=
  ⟨⟨lowered, alloc.vec.Vec.deref bytes⟩, 2#usize, ⟨length, length⟩⟩

private def packet (length : Usize) : assignment.Quotation :=
  ⟨condition, 2#usize, ⟨length, length⟩⟩

private theorem quoted : quote_encoding lowered bytes = ok (.Ok condition) :=
  (Quotation.construct_iff lowered bytes condition).mpr
    ⟨Checker.validate_canonical _ _ _ rfl (by decide), rfl⟩

private theorem admitted (length : Usize) :
    admit_assignment (declaration length).condition ⟨length, length⟩ =
      ok (.Ok (declaration length)) :=
  (AssignmentAdmission.admit_iff _ _ _).mpr ⟨rfl, rfl, rfl, by change 2 < 8; decide⟩

private theorem realized (length : Usize) :
    AssignmentRealization.Realizes condition.source.body ⟨3, by decide⟩ (declaration length) :=
  Quotation.realizes lowered bytes condition ⟨3, by decide⟩ rfl (by simp [lowered, targetScoped])
    quoted _ rfl ⟨length, length⟩ _ (admitted length)

private def labelled : Entry 3 := .branch (.value (.param 0)) (.value (.param 2)) .last

private theorem leaf (slot : Usize) (index : Fin 3) (same : slot.val = index.val) :
    ∃ body, value_record ⟨3#usize, .Parameter slot⟩ = ok (.Ok body) ∧
      RecordSource.Checked body (.value (.param index)) := by
  exact RecordConstruction.value _ ⟨3#usize, .Parameter slot⟩ (.param index)
    (by simp [program.Program.lower, term.Term.lower, core.lower])
    (by simp [sourceScoped, same]) rfl rfl
    (by simpa only [same] using
      (Indexed.Encodes.parameter (arity := 3) slot (by rw [same]; exact index.isLt)))
    (by decide) (by change 1 ≤ 193; decide) (by change 1 ≤ 32; decide)

theorem constructed_input (length : Usize) :
    ∃ body program,
      quote_encoding lowered bytes = ok (.Ok condition) ∧
      quote_assignment condition ⟨length, length⟩ = ok (.Ok (packet length)) ∧
      admit_record (packet length) body = ok (.Ok program) ∧
      program = ⟨packet length, body⟩ ∧ RecordSource.Checked body labelled := by
  obtain ⟨label, _, labelChecked⟩ := leaf 0#usize 0 rfl
  obtain ⟨capture, _, captureChecked⟩ := leaf 2#usize 2 rfl
  obtain ⟨last, _, lastChecked⟩ := RecordConstruction.last 3#usize (by decide)
  obtain ⟨body, _, checked⟩ := RecordConstruction.branch label capture last _ _ _
    labelChecked captureChecked lastChecked (by decide) (by decide)
  refine ⟨body, ⟨packet length, body⟩, quoted,
    (RecordBinding.quotation_return condition ⟨length, length⟩ _ (admitted length)).1,
    ?_, rfl, checked⟩
  exact (RecordBinding.admit_iff _ _ _).mpr
    ⟨UScalar.eq_of_val_eq checked.context, rfl⟩

private def diagonal : Substitution 2 1 := fun _ => .param 0

private def replacements : Slice term.Term :=
  ⟨[⟨1#usize, .Parameter 0#usize⟩, ⟨1#usize, .Parameter 0#usize⟩], by scalar_tac⟩

private theorem replacement_entries : SubstitutionExecution.Replacements diagonal replacements := by
  refine ⟨rfl, ?_⟩
  intro slot
  refine ⟨⟨1#usize, .Parameter 0#usize⟩, ?_, rfl, .parameter 0#usize (by decide)⟩
  fin_cases slot <;> rfl

theorem diagonal_record (length : Usize) :
    ∃ program output,
      substitute_record program 1#usize replacements = ok (.Ok output) ∧
      ∀ (W : Type) (witness : W) (observed capture : Bool),
        ∃ result,
          bind_record output witness observed ⟨[capture], by scalar_tac⟩ = ok (.Ok result) ∧
          result.witness = witness ∧ result.length = length ∧
          ∀ index : Usize, get_record result index =
            if index.val < length.val then
              ok (some (if capture then true else index.val + 1 == length.val)) else ok none := by
  obtain ⟨body, program, _, _, _, rfl, checked⟩ := constructed_input length
  have code := SubstitutionExecution.realized_code (realized length) (.param 1)
    (.parameter 1#usize (by change 1 < 3; decide))
  obtain ⟨output, substituted, interpreted⟩ := RecordSubstitution.construct_interprets
    ⟨packet length, body⟩ (declaration length) rfl (realized length) labelled checked
    1#usize (by decide) diagonal replacements replacement_entries
    (fun slot => by change 1 ≤ 193 ∧ 1 ≤ 32 ∧ 20 ≤ 262144; decide)
    (by rw [code]; change 1 ≤ 193 ∧ 1 ≤ 32 ∧ 20 ≤ 262144; decide)
    (by change 4 ≤ 193 ∧ 2 ≤ 32 ∧
          (1 ≤ 193 ∧ 1 ≤ 32 ∧ 13 ≤ 262144) ∧
          (1 ≤ 193 ∧ 1 ≤ 32 ∧ 20 ≤ 262144) ∧ True
        decide)
  refine ⟨_, output, substituted, ?_⟩
  intro W witness observed capture
  have captures : Evaluation.Captures (arity := 1) (capture, ()) ⟨[capture], by scalar_tac⟩ :=
    ⟨rfl, fun slot => by fin_cases slot; rfl⟩
  obtain ⟨result, returned, retained, size, entries⟩ :=
    interpreted W witness observed (capture, ()) _ captures
  rw [code] at size entries
  cases capture <;> exact ⟨result, returned, retained, UScalar.eq_of_val_eq size, entries⟩

theorem empty_witnesses :
    ∃ program left right,
      bind_record program false true ⟨[false], by scalar_tac⟩ = ok (.Ok left) ∧
      bind_record program true true ⟨[false], by scalar_tac⟩ = ok (.Ok right) ∧
      left.length = 0#usize ∧ right.length = 0#usize ∧ left.witness ≠ right.witness := by
  obtain ⟨_, program, _, interpreted⟩ := diagonal_record 0#usize
  obtain ⟨left, lrun, lwitness, lsize, _⟩ := interpreted Bool false true false
  obtain ⟨right, rrun, rwitness, rsize, _⟩ := interpreted Bool true true false
  exact ⟨program, left, right, lrun, rrun, lsize, rsize, by simp [lwitness, rwitness]⟩

end Vav.RecordSubstitutionExamples

/-- info: 'Vav.RecordSubstitutionExamples.constructed_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordSubstitutionExamples.constructed_input

/-- info: 'Vav.RecordSubstitutionExamples.diagonal_record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordSubstitutionExamples.diagonal_record

/-- info: 'Vav.RecordSubstitutionExamples.empty_witnesses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordSubstitutionExamples.empty_witnesses
