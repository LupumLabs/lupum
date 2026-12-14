import Intuit.Rup.AdmissionScans
import Intuit.Rup.Tables

/-! Complete admitted partitions supply every replay bound and the terminal empty clause. -/

namespace Intuit.Rup

open Aeneas Aeneas.Std intuit

structure StepSyntax (proof : rup.RupProof) (index : ℕ) : Prop where
  literalRange : (literalStart proof index).val ≤ (header proof index).literal_end.val ∧
    (header proof index).literal_end.val ≤ proof.literals.val.length
  hintRange : (hintStart proof index).val ≤ (header proof index).hint_end.val ∧
    (header proof index).hint_end.val ≤ proof.hints.val.length
  candidate : Candidate proof.encoding.«variables».val proof.literals
    (literalStart proof index).val (header proof index).literal_end.val
  hints : Hints proof.hints (hintStart proof index).val (header proof index).hint_end.val
    (proof.encoding.ends.val.length + index)
  terminal : literalStart proof index = (header proof index).literal_end ↔ index + 1 = proof.steps.val.length

structure Syntax (proof : rup.RupProof) : Prop where
  nonempty : 0 < proof.steps.val.length
  steps : ∀ index < proof.steps.val.length, StepSyntax proof index
  literals : literalStart proof proof.steps.val.length = Slice.len proof.literals
  hints : hintStart proof proof.steps.val.length = Slice.len proof.hints

theorem Syntax.with_work {proof : rup.RupProof} (admitted : Syntax proof) (work : Std.Usize) :
    Syntax { proof with admission_work := work } := by
  refine ⟨admitted.nonempty, ?_, admitted.literals, admitted.hints⟩
  intro index inside
  obtain ⟨literalRange, hintRange, candidate, hints, terminal⟩ := admitted.steps index inside
  exact ⟨literalRange, hintRange, candidate, hints, terminal⟩

theorem literal_start_succ (proof : rup.RupProof) (index : ℕ) :
    literalStart proof (index + 1) = (header proof index).literal_end := by
  simp [literalStart]

theorem hint_start_succ (proof : rup.RupProof) (index : ℕ) :
    hintStart proof (index + 1) = (header proof index).hint_end := by
  simp [hintStart]

theorem prefix_variables (proof : rup.RupProof) (count : ℕ)
    (checked : ∀ index < count, StepSyntax proof index) :
    ∀ position < (literalStart proof count).val,
      (indexOf (proof.literals.val.getD position (.Positive 0#usize))).val < proof.encoding.«variables».val := by
  induction count with
  | zero =>
    intro position inside
    change position < 0 at inside
    omega
  | succ count ih =>
    intro position inside
    rw [literal_start_succ] at inside
    by_cases earlier : position < (literalStart proof count).val
    · exact ih (fun index bound => checked index (by omega)) position earlier
    · exact ((checked count (by omega)).candidate position (by omega) inside).1

theorem Syntax.variables_bounded {proof : rup.RupProof} (admitted : Syntax proof) :
    ∀ literal ∈ proof.literals.val, (indexOf literal).val < proof.encoding.«variables».val := by
  intro literal member
  obtain ⟨position, inside, same⟩ := List.getElem_of_mem member
  have tail : (literalStart proof proof.steps.val.length).val = proof.literals.val.length := congrArg UScalar.val admitted.literals
  have active := prefix_variables proof proof.steps.val.length admitted.steps position (by omega)
  simpa only [List.getD, List.getElem?_eq_getElem inside, Option.getD_some, same] using active

theorem Syntax.final_empty {proof : rup.RupProof} (admitted : Syntax proof) : FinalEmpty proof := by
  refine ⟨admitted.nonempty, ?_⟩
  have inside : proof.steps.val.length - 1 < proof.steps.val.length := by have := admitted.nonempty; omega
  exact (admitted.steps _ inside).terminal.mpr (by have := admitted.nonempty; omega)

theorem Syntax.replay_shape {F : formula.Formula} {ends afterEnds : Slice Std.Usize}
    {literals afterLiterals : Slice cnf.Literal} {proof : rup.RupProof} {limits : error.Limits}
    (admitted : Syntax proof) (encoded : Cnf.Encoded F ends literals proof.encoding afterEnds afterLiterals)
    (ready : Cnf.Ready F ends literals limits)
    (valid : Formula.Valid F.atoms.val F.nodes) (nonempty : 0 < F.nodes.val.length) : ReplayShape proof := by
  obtain ⟨endTable, literalTable⟩ := encoded.tables ready
  have encodedShape := encoded.shape ready valid nonempty
  refine ⟨base_bounds proof (Cnf.asserted F) endTable literalTable,
    fun index inside => (admitted.steps index inside).literalRange,
    fun index inside => (admitted.steps index inside).hintRange, ?_, admitted.variables_bounded, ?_⟩
  · intro literal member
    rw [←decoded_index]
    exact encodedShape.2.2.2.1 literal member
  · intro index inside hint lower upper
    exact (admitted.steps index inside).hints hint lower upper

end Intuit.Rup

/-- info: 'Intuit.Rup.Syntax.with_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.Syntax.with_work

/-- info: 'Intuit.Rup.literal_start_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.literal_start_succ

/-- info: 'Intuit.Rup.hint_start_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.hint_start_succ

/-- info: 'Intuit.Rup.prefix_variables' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.prefix_variables

/-- info: 'Intuit.Rup.Syntax.variables_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.Syntax.variables_bounded

/-- info: 'Intuit.Rup.Syntax.final_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.Syntax.final_empty

/-- info: 'Intuit.Rup.Syntax.replay_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.Syntax.replay_shape
