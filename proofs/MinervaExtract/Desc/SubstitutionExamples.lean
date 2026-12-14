import Desc.SubstitutionEvaluation

open Aeneas Aeneas.Std Result
open affectio

namespace Desc.SubstitutionExamples

def diagonal : Slice desc.Term := ⟨[.Axis 0#usize, .Axis 0#usize], by scalar_tac⟩

theorem diagonal_fits : Substitution 1#usize 2#usize diagonal := by
  constructor
  · rfl
  · intro term ht
    simp only [diagonal, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> rfl

theorem diagonal_environment :
    (diagonal_fits.environment ⟨[true], by scalar_tac⟩ rfl).val = [true, true] := rfl

/-- A noninjective coordinate map retains the very same store and handle on both sides. -/
theorem diagonal_store (program : desc.Program) (hp : Scoped program)
    (harity : program.arity = 2#usize) :
    ∃ mapped, desc.Program.reindex program 1#usize diagonal = ok (.Ok mapped) ∧
      ∀ store handle, desc.Store.run store mapped handle ⟨[true], by scalar_tac⟩ =
        desc.Store.run store program handle ⟨[true, true], by scalar_tac⟩ := by
  have hs : Substitution 1#usize program.arity diagonal := by rw [harity]; exact diagonal_fits
  obtain ⟨mapped, hr, hm⟩ := reindex_ok hs
  refine ⟨mapped, hr, ?_⟩
  intro store handle
  exact store_run_reindex hs hp hm ⟨[true], by scalar_tac⟩ rfl store handle

def endpoints : Slice desc.Term := ⟨[.Constant false, .Constant true], by scalar_tac⟩

theorem endpoints_fit : Substitution 0#usize 2#usize endpoints := by
  constructor
  · rfl
  · intro term ht
    simp only [endpoints, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> rfl

theorem endpoints_environment :
    (endpoints_fit.environment (Slice.new Bool) rfl).val = [false, true] := rfl

theorem short_term_substitution_keeps_axis :
    desc.Term.reindex (.Axis 1#usize) ⟨[.Constant false], by scalar_tac⟩ = ok (.Axis 1#usize) := by
  rw [term_reindex]
  rfl

theorem wrong_count_refuses_pure_entry (steps : alloc.vec.Vec desc.Step) :
    desc.Program.reindex { arity := 0#usize, steps } 0#usize
      ⟨[.Constant false], by scalar_tac⟩ = ok (.Err .Substitution) := by
  apply reindex_refused
  intro hs
  have h := hs.arity
  simp at h

theorem dependent_substitution_refuses_matching_arity (steps : alloc.vec.Vec desc.Step) :
    desc.Program.reindex { arity := 1#usize, steps } 1#usize
      ⟨[.Last], by scalar_tac⟩ = ok (.Err .Substitution) := by
  apply reindex_refused
  intro hs
  have h := hs.coordinates .Last (by simp)
  simp [coordinateFits] at h

theorem out_of_scope_substitution_refuses_matching_arity (steps : alloc.vec.Vec desc.Step) :
    desc.Program.reindex { arity := 1#usize, steps } 1#usize
      ⟨[.Axis 1#usize], by scalar_tac⟩ = ok (.Err .Substitution) := by
  apply reindex_refused
  intro hs
  have h := hs.coordinates (.Axis 1#usize) (by simp)
  simp [coordinateFits] at h

theorem wrong_environment_precedes_closed (state : desc.State) :
    desc.evaluate { arity := 0#usize, steps := alloc.vec.Vec.new desc.Step }
      ⟨[true], by scalar_tac⟩ { state with live := false } = ok (.Err (.Scope .Environment)) := by
  simp [desc.evaluate]

theorem fitting_closed_environment_refuses (state : desc.State) :
    desc.evaluate { arity := 0#usize, steps := alloc.vec.Vec.new desc.Step }
      (Slice.new Bool) { state with live := false } = ok (.Err .Closed) := by
  simp [desc.evaluate, Slice.new]

end Desc.SubstitutionExamples

/-- info: 'Desc.SubstitutionExamples.diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.SubstitutionExamples.diagonal

/-- info: 'Desc.SubstitutionExamples.diagonal_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.SubstitutionExamples.diagonal_fits

/-- info: 'Desc.SubstitutionExamples.diagonal_environment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.SubstitutionExamples.diagonal_environment

/-- info: 'Desc.SubstitutionExamples.diagonal_store' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.SubstitutionExamples.diagonal_store

/-- info: 'Desc.SubstitutionExamples.endpoints' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.SubstitutionExamples.endpoints

/-- info: 'Desc.SubstitutionExamples.endpoints_fit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.SubstitutionExamples.endpoints_fit

/-- info: 'Desc.SubstitutionExamples.endpoints_environment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.SubstitutionExamples.endpoints_environment

/-- info: 'Desc.SubstitutionExamples.short_term_substitution_keeps_axis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Desc.SubstitutionExamples.short_term_substitution_keeps_axis

/-- info: 'Desc.SubstitutionExamples.wrong_count_refuses_pure_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.SubstitutionExamples.wrong_count_refuses_pure_entry

/-- info: 'Desc.SubstitutionExamples.dependent_substitution_refuses_matching_arity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Desc.SubstitutionExamples.dependent_substitution_refuses_matching_arity

/-- info: 'Desc.SubstitutionExamples.out_of_scope_substitution_refuses_matching_arity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Desc.SubstitutionExamples.out_of_scope_substitution_refuses_matching_arity

/-- info: 'Desc.SubstitutionExamples.wrong_environment_precedes_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.SubstitutionExamples.wrong_environment_precedes_closed

/-- info: 'Desc.SubstitutionExamples.fitting_closed_environment_refuses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Desc.SubstitutionExamples.fitting_closed_environment_refuses
