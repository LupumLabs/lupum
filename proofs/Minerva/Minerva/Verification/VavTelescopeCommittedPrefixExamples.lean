import Minerva.Verification.VavTelescopeCommittedPrefix

/-! Two length-dependent copies on the generated Vav iteration entry point. -/

namespace Minerva.Verification.VavTelescopeCommittedPrefixExamples

open Aeneas Aeneas.Std Result vav_core Vav.TelescopeSubstitution
open Minerva.Verification.VavTelescopeComposeChargeContract
open Minerva.Verification.VavTelescopeOwnedComposition
open Minerva.Verification.VavTelescopeIteration
open Minerva.Verification.VavTelescopeCommittedPrefix

private def emptyContext : telescope.Context := ⟨⟨[], by scalar_tac⟩⟩
private def middleContext : telescope.Context := ⟨⟨[.Length, .Vector 0#usize], by scalar_tac⟩⟩
private def finalContext : telescope.Context :=
  ⟨⟨[.Length, .Vector 0#usize, .Vector 0#usize], by scalar_tac⟩⟩

def vector2 (left right : Bool) : alloc.vec.Vec Bool := ⟨[left, right], by scalar_tac⟩

def initial : Substitution := ⟨emptyContext, emptyContext, ⟨[], by scalar_tac⟩⟩

def introduced (left right : Bool) : Substitution := ⟨emptyContext, middleContext,
  ⟨[.Literal (.Length 2#usize), .Literal (.Vector (vector2 left right))], by scalar_tac⟩⟩

def duplicate : Substitution := ⟨middleContext, finalContext,
  ⟨[.Parameter 0#usize, .Parameter 1#usize, .Parameter 1#usize], by scalar_tac⟩⟩

def completed (left right : Bool) : Substitution := ⟨emptyContext, finalContext,
  ⟨[.Literal (.Length 2#usize), .Literal (.Vector (vector2 left right)),
    .Literal (.Vector (vector2 left right))], by scalar_tac⟩⟩

theorem introduced_terms (left right : Bool) : (introduced left right).terms.val =
    [.Literal (.Length 2#usize), .Literal (.Vector (vector2 left right))] := rfl

theorem duplicate_matches (left right : Bool) : duplicate.source = (introduced left right).target := rfl

private theorem empty_formed : Vav.Telescope.Formed emptyContext := by
  intro index within
  change index.val < 0 at within
  omega

private theorem middle_formed : Vav.Telescope.Formed middleContext := by
  intro index within
  change index.val < 2 at within
  have positions : index.val = 0 ∨ index.val = 1 := by omega
  rcases positions with zero | one <;> simp [Vav.Telescope.FieldValid, middleContext, *]

private theorem final_formed : Vav.Telescope.Formed finalContext := by
  intro index within
  change index.val < 3 at within
  have positions : index.val = 0 ∨ index.val = 1 ∨ index.val = 2 := by omega
  rcases positions with zero | one | two <;> simp [Vav.Telescope.FieldValid, finalContext, *]

theorem initial_admitted : Model.Admitted initial := by
  refine ⟨empty_formed, empty_formed, rfl, ?_⟩
  intro index within
  change index.val < 0 at within
  omega

theorem introduced_admitted (left right : Bool) : Model.Admitted (introduced left right) := by
  refine ⟨empty_formed, middle_formed, rfl, ?_⟩
  intro index within
  change index.val < 2 at within
  have positions : index.val = 0 ∨ index.val = 1 := by omega
  rcases positions with zero | one <;>
    simp [Model.FieldFits, Model.infer, Model.expected, Model.literalType, Model.lengthTerm,
      introduced, middleContext, vector2, alloc.vec.Vec.len, *]
  exact UScalar.eq_of_val_eq rfl

theorem duplicate_admitted : Model.Admitted duplicate := by
  refine ⟨middle_formed, final_formed, rfl, ?_⟩
  intro index within
  change index.val < 3 at within
  have positions : index.val = 0 ∨ index.val = 1 ∨ index.val = 2 := by omega
  rcases positions with zero | one | two <;>
    simp [Model.FieldFits, Model.infer, Model.expected, Model.fieldType, Model.lengthTerm,
      duplicate, middleContext, finalContext, *]

theorem introduce_composes (left right : Bool) :
    Model.Composes (introduced left right).terms initial.terms (introduced left right).terms := by
  refine ⟨rfl, ?_⟩
  intro index within
  change index.val < 2 at within
  have positions : index.val = 0 ∨ index.val = 1 := by omega
  rcases positions with zero | one <;> simp [Model.replace, introduced, *]

theorem duplicate_composes (left right : Bool) :
    Model.Composes duplicate.terms (introduced left right).terms (completed left right).terms := by
  refine ⟨rfl, ?_⟩
  intro index within
  change index.val < 3 at within
  have positions : index.val = 0 ∨ index.val = 1 ∨ index.val = 2 := by omega
  rcases positions with zero | one | two <;> simp [Model.replace, duplicate, introduced, completed, *]

private theorem success_from_cost (generator before after : Substitution)
    (allowance remaining position arrow : Usize)
    (generatorAdmitted : Model.Admitted generator) (beforeAdmitted : Model.Admitted before)
    (sameContext : generator.source = before.target)
    (source : after.source = before.source) (target : after.target = generator.target)
    (composed : Model.Composes generator.terms before.terms after.terms)
    (cost : outputCost after + remaining.val = allowance.val) :
    advance_telescope_substitution generator before allowance position arrow = ok (after, .Ok remaining) :=
  (advance_success_iff generator before after allowance position arrow remaining).mpr
    ((successful_iff generator before after generatorAdmitted beforeAdmitted sameContext allowance remaining).mpr
      ⟨source, target, composed, cost⟩)

private theorem refusal_from_spending (generator before candidate : Substitution)
    (allowance position arrow : Usize) (error : telescope.substitution.ExpansionError)
    (sameContext : generator.source = before.target)
    (source : candidate.source = before.source) (target : candidate.target = generator.target)
    (composed : Model.Composes generator.terms before.terms candidate.terms)
    (spent : Model.Spending candidate.terms.val Model.literalCost allowance candidate.terms.val.length
      (.Err error)) :
    advance_telescope_substitution generator before allowance position arrow =
      ok (before, .Err (.Composition position arrow error)) := by
  have returned := composition_return_of_spending generator before candidate sameContext source target
    composed allowance (.Err error) spent
  simp [advance_return, owned_return, returned, Model.finish]

theorem introduce_return (left right : Bool) (allowance remaining position arrow : Usize)
    (conserved : 2 + remaining.val = allowance.val) :
    advance_telescope_substitution (introduced left right) initial allowance position arrow =
      ok (introduced left right, .Ok remaining) :=
  success_from_cost (introduced left right) initial (introduced left right) allowance remaining position arrow
    (introduced_admitted left right) initial_admitted rfl rfl rfl (introduce_composes left right) conserved

theorem duplicate_return (left right : Bool) (allowance remaining position arrow : Usize)
    (conserved : 4 + remaining.val = allowance.val) :
    advance_telescope_substitution duplicate (introduced left right) allowance position arrow =
      ok (completed left right, .Ok remaining) :=
  success_from_cost duplicate (introduced left right) (completed left right) allowance remaining position arrow
    duplicate_admitted (introduced_admitted left right) rfl rfl rfl (duplicate_composes left right) conserved

theorem duplicate_refusal (left right : Bool) (position arrow : Usize) :
    advance_telescope_substitution duplicate (introduced left right) 3#usize position arrow =
      ok (introduced left right, .Err (.Composition position arrow (.Entries 2#usize 2#usize 1#usize))) := by
  apply refusal_from_spending duplicate (introduced left right) (completed left right) 3#usize position arrow
    _ rfl rfl rfl (duplicate_composes left right)
  simp [Model.Spending, Model.prefixCost, Model.literalCost, Model.valueCost, completed, vector2]
  rfl

def introduce (left right : Bool) : Operation := ⟨introduced left right, 0#usize, 7#usize⟩
def duplicateOp : Operation := ⟨duplicate, 1#usize, 11#usize⟩

def refusedAtFive (left right : Bool) : Refusal :=
  ⟨⟨introduced left right, 3#usize⟩, duplicateOp, .Composition 1#usize 11#usize (.Entries 2#usize 2#usize 1#usize)⟩

private theorem second_denied_at_five (left right : Bool) :
    step duplicateOp ⟨introduced left right, 3#usize⟩ = ok (.Err (refusedAtFive left right)) :=
  (step_refusal_iff _ _ _).mpr ⟨rfl, rfl, duplicate_refusal left right 1#usize 11#usize⟩

theorem budget_five_stops_at_duplicate (left right : Bool) :
    runTwo (introduce left right) duplicateOp ⟨initial, 5#usize⟩ = ok (.Err (refusedAtFive left right)) := by
  have first : step (introduce left right) ⟨initial, 5#usize⟩ = ok (.Ok ⟨introduced left right, 3#usize⟩) :=
    (step_success_iff _ _ _).mpr (introduce_return left right 5#usize 3#usize 0#usize 7#usize rfl)
  simp [runTwo, first, second_denied_at_five]

theorem budget_six_commits_duplicate (left right : Bool) :
    runTwo (introduce left right) duplicateOp ⟨initial, 6#usize⟩ = ok (.Ok ⟨completed left right, 0#usize⟩) :=
  (runTwo_success_iff _ _ _ _).mpr ⟨⟨introduced left right, 4#usize⟩,
    (step_success_iff _ _ _).mpr (introduce_return left right 6#usize 4#usize 0#usize 7#usize rfl),
    (step_success_iff _ _ _).mpr (duplicate_return left right 4#usize 0#usize 1#usize 11#usize rfl)⟩

theorem retry_budget_five_without_credit (left right : Bool) (authorized : Refusal → Usize → Prop) :
    retry (refusedAtFive left right) 3#usize (.unchanged (authorized := authorized)) =
      ok (.Err (refusedAtFive left right)) :=
  retry_same_refusal duplicateOp ⟨introduced left right, 3#usize⟩ (refusedAtFive left right) authorized
    duplicate_admitted (introduced_admitted left right) (duplicate_matches left right)
    (second_denied_at_five left right)

theorem retry_budget_five_with_credit (left right : Bool) (authorized : Refusal → Usize → Prop)
    (permit : authorized (refusedAtFive left right) 1#usize) :
    ∃ added : (refusedAtFive left right).retained.value + 1#usize = ok 4#usize,
      retry (refusedAtFive left right) 4#usize (.credit 1#usize permit added) =
        ok (.Ok ⟨completed left right, 0#usize⟩) := by
  have added : (3#usize : Usize) + 1#usize = ok 4#usize := by
    obtain ⟨sum, returned, value⟩ := WP.spec_imp_exists
      (Usize.add_spec (x := 3#usize) (y := 1#usize) (by scalar_tac))
    have expected : sum = 4#usize := UScalar.eq_of_val_eq (by simpa using value)
    simpa only [expected] using returned
  exact ⟨added, (step_success_iff duplicateOp ⟨introduced left right, 4#usize⟩ _).mpr
    (duplicate_return left right 4#usize 0#usize 1#usize 11#usize rfl)⟩

private def swap : Substitution := ⟨finalContext, finalContext,
  ⟨[.Parameter 0#usize, .Parameter 2#usize, .Parameter 1#usize], by scalar_tac⟩⟩

private def project : Substitution := ⟨finalContext, middleContext,
  ⟨[.Parameter 0#usize, .Parameter 1#usize], by scalar_tac⟩⟩

private theorem swap_admitted : Model.Admitted swap := by
  refine ⟨final_formed, final_formed, rfl, ?_⟩
  intro index within
  change index.val < 3 at within
  have positions : index.val = 0 ∨ index.val = 1 ∨ index.val = 2 := by omega
  rcases positions with zero | one | two <;>
    simp [Model.FieldFits, Model.infer, Model.expected, Model.fieldType, Model.lengthTerm,
      swap, finalContext, *]

private theorem project_admitted : Model.Admitted project := by
  refine ⟨final_formed, middle_formed, rfl, ?_⟩
  intro index within
  change index.val < 2 at within
  have positions : index.val = 0 ∨ index.val = 1 := by omega
  rcases positions with zero | one <;>
    simp [Model.FieldFits, Model.infer, Model.expected, Model.fieldType, Model.lengthTerm,
      project, finalContext, middleContext, *]

private theorem completed_admitted (left right : Bool) : Model.Admitted (completed left right) :=
  (advance_success_semantics duplicate (introduced left right) (completed left right) duplicate_admitted
    (introduced_admitted left right) rfl 4#usize 1#usize 11#usize 0#usize
    (duplicate_return left right 4#usize 0#usize 1#usize 11#usize rfl)).2.2.2.1

private theorem direct_composes (left right : Bool) :
    Model.Composes (completed left right).terms initial.terms (completed left right).terms := by
  refine ⟨rfl, ?_⟩
  intro index within
  change index.val < 3 at within
  have positions : index.val = 0 ∨ index.val = 1 ∨ index.val = 2 := by omega
  rcases positions with zero | one | two <;> simp [Model.replace, completed, *]

private theorem swap_composes (left right : Bool) :
    Model.Composes swap.terms (completed left right).terms (completed left right).terms := by
  refine ⟨rfl, ?_⟩
  intro index within
  change index.val < 3 at within
  have positions : index.val = 0 ∨ index.val = 1 ∨ index.val = 2 := by omega
  rcases positions with zero | one | two <;> simp [Model.replace, swap, completed, *]

private theorem project_composes (left right : Bool) :
    Model.Composes project.terms (completed left right).terms (introduced left right).terms := by
  refine ⟨rfl, ?_⟩
  intro index within
  change index.val < 2 at within
  have positions : index.val = 0 ∨ index.val = 1 := by omega
  rcases positions with zero | one <;> simp [Model.replace, project, completed, introduced, *]

private def runThree (first second third : Operation) (before : Cut) : Result (core.result.Result Cut Refusal) :=
  match runTwo first second before with
  | ok (.Ok middle) => step third middle
  | returned => returned

private def swapOp : Operation := ⟨swap, 2#usize, 13#usize⟩
private def directOp : Operation := ⟨completed true false, 0#usize, 17#usize⟩
private def projectOp : Operation := ⟨project, 1#usize, 19#usize⟩
private def lastDuplicateOp : Operation := ⟨duplicate, 2#usize, 23#usize⟩

private def introduceDuplicateSwap (cap : Usize) : Result (core.result.Result Cut Refusal) :=
  runThree (introduce true false) duplicateOp swapOp ⟨initial, cap⟩

private def directProjectDuplicate (cap : Usize) : Result (core.result.Result Cut Refusal) :=
  runThree directOp projectOp lastDuplicateOp ⟨initial, cap⟩

/-- Equal completed totals and maps coexist with distinct refused fields and prefixes. -/
theorem equal_totals_different_first_refusals :
    let introducedMap := introduced true false
    let completedMap := completed true false
    introduceDuplicateSwap 10#usize = ok (.Ok ⟨completedMap, 0#usize⟩) ∧
    directProjectDuplicate 10#usize = ok (.Ok ⟨completedMap, 0#usize⟩) ∧
    outputCost introducedMap + outputCost completedMap + outputCost completedMap = 10 ∧
    outputCost completedMap + outputCost introducedMap + outputCost completedMap = 10 ∧
    introduceDuplicateSwap 3#usize = ok (.Err
      ⟨⟨introducedMap, 1#usize⟩, duplicateOp, .Composition 1#usize 11#usize (.Entries 1#usize 2#usize 1#usize)⟩) ∧
    directProjectDuplicate 3#usize = ok (.Err
      ⟨⟨initial, 3#usize⟩, directOp, .Composition 0#usize 17#usize (.Entries 2#usize 2#usize 1#usize)⟩) := by
  dsimp only
  have firstA : step (introduce true false) ⟨initial, 10#usize⟩ =
      ok (.Ok ⟨introduced true false, 8#usize⟩) :=
    (step_success_iff _ _ _).mpr (introduce_return true false 10#usize 8#usize 0#usize 7#usize rfl)
  have secondA : step duplicateOp ⟨introduced true false, 8#usize⟩ = ok (.Ok ⟨completed true false, 4#usize⟩) :=
    (step_success_iff _ _ _).mpr (duplicate_return true false 8#usize 4#usize 1#usize 11#usize rfl)
  have thirdA : step swapOp ⟨completed true false, 4#usize⟩ = ok (.Ok ⟨completed true false, 0#usize⟩) :=
    (step_success_iff _ _ _).mpr (success_from_cost swap (completed true false) (completed true false)
      4#usize 0#usize 2#usize 13#usize swap_admitted (completed_admitted true false) rfl rfl rfl
      (swap_composes true false) rfl)
  have firstB : step directOp ⟨initial, 10#usize⟩ = ok (.Ok ⟨completed true false, 6#usize⟩) :=
    (step_success_iff _ _ _).mpr (success_from_cost (completed true false) initial (completed true false)
      10#usize 6#usize 0#usize 17#usize (completed_admitted true false) initial_admitted rfl rfl rfl
      (direct_composes true false) rfl)
  have secondB : step projectOp ⟨completed true false, 6#usize⟩ = ok (.Ok ⟨introduced true false, 4#usize⟩) :=
    (step_success_iff _ _ _).mpr (success_from_cost project (completed true false) (introduced true false)
      6#usize 4#usize 1#usize 19#usize project_admitted (completed_admitted true false) rfl rfl rfl
      (project_composes true false) rfl)
  have thirdB : step lastDuplicateOp ⟨introduced true false, 4#usize⟩ = ok (.Ok ⟨completed true false, 0#usize⟩) :=
    (step_success_iff _ _ _).mpr (duplicate_return true false 4#usize 0#usize 2#usize 23#usize rfl)
  refine ⟨by simp [introduceDuplicateSwap, runThree, runTwo, firstA, secondA, thirdA],
    by simp [directProjectDuplicate, runThree, runTwo, firstB, secondB, thirdB], rfl, rfl, ?_, ?_⟩
  · have first : step (introduce true false) ⟨initial, 3#usize⟩ = ok (.Ok ⟨introduced true false, 1#usize⟩) :=
      (step_success_iff _ _ _).mpr (introduce_return true false 3#usize 1#usize 0#usize 7#usize rfl)
    have second : step duplicateOp ⟨introduced true false, 1#usize⟩ = ok (.Err
        ⟨⟨introduced true false, 1#usize⟩, duplicateOp, .Composition 1#usize 11#usize (.Entries 1#usize 2#usize 1#usize)⟩) := by
      apply (step_refusal_iff _ _ _).mpr
      refine ⟨rfl, rfl, ?_⟩
      apply refusal_from_spending duplicate (introduced true false) (completed true false) 1#usize 1#usize
        11#usize _ rfl rfl rfl (duplicate_composes true false)
      simp [Model.Spending, Model.prefixCost, Model.literalCost, Model.valueCost, completed, vector2]
      rfl
    simp [introduceDuplicateSwap, runThree, runTwo, first, second]
  · have first : step directOp ⟨initial, 3#usize⟩ = ok (.Err
        ⟨⟨initial, 3#usize⟩, directOp, .Composition 0#usize 17#usize (.Entries 2#usize 2#usize 1#usize)⟩) := by
      apply (step_refusal_iff _ _ _).mpr
      refine ⟨rfl, rfl, ?_⟩
      apply refusal_from_spending (completed true false) initial (completed true false) 3#usize 0#usize
        17#usize _ rfl rfl rfl (direct_composes true false)
      simp [Model.Spending, Model.prefixCost, Model.literalCost, Model.valueCost, completed, vector2]
      rfl
    simp [directProjectDuplicate, runThree, runTwo, first]

end Minerva.Verification.VavTelescopeCommittedPrefixExamples

/-- info: 'Minerva.Verification.VavTelescopeCommittedPrefixExamples.introduced_terms' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeCommittedPrefixExamples.introduced_terms

/-- info: 'Minerva.Verification.VavTelescopeCommittedPrefixExamples.duplicate_matches' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeCommittedPrefixExamples.duplicate_matches

/-- info: 'Minerva.Verification.VavTelescopeCommittedPrefixExamples.initial_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeCommittedPrefixExamples.initial_admitted

/-- info: 'Minerva.Verification.VavTelescopeCommittedPrefixExamples.introduced_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeCommittedPrefixExamples.introduced_admitted

/-- info: 'Minerva.Verification.VavTelescopeCommittedPrefixExamples.duplicate_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeCommittedPrefixExamples.duplicate_admitted

/-- info: 'Minerva.Verification.VavTelescopeCommittedPrefixExamples.introduce_composes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeCommittedPrefixExamples.introduce_composes

/-- info: 'Minerva.Verification.VavTelescopeCommittedPrefixExamples.duplicate_composes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeCommittedPrefixExamples.duplicate_composes

/-- info: 'Minerva.Verification.VavTelescopeCommittedPrefixExamples.introduce_return' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeCommittedPrefixExamples.introduce_return

/-- info: 'Minerva.Verification.VavTelescopeCommittedPrefixExamples.duplicate_return' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeCommittedPrefixExamples.duplicate_return

/-- info: 'Minerva.Verification.VavTelescopeCommittedPrefixExamples.duplicate_refusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeCommittedPrefixExamples.duplicate_refusal

/-- info: 'Minerva.Verification.VavTelescopeCommittedPrefixExamples.budget_five_stops_at_duplicate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeCommittedPrefixExamples.budget_five_stops_at_duplicate

/-- info: 'Minerva.Verification.VavTelescopeCommittedPrefixExamples.budget_six_commits_duplicate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeCommittedPrefixExamples.budget_six_commits_duplicate

/-- info: 'Minerva.Verification.VavTelescopeCommittedPrefixExamples.retry_budget_five_without_credit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeCommittedPrefixExamples.retry_budget_five_without_credit

/-- info: 'Minerva.Verification.VavTelescopeCommittedPrefixExamples.retry_budget_five_with_credit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeCommittedPrefixExamples.retry_budget_five_with_credit

/-- info: 'Minerva.Verification.VavTelescopeCommittedPrefixExamples.equal_totals_different_first_refusals' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeCommittedPrefixExamples.equal_totals_different_first_refusals
