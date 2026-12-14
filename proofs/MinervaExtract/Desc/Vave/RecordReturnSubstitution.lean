import Desc.Vave.ContinuationSubstitution
import Desc.Vave.RecordReturnWitness

/-!
# Source substitution preserves the signed retained return

The rebuilt source carries a fresh check and the same complete semantic record.
Actual successful substitution suffices with encoded replacements and compatible
captures. Construction budgets additionally guarantee that substitution succeeds.
-/

open Aeneas Aeneas.Std Result affectio vav_core CategoryTheory

namespace Desc.Vave.Continuation

open Vav.Indexed

variable {C : Type} [Category.{0} C]

theorem substitute_signed_return_of_returned {source : owned.continuation.Captured} (checked : Checked source)
    (parameters : Usize)
    (σ : Vav.Indexed.Substitution checked.record.declaration.«parameters».val parameters.val)
    (replacements : Slice term.Term) (entries : Vav.SubstitutionExecution.Replacements σ replacements)
    (program : owned.continuation.Program)
    (returned : substitute_owned_record source.program parameters replacements = ok (.Ok program))
    (world : C) :
    admit_owned_record program.first program.argument program.template program.consumer
      program.«then» = ok (.Ok program) ∧
      ∀ (values : Env parameters.val) (captures : alloc.vec.Vec Bool),
        Vav.Evaluation.Captures values (alloc.vec.Vec.deref captures) →
        Vav.Evaluation.Captures (σ.inputs values) (alloc.vec.Vec.deref source.captures) →
        ∃ mappedChecked : Checked ⟨program, captures⟩,
          (∀ endpoint, mappedChecked.returnWitness world endpoint = checked.returnWitness world endpoint) ∧
          ∀ bit before origin frame, Ready checked bit before origin frame →
            ∃ state after,
              vave.continuation.Prepared.run (prepare source bit) before origin.handle =
                ok (⟨source, state⟩, after) ∧
              vave.continuation.Prepared.run (prepare ⟨program, captures⟩ bit) before origin.handle =
                ok (⟨⟨program, captures⟩, state⟩, after) ∧
              Derivation mappedChecked bit before origin frame ⟨⟨program, captures⟩, state⟩ after ∧
              Authority before after origin frame ⟨⟨program, captures⟩, state⟩ ∧
              after.trace.val = before.trace.val ++ events state ∧
              vave.continuation.Execution.outcome ⟨⟨program, captures⟩, state⟩ = ok (outcome state) ∧
              RetainedReturn mappedChecked world state ∧ SignedRetained mappedChecked world state := by
  obtain ⟨admitted, mapped⟩ := substitute_source_of_returned checked parameters σ replacements entries program returned
  refine ⟨admitted, ?_⟩
  intro values captures agree originalAgree
  obtain ⟨mappedChecked, _, _, readyMap, runMap, records⟩ := mapped values captures agree originalAgree
  refine ⟨mappedChecked, ?_, ?_⟩
  · intro endpoint
    unfold Checked.returnWitness
    rw [records]
  · intro bit before origin frame ready
    obtain ⟨state, after, originalCall, _⟩ := run_signed_return checked bit ready world
    have mappedCall := (runMap bit ready.first before after origin.handle ⟨source, state⟩ originalCall).2
    obtain ⟨mappedState, mappedAfter, actualCall, derivation, authority, trace, outcome,
      retained, signed⟩ := run_signed_return mappedChecked bit (readyMap bit before origin frame ready) world
    have same := Result.ok.inj (mappedCall.symm.trans actualCall)
    have states : state = mappedState := congrArg (fun result => result.1.state) same
    have stores : after = mappedAfter := congrArg Prod.snd same
    subst mappedState
    subst mappedAfter
    exact ⟨state, after, originalCall, mappedCall, derivation, authority, trace, outcome, retained, signed⟩


theorem substitute_signed_return {source : owned.continuation.Captured} (checked : Checked source)
    (parameters : Usize) (targetBound : parameters.val ≤ 7)
    (σ : Vav.Indexed.Substitution checked.record.declaration.«parameters».val parameters.val)
    (replacements : Slice term.Term) (entries : Vav.SubstitutionExecution.Replacements σ replacements)
    (budgets : ∀ slot, Vav.SubstitutionPreflight.WithinBudget
      ((σ slot).substitute (fun index => .param index.succ)))
    (conditionBudget : Vav.SubstitutionPreflight.WithinBudget
      (checked.record.realized.checked.code.condition.substitute σ.lift))
    (bodyBudget : Vav.RecordSubstitution.WithinBudget (checked.record.entry.reindex σ.lift))
    (argument : owned.Pure)
    (selected : Vav.OwnedContinuation.mapArgument source.program.argument replacements = some argument)
    (world : C) :
    ∃ program,
      substitute_owned_record source.program parameters replacements = ok (.Ok program) ∧
      admit_owned_record source.program.first argument program.template source.program.consumer
        source.program.«then» = ok (.Ok program) ∧
      ∀ (values : Env parameters.val) (captures : alloc.vec.Vec Bool),
        Vav.Evaluation.Captures values (alloc.vec.Vec.deref captures) →
        Vav.Evaluation.Captures (σ.inputs values) (alloc.vec.Vec.deref source.captures) →
        ∃ mappedChecked : Checked ⟨program, captures⟩,
          (∀ endpoint, mappedChecked.returnWitness world endpoint = checked.returnWitness world endpoint) ∧
          ∀ bit before origin frame, Ready checked bit before origin frame →
            ∃ state after,
              vave.continuation.Prepared.run (prepare source bit) before origin.handle =
                ok (⟨source, state⟩, after) ∧
              vave.continuation.Prepared.run (prepare ⟨program, captures⟩ bit) before origin.handle =
                ok (⟨⟨program, captures⟩, state⟩, after) ∧
              Derivation mappedChecked bit before origin frame ⟨⟨program, captures⟩, state⟩ after ∧
              Authority before after origin frame ⟨⟨program, captures⟩, state⟩ ∧
              after.trace.val = before.trace.val ++ events state ∧
              vave.continuation.Execution.outcome ⟨⟨program, captures⟩, state⟩ = ok (outcome state) ∧
              RetainedReturn mappedChecked world state ∧ SignedRetained mappedChecked world state := by
  obtain ⟨program, substituted, admitted, _⟩ := substitute_source checked parameters
    targetBound σ replacements entries budgets conditionBudget bodyBudget argument selected
  exact ⟨program, substituted, admitted,
    (substitute_signed_return_of_returned checked parameters σ replacements entries program substituted world).2⟩

end Desc.Vave.Continuation

/-- info: 'Desc.Vave.Continuation.substitute_signed_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.substitute_signed_return

/-- info: 'Desc.Vave.Continuation.substitute_signed_return_of_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.substitute_signed_return_of_returned
