import Desc.Vave.RecordReturnWitness
import Desc.Vave.ContinuationSubstitution
import Vav.RecordRead

/-!
# Signed reads of the actual retained record

Read evidence retains the complete semantic record. First-stage stops retain
no record; continued executions admit reads after every classified tail outcome.
-/

open Aeneas Aeneas.Std Result affectio vav_core CategoryTheory
open MinervaOrder MinervaOrder.FutureEvidence FunctorToTypesSlice

namespace Desc.Vave.Continuation

variable {C : Type} [Category.{0} C]

noncomputable def Checked.readWitness {source : owned.continuation.Captured}
    (checked : Checked source) (world : C) (endpoint : vave.Endpoint) (index : Usize) :=
  ReturnObservation.value
    (Vav.RecordSigma.read (A := (Functor.const C).obj vave.Endpoint) index) world
    (Behavior.pure (checked.recordValue world endpoint))

def ReadRetained {source : owned.continuation.Captured} (checked : Checked source)
    (world : C) (index : Usize) (state : vave.continuation.State) : Prop :=
  match state with
  | .Continued endpoint _ =>
    ∃ (result : Option Bool)
      (witness : (ReturnDisplay.family (ReturnObservation.projection
        (Vav.RecordSigma.read (A := (Functor.const C).obj vave.Endpoint) index))).obj
          ⟨world, Behavior.pure (checked.recordValue world endpoint)⟩),
      checked.readWitness world endpoint index = Behavior.pure witness ∧
      witness.val.val.1 = checked.recordValue world endpoint ∧
      witness.val.val.2 = ok result ∧
      get_record (checked.binding endpoint).record index = ok result
  | _ => True

theorem read_retained {source : owned.continuation.Captured} (checked : Checked source)
    (world : C) (index : Usize) (state : vave.continuation.State) :
    ReadRetained checked world index state := by
  cases state with
  | NotStarted | Refused | Faulted => trivial
  | Continued endpoint tail =>
    obtain ⟨result, read⟩ := Vav.RecordSigma.read_returns (checked.recordValue world endpoint) index
    refine ⟨result, ⟨(ReturnObservation.annotate
      (Vav.RecordSigma.read (A := (Functor.const C).obj vave.Endpoint) index)).app world
        (checked.recordValue world endpoint), rfl⟩,
      ReturnObservation.value_pure _ _ _, rfl, read, ?_⟩
    exact (congrArg (fun observation : Vav.RecordSigma.Observation vave.Endpoint =>
      observation.get index) (checked.recordValue_observation world endpoint)).trans read

theorem run_read_return {source : owned.continuation.Captured} (checked : Checked source)
    (bit : Bool) {before : desc.Store} {origin : Claim} {frame : List Claim}
    (ready : Ready checked bit before origin frame) (world : C) (index : Usize) :
    ∃ state after,
      vave.continuation.Prepared.run (prepare source bit) before origin.handle =
        ok (⟨source, state⟩, after) ∧
      Derivation checked bit before origin frame ⟨source, state⟩ after ∧
      Authority before after origin frame ⟨source, state⟩ ∧
      after.trace.val = before.trace.val ++ events state ∧
      vave.continuation.Execution.outcome ⟨source, state⟩ = ok (outcome state) ∧
      RetainedReturn checked world state ∧ SignedRetained checked world state ∧
      ReadRetained checked world index state := by
  obtain ⟨state, after, call, derivation, authority, trace, outcome, retained, signed⟩ :=
    run_signed_return checked bit ready world
  exact ⟨state, after, call, derivation, authority, trace, outcome, retained, signed,
    read_retained checked world index state⟩

open Vav.Indexed

theorem substitute_read_return_of_returned {source : owned.continuation.Captured} (checked : Checked source)
    (parameters : Usize)
    (σ : Vav.Indexed.Substitution checked.record.declaration.«parameters».val parameters.val)
    (replacements : Slice term.Term) (entries : Vav.SubstitutionExecution.Replacements σ replacements)
    (program : owned.continuation.Program)
    (returned : substitute_owned_record source.program parameters replacements = ok (.Ok program))
    (world : C) (index : Usize) :
    admit_owned_record program.first program.argument program.template program.consumer
      program.«then» = ok (.Ok program) ∧
      ∀ (values : Env parameters.val) (captures : alloc.vec.Vec Bool),
        Vav.Evaluation.Captures values (alloc.vec.Vec.deref captures) →
        Vav.Evaluation.Captures (σ.inputs values) (alloc.vec.Vec.deref source.captures) →
        ∃ mappedChecked : Checked ⟨program, captures⟩,
          (∀ endpoint, HEq (mappedChecked.readWitness world endpoint index)
            (checked.readWitness world endpoint index)) ∧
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
              RetainedReturn mappedChecked world state ∧ SignedRetained mappedChecked world state ∧
              ReadRetained mappedChecked world index state := by
  obtain ⟨admitted, mapped⟩ := substitute_source_of_returned checked parameters σ replacements entries program returned
  refine ⟨admitted, ?_⟩
  intro values captures agree originalAgree
  obtain ⟨mappedChecked, _, _, readyMap, runMap, records⟩ := mapped values captures agree originalAgree
  refine ⟨mappedChecked, ?_, ?_⟩
  · intro endpoint
    unfold Checked.readWitness
    rw [records]
  · intro bit before origin frame ready
    obtain ⟨state, after, originalCall, _⟩ := run_read_return checked bit ready world index
    have mappedCall := (runMap bit ready.first before after origin.handle ⟨source, state⟩ originalCall).2
    obtain ⟨mappedState, mappedAfter, actualCall, derivation, authority, trace, outcome,
      retained, signed, reads⟩ :=
      run_read_return mappedChecked bit (readyMap bit before origin frame ready) world index
    have same := Result.ok.inj (mappedCall.symm.trans actualCall)
    have states : state = mappedState := congrArg (fun result => result.1.state) same
    have stores : after = mappedAfter := congrArg Prod.snd same
    subst mappedState
    subst mappedAfter
    exact ⟨state, after, originalCall, mappedCall, derivation, authority, trace, outcome, retained, signed, reads⟩


theorem substitute_read_return {source : owned.continuation.Captured} (checked : Checked source)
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
    (world : C) (index : Usize) :
    ∃ program,
      substitute_owned_record source.program parameters replacements = ok (.Ok program) ∧
      admit_owned_record source.program.first argument program.template source.program.consumer
        source.program.«then» = ok (.Ok program) ∧
      ∀ (values : Env parameters.val) (captures : alloc.vec.Vec Bool),
        Vav.Evaluation.Captures values (alloc.vec.Vec.deref captures) →
        Vav.Evaluation.Captures (σ.inputs values) (alloc.vec.Vec.deref source.captures) →
        ∃ mappedChecked : Checked ⟨program, captures⟩,
          (∀ endpoint, HEq (mappedChecked.readWitness world endpoint index)
            (checked.readWitness world endpoint index)) ∧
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
              RetainedReturn mappedChecked world state ∧ SignedRetained mappedChecked world state ∧
              ReadRetained mappedChecked world index state := by
  obtain ⟨program, substituted, admitted, _⟩ := substitute_source checked parameters
    targetBound σ replacements entries budgets conditionBudget bodyBudget argument selected
  exact ⟨program, substituted, admitted,
    (substitute_read_return_of_returned checked parameters σ replacements entries program substituted world index).2⟩

end Desc.Vave.Continuation

/-- info: 'Desc.Vave.Continuation.Checked.readWitness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.Checked.readWitness

/-- info: 'Desc.Vave.Continuation.ReadRetained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.ReadRetained

/-- info: 'Desc.Vave.Continuation.read_retained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.read_retained

/-- info: 'Desc.Vave.Continuation.run_read_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.run_read_return

/-- info: 'Desc.Vave.Continuation.substitute_read_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.substitute_read_return

/-- info: 'Desc.Vave.Continuation.substitute_read_return_of_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.substitute_read_return_of_returned
