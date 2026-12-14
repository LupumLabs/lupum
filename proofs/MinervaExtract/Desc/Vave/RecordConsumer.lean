import Desc.Vave.RecordReturnWitness
import Desc.Vave.ContinuationSubstitution
import Vav.RecordConsumer

/-!
# Signed selection of the actual continuation tail

The checked consumer annotates its producer record with the Boolean used by
the generated dispatcher. First-stage stops retain no consumer witness.
-/

open Aeneas Aeneas.Std Result affectio vav_core CategoryTheory
open MinervaOrder MinervaOrder.FutureEvidence FunctorToTypesSlice

namespace Desc.Vave.Continuation

variable {C : Type} [Category.{0} C]

theorem construct_consumer_source (template : record.Program)
    (declaration : assignment.Declaration)
    (view : declaration_quoted_assignment template.assignment = ok declaration)
    (scope : Fin 9)
    (realized : Vav.AssignmentRealization.Realizes template.assignment.condition.source.body scope declaration)
    (entry : Vav.Observation.Entry (declaration.«parameters».val + 1))
    (body : Vav.RecordSource.Checked template.body entry)
    (empty : Bool) (quotation : encoding.Quotation) (code : Vav.Indexed.Term 2)
    (arity : quotation.term.arity.val = 2)
    (encoded : Vav.Indexed.Encodes quotation.term.body code)
    (quoted : quote_encoding quotation.term quotation.bytes = ok (.Ok quotation))
    (first tail : owned.Operation) (argument : owned.Pure)
    (argumentScope : Vav.Owned.PureScoped template.assignment.«parameters».val argument)
    (values : Vav.Indexed.Env declaration.«parameters».val) (captures : alloc.vec.Vec Bool)
    (agree : Vav.Evaluation.Captures values (alloc.vec.Vec.deref captures)) :
    ∃ consumer program source, ∃ checked : Checked source,
      admit_record_continuation empty quotation = ok (.Ok consumer) ∧
      admit_owned_record first argument template consumer tail = ok (.Ok program) ∧
      capture_owned_record program captures = ok (.Ok source) ∧
      checked.record.cases = ⟨empty, code⟩ := by
  obtain ⟨consumer, admittedConsumer, selector⟩ :=
    Vav.RecordContinuation.construct empty quotation code arity encoded quoted
  let program : owned.continuation.Program := ⟨first, argument, template, consumer, tail⟩
  let source : owned.continuation.Captured := ⟨program, captures⟩
  have parameters : declaration.«parameters» = template.assignment.«parameters» :=
    (congrArg assignment.Declaration.«parameters» (Result.ok.inj view)).symm
  have count : captures.val.length = program.template.assignment.«parameters».val :=
    agree.count.trans (congrArg UScalar.val parameters)
  have captured : capture_owned_record program captures = ok (.Ok source) :=
    (Vav.OwnedContinuation.capture_iff _ _ _).mpr ⟨count, rfl⟩
  let checkedRecord : Record.Checked template consumer :=
    ⟨declaration, view, scope, realized, entry, body, ⟨empty, code⟩, selector⟩
  let checked : Checked source := ⟨checkedRecord, values, agree, captured, argumentScope⟩
  exact ⟨consumer, program, source, checked, admittedConsumer,
    (Vav.OwnedContinuation.admit_iff _ _ _ _ _ _).mpr ⟨argumentScope, rfl⟩, captured, rfl⟩

theorem Checked.recordValue_consumer {source : owned.continuation.Captured}
    (checked : Checked source) (world : C) (endpoint : vave.Endpoint) :
    (Vav.RecordSigma.consumer checked.record.cases).app world (checked.recordValue world endpoint) =
      (checked.binding endpoint).bit := rfl

noncomputable def Checked.consumerWitness {source : owned.continuation.Captured}
    (checked : Checked source) (world : C) (endpoint : vave.Endpoint) :=
  ReturnObservation.value
    (Vav.RecordSigma.consumer (A := (Functor.const C).obj vave.Endpoint) checked.record.cases) world
    (Behavior.pure (checked.recordValue world endpoint))

def ConsumerRetained {source : owned.continuation.Captured} (checked : Checked source)
    (world : C) (state : vave.continuation.State) : Prop :=
  match state with
  | .Continued endpoint _ =>
    ∃ witness : (ReturnDisplay.family (ReturnObservation.projection
        (Vav.RecordSigma.consumer (A := (Functor.const C).obj vave.Endpoint) checked.record.cases))).obj
          ⟨world, Behavior.pure (checked.recordValue world endpoint)⟩,
      checked.consumerWitness world endpoint = Behavior.pure witness ∧
      witness.val.val.1 = checked.recordValue world endpoint ∧
      witness.val.val.2 = (checked.binding endpoint).bit ∧
      apply_record_continuation source.program.consumer (checked.binding endpoint).record =
        ok witness.val.val.2 ∧
      vav.owned.continuation.Captured.select source endpoint (cursorReadout endpoint) =
        ok witness.val.val.2
  | _ => True

theorem consumer_retained {source : owned.continuation.Captured} (checked : Checked source)
    (world : C) (state : vave.continuation.State) : ConsumerRetained checked world state := by
  cases state with
  | NotStarted | Refused | Faulted => trivial
  | Continued endpoint tail =>
    refine ⟨⟨(ReturnObservation.annotate
      (Vav.RecordSigma.consumer (A := (Functor.const C).obj vave.Endpoint) checked.record.cases)).app world
        (checked.recordValue world endpoint), rfl⟩,
      ReturnObservation.value_pure _ _ _, rfl, checked.recordValue_consumer world endpoint, ?_, ?_⟩
    · exact (checked.binding endpoint).selected
    · exact selection_eq source endpoint checked.count (checked.binding endpoint)

theorem Derivation.consumer_tail {source : owned.continuation.Captured} {checked : Checked source}
    {bit : Bool} {before after : desc.Store} {origin : Claim} {frame : List Claim}
    {endpoint : vave.Endpoint} {tail : core.result.Result vave.Invocation desc.Refusal}
    (derivation : Derivation checked bit before origin frame ⟨source, .Continued endpoint tail⟩ after)
    (world : C) :
    ∃ middle,
      desc.Store.run before (Source.request source.program.first bit).program origin.handle
        (Slice.new Bool) = ok (.Ok (endpointOutcome endpoint .Ok, some endpoint.owner), middle) ∧
      desc.Store.run middle (Source.request source.program.«then»
        ((Vav.RecordSigma.consumer checked.record.cases).app world
          (checked.recordValue world endpoint))).program endpoint.owner (Slice.new Bool) =
        ok (invocationResultRaw tail, after) := by
  cases derivation with
  | continued endpoint middle tail after firstCall firstPost tailCall tailPost =>
      exact ⟨middle, firstCall, tailCall⟩

theorem run_consumer_return {source : owned.continuation.Captured} (checked : Checked source)
    (bit : Bool) {before : desc.Store} {origin : Claim} {frame : List Claim}
    (ready : Ready checked bit before origin frame) (world : C) :
    ∃ state after,
      vave.continuation.Prepared.run (prepare source bit) before origin.handle =
        ok (⟨source, state⟩, after) ∧
      Derivation checked bit before origin frame ⟨source, state⟩ after ∧
      Authority before after origin frame ⟨source, state⟩ ∧
      after.trace.val = before.trace.val ++ events state ∧
      vave.continuation.Execution.outcome ⟨source, state⟩ = ok (outcome state) ∧
      RetainedReturn checked world state ∧ SignedRetained checked world state ∧
      ConsumerRetained checked world state := by
  obtain ⟨state, after, call, derivation, authority, trace, outcome, retained, signed⟩ :=
    run_signed_return checked bit ready world
  exact ⟨state, after, call, derivation, authority, trace, outcome, retained, signed,
    consumer_retained checked world state⟩

theorem prepare_consumer_return {source : owned.continuation.Captured} (checked : Checked source)
    (bit : Bool) {before : desc.Store} {origin : Claim} {frame : List Claim}
    (ready : Ready checked bit before origin frame) (world : C) :
    ∃ prepared state after,
      vave.continuation.Prepared.new source = ok prepared ∧
      vave.continuation.Prepared.run prepared before origin.handle = ok (⟨source, state⟩, after) ∧
      Derivation checked bit before origin frame ⟨source, state⟩ after ∧
      Authority before after origin frame ⟨source, state⟩ ∧
      after.trace.val = before.trace.val ++ events state ∧
      vave.continuation.Execution.outcome ⟨source, state⟩ = ok (outcome state) ∧
      RetainedReturn checked world state ∧ SignedRetained checked world state ∧
      ConsumerRetained checked world state := by
  obtain ⟨state, after, run, post⟩ := run_consumer_return checked bit ready world
  exact ⟨prepare source bit, state, after, prepare_eq source bit ready.first, run, post⟩

open Vav.Indexed

theorem substitute_consumer_return_of_returned {source : owned.continuation.Captured} (checked : Checked source)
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
          mappedChecked.record.cases = checked.record.cases ∧
          (∀ endpoint, HEq (mappedChecked.consumerWitness world endpoint)
            (checked.consumerWitness world endpoint)) ∧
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
              ConsumerRetained mappedChecked world state := by
  obtain ⟨admitted, mapped⟩ := substitute_source_of_returned checked parameters σ replacements entries program returned
  have originalParameters : checked.record.declaration.«parameters» =
      source.program.template.assignment.«parameters» :=
    (congrArg assignment.Declaration.«parameters» (Result.ok.inj checked.record.view)).symm
  have scope : Vav.Owned.PureScoped checked.record.declaration.«parameters».val
      source.program.argument := by simpa only [originalParameters] using checked.scope
  obtain ⟨_, _, _, _, shape⟩ :=
    (Vav.OwnedContinuation.substitute_accepted_iff source.program scope parameters replacements
      entries.count program).mp returned
  have consumerEq : program.consumer = source.program.consumer := by rw [shape]
  refine ⟨admitted, ?_⟩
  intro values captures agree originalAgree
  obtain ⟨mappedChecked, _, _, readyMap, runMap, records⟩ := mapped values captures agree originalAgree
  have sameCases : mappedChecked.record.cases = checked.record.cases :=
    Vav.RecordContinuation.Realizes.unique
      (consumerEq ▸ mappedChecked.record.selector) checked.record.selector
  refine ⟨mappedChecked, sameCases, ?_, ?_⟩
  · intro endpoint
    unfold Checked.consumerWitness
    rw [sameCases, records]
  · intro bit before origin frame ready
    obtain ⟨state, after, originalCall, _⟩ := run_consumer_return checked bit ready world
    have mappedCall := (runMap bit ready.first before after origin.handle ⟨source, state⟩ originalCall).2
    obtain ⟨mappedState, mappedAfter, actualCall, derivation, authority, trace, outcome,
      retained, signed, consumer⟩ :=
      run_consumer_return mappedChecked bit (readyMap bit before origin frame ready) world
    have same := Result.ok.inj (mappedCall.symm.trans actualCall)
    have states : state = mappedState := congrArg (fun result => result.1.state) same
    have stores : after = mappedAfter := congrArg Prod.snd same
    subst mappedState
    subst mappedAfter
    exact ⟨state, after, originalCall, mappedCall, derivation, authority, trace, outcome,
      retained, signed, consumer⟩


theorem substitute_consumer_return {source : owned.continuation.Captured} (checked : Checked source)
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
          mappedChecked.record.cases = checked.record.cases ∧
          (∀ endpoint, HEq (mappedChecked.consumerWitness world endpoint)
            (checked.consumerWitness world endpoint)) ∧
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
              ConsumerRetained mappedChecked world state := by
  obtain ⟨program, substituted, admitted, _⟩ := substitute_source checked parameters
    targetBound σ replacements entries budgets conditionBudget bodyBudget argument selected
  exact ⟨program, substituted, admitted,
    (substitute_consumer_return_of_returned checked parameters σ replacements entries program substituted world).2⟩

end Desc.Vave.Continuation

/-- info: 'Desc.Vave.Continuation.Checked.recordValue_consumer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.Checked.recordValue_consumer

/-- info: 'Desc.Vave.Continuation.Checked.consumerWitness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.Checked.consumerWitness

/-- info: 'Desc.Vave.Continuation.ConsumerRetained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.ConsumerRetained

/-- info: 'Desc.Vave.Continuation.consumer_retained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.consumer_retained

/-- info: 'Desc.Vave.Continuation.Derivation.consumer_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.Derivation.consumer_tail

/-- info: 'Desc.Vave.Continuation.run_consumer_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.run_consumer_return

/-- info: 'Desc.Vave.Continuation.substitute_consumer_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.substitute_consumer_return

/-- info: 'Desc.Vave.Continuation.construct_consumer_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.construct_consumer_source

/-- info: 'Desc.Vave.Continuation.prepare_consumer_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.prepare_consumer_return

/-- info: 'Desc.Vave.Continuation.substitute_consumer_return_of_returned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.substitute_consumer_return_of_returned
