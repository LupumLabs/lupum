import Desc.Vave.RecordConsumer

/-! Formation and execution of the complete public-constructor caller. -/

open Aeneas Aeneas.Std Result affectio vav_core CategoryTheory
open Desc.Vave.Continuation

namespace Desc.Vave.Continuation.Caller

structure Inputs (request : vave.continuation.caller.Request) where
  declaration : assignment.Declaration
  view : declaration_quoted_assignment request.template.assignment = ok declaration
  scope : Fin 9
  realized : Vav.AssignmentRealization.Realizes
    request.template.assignment.condition.source.body scope declaration
  entry : Vav.Observation.Entry (declaration.«parameters».val + 1)
  body : Vav.RecordSource.Checked request.template.body entry
  code : Vav.Indexed.Term 2
  arity : request.nonempty.term.arity.val = 2
  encoded : Vav.Indexed.Encodes request.nonempty.term.body code
  quoted : quote_encoding request.nonempty.term request.nonempty.bytes = ok (.Ok request.nonempty)
  argumentScope : Vav.Owned.PureScoped request.template.assignment.«parameters».val request.argument
  values : Vav.Indexed.Env declaration.«parameters».val
  agree : Vav.Evaluation.Captures values (alloc.vec.Vec.deref request.captures)

structure Formation (request : vave.continuation.caller.Request) where
  consumer : record.continuation.Continuation
  program : owned.continuation.Program
  source : owned.continuation.Captured
  checked : Checked source
  consumerCall : admit_record_continuation request.empty request.nonempty = ok (.Ok consumer)
  programCall : admit_owned_record request.first request.argument request.template consumer
    request.«then» = ok (.Ok program)
  captureCall : capture_owned_record program request.captures = ok (.Ok source)

theorem Inputs.construct {request : vave.continuation.caller.Request} (inputs : Inputs request) :
    ∃ formation : Formation request, formation.checked.record.cases = ⟨request.empty, inputs.code⟩ := by
  obtain ⟨consumer, program, source, checked, consumerCall, programCall, captureCall, cases⟩ :=
    construct_consumer_source request.template inputs.declaration inputs.view inputs.scope
      inputs.realized inputs.entry inputs.body request.empty request.nonempty inputs.code
      inputs.arity inputs.encoded inputs.quoted request.first request.«then» request.argument
      inputs.argumentScope inputs.values request.captures inputs.agree
  exact ⟨⟨consumer, program, source, checked, consumerCall, programCall, captureCall⟩, cases⟩

theorem Formation.run_of_prepared {request : vave.continuation.caller.Request}
    (formation : Formation request) (slot : Option vave.continuation.Prepared)
    (before after : desc.Store) (owner : desc.Handle) (prepared : vave.continuation.Prepared)
    (execution : vave.continuation.Execution)
    (preparedCall : vave.continuation.Prepared.new formation.source = ok prepared)
    (runCall : vave.continuation.Prepared.run prepared before owner = ok (execution, after)) :
    vave.continuation.caller.run request slot before owner = ok (.Ok execution, some prepared, after) := by
  have consumerCall := formation.consumerCall
  have programCall := formation.programCall
  have captureCall := formation.captureCall
  change record.continuation.Continuation.new _ _ = _ at consumerCall
  change owned.continuation.Program.new _ _ _ _ _ = _ at programCall
  change owned.continuation.Program.capture _ _ = _ at captureCall
  simp only [vave.continuation.caller.run, vav.record.continuation.Continuation.new,
    vav.owned.continuation.Program.new, vav.owned.continuation.Program.capture,
    consumerCall, programCall, captureCall, preparedCall, runCall, bind_tc_ok]
  rfl

theorem consumer_refusal (request : vave.continuation.caller.Request)
    (slot : Option vave.continuation.Prepared) (store : desc.Store) (owner : desc.Handle)
    (error : record.continuation.ScopeError)
    (refused : admit_record_continuation request.empty request.nonempty = ok (.Err error)) :
    vave.continuation.caller.run request slot store owner = ok (.Err (.Consumer error), slot, store) := by
  change record.continuation.Continuation.new _ _ = _ at refused
  simp only [vave.continuation.caller.run, vav.record.continuation.Continuation.new, refused, bind_tc_ok]

theorem program_refusal (request : vave.continuation.caller.Request)
    (slot : Option vave.continuation.Prepared) (store : desc.Store) (owner : desc.Handle)
    (consumer : record.continuation.Continuation) (error : owned.continuation.Error)
    (admitted : admit_record_continuation request.empty request.nonempty = ok (.Ok consumer))
    (refused : admit_owned_record request.first request.argument request.template consumer
      request.«then» = ok (.Err error)) :
    vave.continuation.caller.run request slot store owner = ok (.Err (.Source error), slot, store) := by
  change record.continuation.Continuation.new _ _ = _ at admitted
  change owned.continuation.Program.new _ _ _ _ _ = _ at refused
  simp only [vave.continuation.caller.run, vav.record.continuation.Continuation.new,
    vav.owned.continuation.Program.new, admitted, refused, bind_tc_ok]

theorem capture_refusal (request : vave.continuation.caller.Request)
    (slot : Option vave.continuation.Prepared) (store : desc.Store) (owner : desc.Handle)
    (consumer : record.continuation.Continuation) (program : owned.continuation.Program)
    (error : owned.continuation.Error)
    (consumerCall : admit_record_continuation request.empty request.nonempty = ok (.Ok consumer))
    (programCall : admit_owned_record request.first request.argument request.template consumer
      request.«then» = ok (.Ok program))
    (refused : capture_owned_record program request.captures = ok (.Err error)) :
    vave.continuation.caller.run request slot store owner = ok (.Err (.Source error), slot, store) := by
  change record.continuation.Continuation.new _ _ = _ at consumerCall
  change owned.continuation.Program.new _ _ _ _ _ = _ at programCall
  change owned.continuation.Program.capture _ _ = _ at refused
  simp only [vave.continuation.caller.run, vav.record.continuation.Continuation.new,
    vav.owned.continuation.Program.new, vav.owned.continuation.Program.capture,
    consumerCall, programCall, refused, bind_tc_ok]

theorem Formation.run {C : Type} [Category.{0} C]
    {request : vave.continuation.caller.Request} (formation : Formation request)
    (bit : Bool) (slot : Option vave.continuation.Prepared)
    {before : desc.Store} {origin : Claim} {frame : List Claim}
    (ready : Ready formation.checked bit before origin frame) (world : C) :
    ∃ state after,
      vave.continuation.caller.run request slot before origin.handle =
        ok (.Ok ⟨formation.source, state⟩, some (prepare formation.source bit), after) ∧
      Derivation formation.checked bit before origin frame ⟨formation.source, state⟩ after ∧
      Authority before after origin frame ⟨formation.source, state⟩ ∧
      after.trace.val = before.trace.val ++ events state ∧
      vave.continuation.Execution.outcome ⟨formation.source, state⟩ = ok (outcome state) ∧
      RetainedReturn formation.checked world state ∧ SignedRetained formation.checked world state ∧
      ConsumerRetained formation.checked world state := by
  obtain ⟨state, after, runCall, post⟩ := run_consumer_return formation.checked bit ready world
  exact ⟨state, after, formation.run_of_prepared slot before after origin.handle _ _
    (prepare_eq formation.source bit ready.first) runCall, post⟩

theorem Inputs.run {C : Type} [Category.{0} C]
    {request : vave.continuation.caller.Request} (inputs : Inputs request) (world : C) :
    ∃ formation : Formation request, ∃ bit,
      formation.checked.record.cases = ⟨request.empty, inputs.code⟩ ∧
      first_captured_record formation.source = ok (formation.source.program.first, bit) ∧
      ∀ slot before origin frame, Ready formation.checked bit before origin frame →
        ∃ state after,
          vave.continuation.caller.run request slot before origin.handle =
            ok (.Ok ⟨formation.source, state⟩, some (prepare formation.source bit), after) ∧
          Derivation formation.checked bit before origin frame ⟨formation.source, state⟩ after ∧
          Authority before after origin frame ⟨formation.source, state⟩ ∧
          after.trace.val = before.trace.val ++ events state ∧
          vave.continuation.Execution.outcome ⟨formation.source, state⟩ = ok (outcome state) ∧
          RetainedReturn formation.checked world state ∧ SignedRetained formation.checked world state ∧
          ConsumerRetained formation.checked world state := by
  obtain ⟨formation, cases⟩ := inputs.construct
  obtain ⟨bit, first⟩ := Vav.OwnedContinuation.first_total formation.source
    formation.checked.scope formation.checked.count
  exact ⟨formation, bit, cases, first, fun slot _ _ _ ready => formation.run bit slot ready world⟩

def substituteRequest (request : vave.continuation.caller.Request)
    (program : owned.continuation.Program) (captures : alloc.vec.Vec Bool) :
    vave.continuation.caller.Request :=
  { request with
    template := program.template
    first := program.first
    argument := program.argument
    «then» := program.«then»
    captures := captures }

theorem Formation.consumer_eq {request : vave.continuation.caller.Request}
    (formation : Formation request) : formation.source.program.consumer = formation.consumer := by
  have program := (Vav.OwnedContinuation.admit_iff _ _ _ _ _ _).mp formation.programCall
  have captured := (Vav.OwnedContinuation.capture_iff _ _ _).mp formation.captureCall
  rw [captured.2, program.2]

/-- Admission supplies the substituted checking evidence; readiness transports separately. -/
theorem Formation.substitute_of_returned {C : Type} [Category.{0} C]
    {request : vave.continuation.caller.Request} (formation : Formation request)
    (parameters : Usize)
    (σ : Vav.Indexed.Substitution formation.checked.record.declaration.«parameters».val parameters.val)
    (replacements : Slice term.Term) (entries : Vav.SubstitutionExecution.Replacements σ replacements)
    (program : owned.continuation.Program)
    (returned : substitute_owned_record formation.source.program parameters replacements = ok (.Ok program))
    (values : Vav.Indexed.Env parameters.val) (captures : alloc.vec.Vec Bool)
    (agree : Vav.Evaluation.Captures values (alloc.vec.Vec.deref captures))
    (originalAgree : Vav.Evaluation.Captures (σ.inputs values)
      (alloc.vec.Vec.deref formation.source.captures)) (world : C) :
    ∃ mapped : Formation (substituteRequest request program captures),
      mapped.source = ⟨program, captures⟩ ∧
      mapped.checked.record.cases = formation.checked.record.cases ∧
      (∀ endpoint, mapped.checked.recordValue world endpoint =
        formation.checked.recordValue world endpoint) ∧
      (∀ endpoint, HEq (mapped.checked.consumerWitness world endpoint)
        (formation.checked.consumerWitness world endpoint)) ∧
      ∀ bit slot mappedSlot before origin frame,
        Ready formation.checked bit before origin frame →
        ∃ state after,
          vave.continuation.caller.run request slot before origin.handle =
            ok (.Ok ⟨formation.source, state⟩, some (prepare formation.source bit), after) ∧
          vave.continuation.caller.run (substituteRequest request program captures)
              mappedSlot before origin.handle =
            ok (.Ok ⟨mapped.source, state⟩, some (prepare mapped.source bit), after) ∧
          Derivation mapped.checked bit before origin frame ⟨mapped.source, state⟩ after ∧
          Authority before after origin frame ⟨mapped.source, state⟩ ∧
          after.trace.val = before.trace.val ++ events state ∧
          vave.continuation.Execution.outcome ⟨mapped.source, state⟩ = ok (outcome state) ∧
          RetainedReturn mapped.checked world state ∧ SignedRetained mapped.checked world state ∧
          ConsumerRetained mapped.checked world state := by
  obtain ⟨admitted, mapping⟩ := substitute_source_of_returned formation.checked parameters σ
    replacements entries program returned
  obtain ⟨checked, _, _, readyMap, runMap, records⟩ := mapping values captures agree originalAgree
  have originalParameters : formation.checked.record.declaration.«parameters» =
      formation.source.program.template.assignment.«parameters» :=
    (congrArg assignment.Declaration.«parameters» (Result.ok.inj formation.checked.record.view)).symm
  have scope : Vav.Owned.PureScoped formation.checked.record.declaration.«parameters».val
      formation.source.program.argument := by
    simpa only [originalParameters] using formation.checked.scope
  obtain ⟨_, _, _, _, shape⟩ :=
    (Vav.OwnedContinuation.substitute_accepted_iff formation.source.program scope parameters
      replacements entries.count program).mp returned
  have consumerEq : program.consumer = formation.source.program.consumer := by rw [shape]
  let mapped : Formation (substituteRequest request program captures) :=
    { consumer := program.consumer
      program
      source := ⟨program, captures⟩
      checked
      consumerCall := by simpa only [substituteRequest, consumerEq, formation.consumer_eq] using formation.consumerCall
      programCall := admitted
      captureCall := checked.captured }
  have sameCases : mapped.checked.record.cases = formation.checked.record.cases :=
    Vav.RecordContinuation.Realizes.unique
      (consumerEq ▸ checked.record.selector) formation.checked.record.selector
  refine ⟨mapped, rfl, sameCases, records world, ?_, ?_⟩
  · intro endpoint
    unfold Checked.consumerWitness
    rw [sameCases, records]
  · intro bit slot mappedSlot before origin frame ready
    obtain ⟨state, after, originalCall, _⟩ := run_consumer_return formation.checked bit ready world
    have mappedCall := (runMap bit ready.first before after origin.handle ⟨formation.source, state⟩ originalCall).2
    obtain ⟨mappedState, mappedAfter, actualCall, post⟩ :=
      run_consumer_return checked bit (readyMap bit before origin frame ready) world
    have same := Result.ok.inj (mappedCall.symm.trans actualCall)
    have states : state = mappedState := congrArg (fun result => result.1.state) same
    have stores : after = mappedAfter := congrArg Prod.snd same
    subst mappedState
    subst mappedAfter
    exact ⟨state, after,
      formation.run_of_prepared slot before after origin.handle _ _
        (prepare_eq formation.source bit ready.first) originalCall,
      mapped.run_of_prepared mappedSlot before after origin.handle _ _
        (prepare_eq mapped.source bit (readyMap bit before origin frame ready).first) mappedCall,
      post⟩

end Desc.Vave.Continuation.Caller

/-- info: 'Desc.Vave.Continuation.Caller.Inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.Caller.Inputs

/-- info: 'Desc.Vave.Continuation.Caller.Formation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.Caller.Formation

/-- info: 'Desc.Vave.Continuation.Caller.Inputs.construct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.Caller.Inputs.construct

/-- info: 'Desc.Vave.Continuation.Caller.Formation.run_of_prepared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.Caller.Formation.run_of_prepared

/-- info: 'Desc.Vave.Continuation.Caller.consumer_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.Caller.consumer_refusal

/-- info: 'Desc.Vave.Continuation.Caller.program_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.Caller.program_refusal

/-- info: 'Desc.Vave.Continuation.Caller.capture_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.Caller.capture_refusal

/-- info: 'Desc.Vave.Continuation.Caller.Formation.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.Caller.Formation.run

/-- info: 'Desc.Vave.Continuation.Caller.Inputs.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.Caller.Inputs.run

/-- info: 'Desc.Vave.Continuation.Caller.substituteRequest' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.Caller.substituteRequest

/-- info: 'Desc.Vave.Continuation.Caller.Formation.consumer_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.Caller.Formation.consumer_eq

/-- info: 'Desc.Vave.Continuation.Caller.Formation.substitute_of_returned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.Caller.Formation.substitute_of_returned
