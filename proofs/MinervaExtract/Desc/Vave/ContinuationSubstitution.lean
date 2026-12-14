import Desc.Vave.RecordAggregate
import Vav.OwnedContinuationSubstitution

/-! Source substitution preserves actual returns, retained records, and every compiled stop. -/

open Aeneas Aeneas.Std Result affectio vav_core CategoryTheory

namespace Desc.Vave.Continuation

open Vav.Indexed

theorem run_state_congr (source mapped : owned.continuation.Captured) (bit : Bool)
    (first : source.program.first = mapped.program.first)
    (tail : source.program.«then» = mapped.program.«then»)
    (selection : ∀ endpoint,
      vav.owned.continuation.Captured.select source endpoint (cursorReadout endpoint) =
        vav.owned.continuation.Captured.select mapped endpoint (cursorReadout endpoint))
    (before : desc.Store) (owner : desc.Handle) :
    vave.continuation.Prepared.run_state (prepare source bit) before owner =
      vave.continuation.Prepared.run_state (prepare mapped bit) before owner := by
  simp only [vave.continuation.Prepared.run_state, prepare, first, tail, cursor_readout, bind_tc_ok]
  simp_rw [selection]

theorem run_congr (source mapped : owned.continuation.Captured) (bit : Bool)
    (first : source.program.first = mapped.program.first)
    (tail : source.program.«then» = mapped.program.«then»)
    (selection : ∀ endpoint,
      vav.owned.continuation.Captured.select source endpoint (cursorReadout endpoint) =
        vav.owned.continuation.Captured.select mapped endpoint (cursorReadout endpoint))
    (before after : desc.Store) (owner : desc.Handle) (result : vave.continuation.Execution)
    (returned : vave.continuation.Prepared.run (prepare source bit) before owner = ok (result, after)) :
    vave.continuation.Prepared.run (prepare mapped bit) before owner =
      ok ({ result with source := mapped }, after) := by
  unfold vave.continuation.Prepared.run at returned ⊢
  rw [← run_state_congr source mapped bit first tail selection before owner]
  cases computed : vave.continuation.Prepared.run_state (prepare source bit) before owner with
  | fail error => simp [computed] at returned
  | div => simp [computed] at returned
  | ok pair =>
    rcases pair with ⟨state, store⟩
    rw [computed] at returned
    simp only [bind_tc_ok] at returned
    obtain ⟨rfl, rfl⟩ := returned
    rfl

theorem capture_count_of_binding {W : Type} (program : record.Program) (witness : W)
    (readout : Bool) (captures : Slice Bool) (record : record.Record W)
    (bound : bind_record program witness readout captures = ok (.Ok record)) :
    captures.val.length = program.assignment.«parameters».val := by
  by_contra different
  have refused := Vav.RecordBinding.bind_captures program witness readout captures different
  rw [bound] at refused
  cases refused

/-- The producer is already closed by preparation; substitution acts on its record captures. -/
theorem substitute_continued {source : owned.continuation.Captured}
    (checked : Checked source) (producerBit : Bool)
    (producer : first_captured_record source = ok (source.program.first, producerBit))
    (parameters : Usize) (targetBound : parameters.val ≤ 7)
    (σ : Vav.Indexed.Substitution checked.record.declaration.«parameters».val parameters.val)
    (replacements : Slice term.Term) (entries : Vav.SubstitutionExecution.Replacements σ replacements)
    (budgets : ∀ slot, Vav.SubstitutionPreflight.WithinBudget
      ((σ slot).substitute (fun index => .param index.succ)))
    (conditionBudget : Vav.SubstitutionPreflight.WithinBudget
      (checked.record.realized.checked.code.condition.substitute σ.lift))
    (bodyBudget : Vav.RecordSubstitution.WithinBudget (checked.record.entry.reindex σ.lift)) :
    vave.continuation.Prepared.new source = ok (prepare source producerBit) ∧
    ∃ output, substitute_record source.program.template parameters replacements = ok (.Ok output) ∧
      ∀ (endpoint : vave.Endpoint) (values : Env parameters.val) (captures : alloc.vec.Vec Bool),
        Vav.Evaluation.Captures values (alloc.vec.Vec.deref captures) →
        Vav.Evaluation.Captures (σ.inputs values) (alloc.vec.Vec.deref source.captures) →
        ∃ mapped : owned.continuation.Captured,
          admit_owned_record source.program.first (.Constant producerBit) output source.program.consumer
            source.program.«then» = ok (.Ok mapped.program) ∧
          capture_owned_record mapped.program captures = ok (.Ok mapped) ∧
          first_captured_record mapped = ok (source.program.first, producerBit) ∧
          vave.continuation.Prepared.new mapped = ok (prepare mapped producerBit) ∧
          ∀ (before middle after : desc.Store) (origin : desc.Handle)
            (tail : core.result.Result vave.Invocation desc.Refusal),
            vave.invoke before (Source.primitive source.program.first producerBit) origin =
              ok (.Ok (.Returned endpoint), middle) →
            vave.invoke middle (Source.primitive source.program.«then» (checked.binding endpoint).bit)
              endpoint.owner = ok (tail, after) →
            vave.continuation.Prepared.run (prepare source producerBit) before origin =
              ok (⟨source, .Continued endpoint tail⟩, after) ∧
            vave.continuation.Prepared.run (prepare mapped producerBit) before origin =
              ok (⟨mapped, .Continued endpoint tail⟩, after) ∧
            ∃ result,
              vave.continuation.Retained.record ⟨mapped, endpoint⟩ = ok result ∧
              result.label = (checked.binding endpoint).record.label ∧
              result.witness = (checked.binding endpoint).record.witness ∧
              result.length = (checked.binding endpoint).record.length ∧
              ∀ index, get_record result index = get_record (checked.binding endpoint).record index := by
  obtain ⟨output, substituted, interpreted⟩ := Vav.RecordContinuation.substitute_interprets
    source.program.consumer checked.record.cases checked.record.selector source.program.template
    checked.record.declaration checked.record.view checked.record.realized checked.record.entry checked.record.body
    parameters targetBound σ replacements entries budgets conditionBudget bodyBudget
  refine ⟨prepare_eq source producerBit producer, output, substituted, ?_⟩
  intro endpoint values captures agree originalAgree
  obtain ⟨result, bound, selected, label, witness, length, elements⟩ :=
    interpreted vave.Endpoint endpoint (cursorReadout endpoint) values (alloc.vec.Vec.deref captures) agree
  obtain ⟨oldBit, oldLabel, oldWitness, oldLength, oldElements⟩ :=
    Record.binding_interprets checked.record endpoint (σ.inputs values) _ originalAgree (checked.binding endpoint)
  let mapped : owned.continuation.Captured :=
    ⟨⟨source.program.first, .Constant producerBit, output, source.program.consumer, source.program.«then»⟩, captures⟩
  have count := capture_count_of_binding output endpoint (cursorReadout endpoint) _ result bound
  let binding : Record.Binding output source.program.consumer endpoint (alloc.vec.Vec.deref captures) :=
    ⟨result, (checked.binding endpoint).bit, (Record.bind_eq endpoint output _).trans bound,
      by simpa only [oldBit] using selected⟩
  refine ⟨mapped, rfl, (Vav.OwnedContinuation.capture_iff _ _ _).mpr ⟨count, rfl⟩, rfl,
    prepare_eq mapped producerBit rfl, ?_⟩
  intro before middle after origin tail firstCall tailCall
  refine ⟨run_continued source producerBit checked.count endpoint (checked.binding endpoint)
    before middle after origin tail firstCall tailCall,
    run_continued mapped producerBit count endpoint binding before middle after origin tail
    firstCall tailCall, result, (retained_record mapped endpoint count binding tail).2,
    label.trans oldLabel.symm, witness.trans oldWitness.symm,
    UScalar.eq_of_val_eq (length.trans oldLength.symm), ?_⟩
  intro index
  exact (elements index).trans (oldElements index).symm

/-- Source substitution preserves the complete semantic record, readiness, and execution. -/
theorem substitute_source_of_record_returned {source : owned.continuation.Captured} (checked : Checked source)
    (parameters : Usize)
    (σ : Vav.Indexed.Substitution checked.record.declaration.«parameters».val parameters.val)
    (replacements : Slice term.Term) (entries : Vav.SubstitutionExecution.Replacements σ replacements)
    (output : record.Program)
    (substituted : substitute_record source.program.template parameters replacements = ok (.Ok output))
    (argument : owned.Pure)
    (selected : Vav.OwnedContinuation.mapArgument source.program.argument replacements = some argument) :
    ∃ program,
      substitute_owned_record source.program parameters replacements = ok (.Ok program) ∧
      admit_owned_record source.program.first argument program.template source.program.consumer
        source.program.«then» = ok (.Ok program) ∧
      ∀ (values : Env parameters.val) (captures : alloc.vec.Vec Bool),
        Vav.Evaluation.Captures values (alloc.vec.Vec.deref captures) →
        Vav.Evaluation.Captures (σ.inputs values) (alloc.vec.Vec.deref source.captures) →
        ∃ mappedChecked : Checked ⟨program, captures⟩,
          first_captured_record ⟨program, captures⟩ = first_captured_record source ∧
          (∀ endpoint,
            (mappedChecked.binding endpoint).bit = (checked.binding endpoint).bit ∧
            (mappedChecked.binding endpoint).record.label = (checked.binding endpoint).record.label ∧
            (mappedChecked.binding endpoint).record.witness = (checked.binding endpoint).record.witness ∧
            (mappedChecked.binding endpoint).record.length = (checked.binding endpoint).record.length ∧
            ∀ index, get_record (mappedChecked.binding endpoint).record index =
              get_record (checked.binding endpoint).record index) ∧
          (∀ bit before origin frame, Ready checked bit before origin frame →
            Ready mappedChecked bit before origin frame) ∧
          (∀ (bit : Bool) (_producer : first_captured_record source = ok (source.program.first, bit))
            (before after : desc.Store) (owner : desc.Handle) (result : vave.continuation.Execution),
            vave.continuation.Prepared.run (prepare source bit) before owner = ok (result, after) →
            vave.continuation.Prepared.new ⟨program, captures⟩ = ok (prepare ⟨program, captures⟩ bit) ∧
            vave.continuation.Prepared.run (prepare ⟨program, captures⟩ bit) before owner =
              ok ({ result with source := ⟨program, captures⟩ }, after)) ∧
          (∀ {C : Type} [Category.{0} C] (world : C) (endpoint : vave.Endpoint),
            mappedChecked.recordValue world endpoint = checked.recordValue world endpoint) := by
  obtain ⟨outputScope, declaration, outputView, outputRealized,
    outputParameters, _, bodyChecked, assignmentCall⟩ := Vav.RecordAdmission.substitute_checked
      source.program.template checked.record.declaration checked.record.view
      checked.record.realized.checked.code.condition
      (Vav.SubstitutionExecution.checked_code_encodes checked.record.realized.checked)
      checked.record.entry checked.record.body.encoding parameters σ replacements entries output substituted
  have targetBound : parameters.val ≤ 7 := by
    have bound := outputRealized.checked.parameters_bound
    rw [outputParameters] at bound
    omega
  have interpreted := Vav.RecordContinuation.substitute_interprets_of_returned
    source.program.consumer checked.record.cases checked.record.selector source.program.template
    checked.record.declaration checked.record.view checked.record.realized checked.record.entry checked.record.body
    parameters σ replacements entries output substituted
  subst parameters
  have originalParameters : checked.record.declaration.«parameters» =
      source.program.template.assignment.«parameters» :=
    (congrArg assignment.Declaration.«parameters» (Result.ok.inj checked.record.view)).symm
  have newParameters : declaration.«parameters» = output.assignment.«parameters» :=
    (congrArg assignment.Declaration.«parameters» (Result.ok.inj outputView)).symm
  have originalScope : Vav.Owned.PureScoped checked.record.declaration.«parameters».val
      source.program.argument := by simpa only [originalParameters] using checked.scope
  have mappedScope := Vav.OwnedContinuation.mapped_scoped targetBound σ replacements entries
    source.program.argument originalScope argument selected
  let program : owned.continuation.Program := { source.program with argument, template := output }
  have mappedScopeAtTemplate : Vav.Owned.PureScoped program.template.assignment.«parameters».val program.argument := by
    simpa only [program, ← newParameters] using mappedScope
  have sourceCall : substitute_owned_record source.program declaration.«parameters» replacements =
      ok (.Ok program) := by
    rw [Vav.OwnedContinuation.substitute_eq source.program originalScope _ replacements entries.count output substituted,
      selected]
  refine ⟨program, sourceCall, (Vav.OwnedContinuation.admit_iff _ _ _ _ _ _).mpr ⟨mappedScopeAtTemplate, rfl⟩, ?_⟩
  intro values captures agree originalAgree
  let mapped : owned.continuation.Captured := ⟨program, captures⟩
  have count : captures.val.length = program.template.assignment.«parameters».val := by
    simpa only [program, ← newParameters, alloc.vec.Vec.deref] using agree.count
  let mappedRecord : Record.Checked program.template program.consumer :=
    ⟨declaration, outputView, outputScope, outputRealized, _, bodyChecked,
      checked.record.cases, checked.record.selector⟩
  let mappedChecked : Checked mapped :=
    ⟨mappedRecord, values, agree, (Vav.OwnedContinuation.capture_iff _ _ _).mpr ⟨count, rfl⟩, mappedScopeAtTemplate⟩
  have mappedFirst : first_captured_record mapped = first_captured_record source :=
    (Vav.OwnedContinuation.substitute_first source.program originalScope _ targetBound σ replacements
      entries output substituted argument selected values captures source.captures agree originalAgree).2
  have bindings (endpoint : vave.Endpoint) :
      (mappedChecked.binding endpoint).bit = (checked.binding endpoint).bit ∧
      (mappedChecked.binding endpoint).record.label = (checked.binding endpoint).record.label ∧
      (mappedChecked.binding endpoint).record.witness = (checked.binding endpoint).record.witness ∧
      (mappedChecked.binding endpoint).record.length = (checked.binding endpoint).record.length ∧
      ∀ index, get_record (mappedChecked.binding endpoint).record index =
        get_record (checked.binding endpoint).record index := by
    obtain ⟨result, bound, bit, label, witness, length, elements⟩ :=
      interpreted vave.Endpoint endpoint (cursorReadout endpoint) values (alloc.vec.Vec.deref captures) agree
    have actualBound := (Record.bind_eq endpoint program.template (alloc.vec.Vec.deref captures)).symm.trans
      (mappedChecked.binding endpoint).bound
    have same : result = (mappedChecked.binding endpoint).record :=
      core.result.Result.Ok.inj (Result.ok.inj (bound.symm.trans actualBound))
    subst result
    obtain ⟨oldBit, oldLabel, oldWitness, oldLength, oldElements⟩ :=
      Record.binding_interprets checked.record endpoint (σ.inputs values) _ originalAgree (checked.binding endpoint)
    exact ⟨(Result.ok.inj ((mappedChecked.binding endpoint).selected.symm.trans bit)).trans oldBit.symm,
      label.trans oldLabel.symm, witness.trans oldWitness.symm,
      UScalar.eq_of_val_eq (length.trans oldLength.symm), fun index => (elements index).trans (oldElements index).symm⟩
  have oldEncoding := Vav.SubstitutionExecution.checked_code_encodes checked.record.realized.checked
  have oldCode := Vav.SubstitutionExecution.realized_code checked.record.realized _ oldEncoding
  have mappedCode := Vav.SubstitutionExecution.assignment_code checked.record.declaration declaration
    checked.record.realized.checked.code.condition oldEncoding σ replacements entries
    output.assignment assignmentCall outputView outputRealized
  rw [← oldCode] at mappedCode
  have sameValues := Vav.Evaluation.Captures.unique checked.agree originalAgree
  refine ⟨mappedChecked, mappedFirst, bindings, ?_, ?_, ?_⟩
  · intro bit before origin frame ready
    refine ⟨mappedFirst.trans ready.first, ready.owns, ready.firstRoom, ?_⟩
    intro endpoint middle firstCall firstPost
    have room := ready.nextRoom endpoint middle firstCall firstPost
    simpa only [(bindings endpoint).1] using room
  · intro bit producer before after owner result returned
    refine ⟨prepare_eq mapped bit (mappedFirst.trans producer), ?_⟩
    apply run_congr source mapped bit rfl rfl _ before after owner result returned
    intro endpoint
    rw [selection_eq source endpoint checked.count (checked.binding endpoint),
      selection_eq mapped endpoint mappedChecked.count (mappedChecked.binding endpoint),
      (bindings endpoint).1]
  · intro C inst world endpoint
    dsimp only [Checked.recordValue, mappedChecked, mappedRecord]
    rw [mappedCode, Vav.SupportedAssignment.Code.recordCode_reindex]
    simp only [Vav.SupportedAssignment.Code.reindex, Vav.Indexed.eval_substitute, Vav.Indexed.inputs_lift]
    rw [Vav.Observation.RecordCode.labeled_reindex, ← sameValues]

/-- A successful generated substitution reconstructs checking for its actual output. -/
theorem substitute_source_of_returned {source : owned.continuation.Captured} (checked : Checked source)
    (parameters : Usize)
    (σ : Vav.Indexed.Substitution checked.record.declaration.«parameters».val parameters.val)
    (replacements : Slice term.Term) (entries : Vav.SubstitutionExecution.Replacements σ replacements)
    (program : owned.continuation.Program)
    (returned : substitute_owned_record source.program parameters replacements = ok (.Ok program)) :
    admit_owned_record program.first program.argument program.template program.consumer
      program.«then» = ok (.Ok program) ∧
      ∀ (values : Env parameters.val) (captures : alloc.vec.Vec Bool),
        Vav.Evaluation.Captures values (alloc.vec.Vec.deref captures) →
        Vav.Evaluation.Captures (σ.inputs values) (alloc.vec.Vec.deref source.captures) →
        ∃ mappedChecked : Checked ⟨program, captures⟩,
          first_captured_record ⟨program, captures⟩ = first_captured_record source ∧
          (∀ endpoint,
            (mappedChecked.binding endpoint).bit = (checked.binding endpoint).bit ∧
            (mappedChecked.binding endpoint).record.label = (checked.binding endpoint).record.label ∧
            (mappedChecked.binding endpoint).record.witness = (checked.binding endpoint).record.witness ∧
            (mappedChecked.binding endpoint).record.length = (checked.binding endpoint).record.length ∧
            ∀ index, get_record (mappedChecked.binding endpoint).record index =
              get_record (checked.binding endpoint).record index) ∧
          (∀ bit before origin frame, Ready checked bit before origin frame →
            Ready mappedChecked bit before origin frame) ∧
          (∀ (bit : Bool) (_producer : first_captured_record source = ok (source.program.first, bit))
            (before after : desc.Store) (owner : desc.Handle) (result : vave.continuation.Execution),
            vave.continuation.Prepared.run (prepare source bit) before owner = ok (result, after) →
            vave.continuation.Prepared.new ⟨program, captures⟩ = ok (prepare ⟨program, captures⟩ bit) ∧
            vave.continuation.Prepared.run (prepare ⟨program, captures⟩ bit) before owner =
              ok ({ result with source := ⟨program, captures⟩ }, after)) ∧
          (∀ {C : Type} [Category.{0} C] (world : C) (endpoint : vave.Endpoint),
            mappedChecked.recordValue world endpoint = checked.recordValue world endpoint) := by
  have originalParameters : checked.record.declaration.«parameters» =
      source.program.template.assignment.«parameters» :=
    (congrArg assignment.Declaration.«parameters» (Result.ok.inj checked.record.view)).symm
  have scope : Vav.Owned.PureScoped checked.record.declaration.«parameters».val
      source.program.argument := by simpa only [originalParameters] using checked.scope
  obtain ⟨output, argument, substituted, selected, shape⟩ :=
    (Vav.OwnedContinuation.substitute_accepted_iff source.program scope parameters replacements
      entries.count program).mp returned
  obtain ⟨rebuilt, rebuiltCall, admitted, mapped⟩ :=
    substitute_source_of_record_returned checked parameters σ replacements entries output substituted argument selected
  have same : rebuilt = program := core.result.Result.Ok.inj (Result.ok.inj (rebuiltCall.symm.trans returned))
  subst rebuilt
  refine ⟨?_, mapped⟩
  simpa only [shape] using admitted

/-- Source substitution preserves the complete semantic record, readiness, and execution. -/
theorem substitute_source {source : owned.continuation.Captured} (checked : Checked source)
    (parameters : Usize) (targetBound : parameters.val ≤ 7)
    (σ : Vav.Indexed.Substitution checked.record.declaration.«parameters».val parameters.val)
    (replacements : Slice term.Term) (entries : Vav.SubstitutionExecution.Replacements σ replacements)
    (budgets : ∀ slot, Vav.SubstitutionPreflight.WithinBudget
      ((σ slot).substitute (fun index => .param index.succ)))
    (conditionBudget : Vav.SubstitutionPreflight.WithinBudget
      (checked.record.realized.checked.code.condition.substitute σ.lift))
    (bodyBudget : Vav.RecordSubstitution.WithinBudget (checked.record.entry.reindex σ.lift))
    (argument : owned.Pure)
    (selected : Vav.OwnedContinuation.mapArgument source.program.argument replacements = some argument) :
    ∃ program,
      substitute_owned_record source.program parameters replacements = ok (.Ok program) ∧
      admit_owned_record source.program.first argument program.template source.program.consumer
        source.program.«then» = ok (.Ok program) ∧
      ∀ (values : Env parameters.val) (captures : alloc.vec.Vec Bool),
        Vav.Evaluation.Captures values (alloc.vec.Vec.deref captures) →
        Vav.Evaluation.Captures (σ.inputs values) (alloc.vec.Vec.deref source.captures) →
        ∃ mappedChecked : Checked ⟨program, captures⟩,
          first_captured_record ⟨program, captures⟩ = first_captured_record source ∧
          (∀ endpoint,
            (mappedChecked.binding endpoint).bit = (checked.binding endpoint).bit ∧
            (mappedChecked.binding endpoint).record.label = (checked.binding endpoint).record.label ∧
            (mappedChecked.binding endpoint).record.witness = (checked.binding endpoint).record.witness ∧
            (mappedChecked.binding endpoint).record.length = (checked.binding endpoint).record.length ∧
            ∀ index, get_record (mappedChecked.binding endpoint).record index =
              get_record (checked.binding endpoint).record index) ∧
          (∀ bit before origin frame, Ready checked bit before origin frame →
            Ready mappedChecked bit before origin frame) ∧
          (∀ (bit : Bool) (_producer : first_captured_record source = ok (source.program.first, bit))
            (before after : desc.Store) (owner : desc.Handle) (result : vave.continuation.Execution),
            vave.continuation.Prepared.run (prepare source bit) before owner = ok (result, after) →
            vave.continuation.Prepared.new ⟨program, captures⟩ = ok (prepare ⟨program, captures⟩ bit) ∧
            vave.continuation.Prepared.run (prepare ⟨program, captures⟩ bit) before owner =
              ok ({ result with source := ⟨program, captures⟩ }, after)) ∧
          (∀ {C : Type} [Category.{0} C] (world : C) (endpoint : vave.Endpoint),
            mappedChecked.recordValue world endpoint = checked.recordValue world endpoint) := by
  obtain ⟨output, _, _, substituted, _⟩ := Vav.RecordSubstitution.construct
    source.program.template checked.record.declaration checked.record.view checked.record.realized
    checked.record.entry checked.record.body parameters targetBound σ replacements entries budgets
    conditionBudget bodyBudget
  exact substitute_source_of_record_returned checked parameters σ replacements entries output substituted
    argument selected

end Desc.Vave.Continuation

/-- info: 'Desc.Vave.Continuation.capture_count_of_binding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.capture_count_of_binding

/-- info: 'Desc.Vave.Continuation.substitute_continued' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.substitute_continued

/-- info: 'Desc.Vave.Continuation.run_state_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.run_state_congr

/-- info: 'Desc.Vave.Continuation.run_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.run_congr

/-- info: 'Desc.Vave.Continuation.substitute_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.substitute_source

/-- info: 'Desc.Vave.Continuation.substitute_source_of_record_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.substitute_source_of_record_returned

/-- info: 'Desc.Vave.Continuation.substitute_source_of_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.substitute_source_of_returned
