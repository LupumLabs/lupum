import Desc.Vave.Record

/-! Capture precomposition preserves the bound producer and every continuation outcome. -/

open Aeneas Aeneas.Std Result affectio vav_core
open MinervaExtract.ResultModel

namespace Desc.Vave.Record

open Vav.Indexed RunResult DependentResult

theorem Ready.congr {leftProgram rightProgram : record.Program}
    {leftOwner rightOwner : record.continuation.Continuation}
    {endpoint : vave.Endpoint} {leftCaptures rightCaptures : Slice Bool}
    {left : Binding leftProgram leftOwner endpoint leftCaptures}
    {right : Binding rightProgram rightOwner endpoint rightCaptures}
    (same : left.bit = right.bit) {operation : owned.Operation}
    {before : desc.Store} {frame : List Claim} (ready : Ready left operation before frame) :
    Ready right operation before frame where
  owns := ready.owns
  room := by simpa only [← same] using ready.room

theorem execute_congr {leftProgram rightProgram : record.Program}
    {leftOwner rightOwner : record.continuation.Continuation}
    {producer : Request} {initial : desc.State} (support : Supported producer initial)
    {leftCaptures rightCaptures : Slice Bool}
    (left : Binding leftProgram leftOwner support.endpoint leftCaptures)
    (right : Binding rightProgram rightOwner support.endpoint rightCaptures)
    (same : left.bit = right.bit) (operation : owned.Operation)
    {before : desc.Store} {frame : List Claim}
    (leftReady : Ready left operation before frame) (rightReady : Ready right operation before frame) :
    (execute support left operation leftReady).2 = (execute support right operation rightReady).2 := by
  change interpret leftReady.judgment _ = interpret rightReady.judgment _
  apply interpret_congr (by rw [same]) leftReady.judgment rightReady.judgment
    (SourceDependent.cursorRule (Source.request operation left.bit) support.endpoint.state)
    (SourceDependent.cursorRule (Source.request operation right.bit) support.endpoint.state)
  intro success _ _
  rfl

/-- Both bindings use the same actual endpoint; the continuation equality includes all stops. -/
theorem substitute {program : record.Program} {owner : record.continuation.Continuation}
    (checked : Checked program owner) (parameters : Usize) (targetBound : parameters.val ≤ 7)
    (σ : Vav.Indexed.Substitution checked.declaration.«parameters».val parameters.val)
    (replacements : Slice term.Term) (entries : Vav.SubstitutionExecution.Replacements σ replacements)
    (budgets : ∀ slot, Vav.SubstitutionPreflight.WithinBudget
      ((σ slot).substitute (fun index => .param index.succ)))
    (conditionBudget : Vav.SubstitutionPreflight.WithinBudget
      (checked.realized.checked.code.condition.substitute σ.lift))
    (bodyBudget : Vav.RecordSubstitution.WithinBudget (checked.entry.reindex σ.lift)) :
    ∃ output, substitute_record program parameters replacements = ok (.Ok output) ∧
      ∀ (producer : Request) (initial : desc.State) (support : Supported producer initial)
        (values : Env parameters.val) (captures originalCaptures : Slice Bool),
        Vav.Evaluation.Captures values captures →
        Vav.Evaluation.Captures (σ.inputs values) originalCaptures →
        ∀ original : Binding program owner support.endpoint originalCaptures,
          ∃ mapped : Binding output owner support.endpoint captures,
            mapped.bit = original.bit ∧ mapped.record.label = original.record.label ∧
            mapped.record.witness = original.record.witness ∧
            mapped.record.length = original.record.length ∧
            (∀ index, get_record mapped.record index = get_record original.record index) ∧
            ∀ (operation : owned.Operation) (before : desc.Store) (frame : List Claim)
              (ready : Ready original operation before frame),
              ∃ mappedReady : Ready mapped operation before frame,
                (execute support mapped operation mappedReady).2 =
                  (execute support original operation ready).2 := by
  obtain ⟨output, substituted, interpreted⟩ := Vav.RecordContinuation.substitute_interprets
    owner checked.cases checked.selector program checked.declaration checked.view checked.realized
    checked.entry checked.body parameters targetBound σ replacements entries budgets
    conditionBudget bodyBudget
  refine ⟨output, substituted, ?_⟩
  intro producer initial support values captures originalCaptures agree originalAgree original
  obtain ⟨result, returned, selected, label, witness, length, elements⟩ :=
    interpreted vave.Endpoint support.endpoint (cursorReadout support.endpoint) values captures agree
  let mapped : Binding output owner support.endpoint captures :=
    ⟨result, checked.cases.eval ((checked.realized.checked.code.recordCode checked.entry).eval
      (σ.inputs values) (cursorReadout support.endpoint)),
      (bind_eq support.endpoint output captures).trans returned, selected⟩
  obtain ⟨oldBit, oldLabel, oldWitness, oldLength, oldElements⟩ :=
    binding_interprets checked support.endpoint (σ.inputs values) originalCaptures originalAgree original
  have same : mapped.bit = original.bit := oldBit.symm
  refine ⟨mapped, same, label.trans oldLabel.symm, witness.trans oldWitness.symm,
    UScalar.eq_of_val_eq (length.trans oldLength.symm), ?_, ?_⟩
  · intro index
    exact (elements index).trans (oldElements index).symm
  · intro operation before frame ready
    let mappedReady := ready.congr same.symm
    exact ⟨mappedReady, execute_congr support mapped original same operation mappedReady ready⟩

end Desc.Vave.Record

/-- info: 'Desc.Vave.Record.Ready.congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Record.Ready.congr

/-- info: 'Desc.Vave.Record.execute_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Record.execute_congr

/-- info: 'Desc.Vave.Record.substitute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Record.substitute
