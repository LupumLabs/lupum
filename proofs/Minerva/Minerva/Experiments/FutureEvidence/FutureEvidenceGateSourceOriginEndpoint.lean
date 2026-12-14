import Minerva.Experiments.FutureEvidence.FutureEvidenceGateSourceOriginInterpreter

/-! Ordered endpoint reads and a closed source program whose second append
uses the first return's bound field. -/

namespace Minerva.Experiments.FutureEvidence.GateSource.Origin

theorem Endpoint.select_getElem? (endpoint : Endpoint) (record : Record) :
    record.2.entries.ordered[endpoint.ordinal record.1.entry.display]? =
      some (endpoint.select record) := by
  have within : endpoint.ordinal record.1.entry.display < record.2.entries.ordered.length := by
    rw [record.2.entries.length]
    exact endpoint.ordinal_lt record.1.entry.display
  exact List.getElem?_eq_getElem within

def Endpoint.shortBit : Endpoint → Bool → Bool
  | .first, capture => capture
  | .last, capture => !capture

theorem Endpoint.select_short (endpoint : Endpoint) (commit : Commit)
    (short : commit.entry.display = .short) :
    endpoint.select (borrowed commit) = endpoint.shortBit commit.entry.capture := by
  rcases commit with ⟨anchor, ⟨early, display, capture⟩, snapshot⟩
  change display = .short at short
  subst display
  cases endpoint <;> rfl

/-- A successful projection reads the designated lexical commit without
advancing the journal or returning a fresh origin. -/
theorem Eval.project_selected {context : List Ty} {endpoint : Endpoint}
    {ref : Ref context .binding} {env j result finish events}
    (run : Eval (.project endpoint ref) env j result finish events) :
    ∃ commit, (ref.lookup env).origin = some commit ∧
      (ref.lookup env).value = commit.entry.display ∧ j.Contains commit ∧
      result.value = endpoint.select (borrowed commit) ∧ result.origin = none ∧
      finish = j ∧ events = [] := by
  cases run with
  | project selected display valid => exact ⟨_, selected, display, valid, rfl, rfl, rfl, rfl⟩

/-- A prefix-preserving extension cannot change the endpoint of an already
bound successful return. -/
theorem Eval.project_after_extension {context} {producer : Code context .display}
    {env start first middle prefixEvents later commit} (endpoint : Endpoint)
    (run : Eval producer env start first middle prefixEvents)
    (selected : first.origin = some commit) (extension : middle.Extends later) :
    Eval (.project endpoint .here) (.cons first.binding env) later
      ⟨endpoint.select (borrowed commit), none⟩ later [] := by
  have valid := run.return_origin_valid selected
  exact .project selected valid.1 (Journal.contains_extend valid.2 extension)

def endpointProgram (endpoint : Endpoint) (capture : Bool) (selection : Selection) :
    Code [] .record :=
  .letOrigin (.append selection (.bit capture))
    (.bind (.project endpoint .here)
      (.bind (.append selection (.var .here)) (.read (.there (.there .here)))))

def endpointExecution (endpoint : Endpoint) (capture : Bool) (selection : Selection)
    (start : Journal) : Execution .record :=
  let firstEntry := selection.entry capture
  let first := start.issued firstEntry
  let middle := start.append firstEntry
  let secondEntry := selection.entry (endpoint.select (borrowed first))
  ⟨⟨borrowed first, none⟩, middle.append secondEntry, [first, middle.issued secondEntry]⟩

/-- The first append introduces the lexical witness. The projection supplies
the second append's operand and the final read keeps the first witness. -/
theorem endpointProgram_eval (endpoint : Endpoint) (capture : Bool)
    (selection : Selection) (start : Journal) :
    Eval (endpointProgram endpoint capture selection) .empty start
      (endpointExecution endpoint capture selection start).result
      (endpointExecution endpoint capture selection start).finish
      (endpointExecution endpoint capture selection start).events := by
  have firstValid := Journal.contains_issued start (selection.entry capture)
  refine .letOrigin (Eval.append selection (.bit capture) _ _) ?_
  refine .bind (Eval.project rfl rfl firstValid) ?_
  refine .bind (Eval.append selection (.var .here) _ _) ?_
  exact .read rfl rfl (Journal.contains_extend firstValid (Journal.extends_append _ _))

theorem endpointProgram_run (endpoint : Endpoint) (capture : Bool)
    (selection : Selection) (start : Journal) :
    (endpointProgram endpoint capture selection).run .empty start =
      .ok (endpointExecution endpoint capture selection start) :=
  (endpointProgram_eval endpoint capture selection start).run_ok

/-- Every successful source run fixes the same first receipt, exact second
operand and ordered pair of commits. This also covers a nonempty initial journal. -/
theorem endpointProgram_short_effects {endpoint : Endpoint} {capture : Bool}
    {selection : Selection} {start result finish events}
    (short : selection.display = .short)
    (run : Eval (endpointProgram endpoint capture selection) .empty start result finish events) :
    let first := start.issued (selection.entry capture)
    let middle := start.append (selection.entry capture)
    let secondEntry := selection.entry (endpoint.shortBit capture)
    result.value = borrowed first ∧ finish = middle.append secondEntry ∧
      events = [first, middle.issued secondEntry] := by
  have observed := Except.ok.inj
    (run.run_ok.symm.trans (endpointProgram_run endpoint capture selection start))
  have operand : endpoint.select (borrowed (start.issued (selection.entry capture))) =
      endpoint.shortBit capture :=
    endpoint.select_short (start.issued (selection.entry capture)) short
  refine ⟨congrArg (fun execution : Execution .record => execution.result.value) observed, ?_, ?_⟩
  · simpa [endpointExecution, operand] using congrArg Execution.finish observed
  · simpa [endpointExecution, operand] using congrArg Execution.events observed

end Minerva.Experiments.FutureEvidence.GateSource.Origin

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Endpoint.select_getElem?' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Endpoint.select_getElem?

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Endpoint.select_short' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Endpoint.select_short

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Eval.project_selected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Eval.project_selected

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Eval.project_after_extension' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Eval.project_after_extension

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.endpointProgram' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.endpointProgram

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.endpointExecution' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.endpointExecution

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.endpointProgram_eval' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.endpointProgram_eval

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.endpointProgram_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.endpointProgram_run

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.endpointProgram_short_effects' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.endpointProgram_short_effects
