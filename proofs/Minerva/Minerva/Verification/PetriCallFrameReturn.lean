import Minerva.Verification.PetriCallFrameSubstitution

/-!
# The actual return extends a reflected context

The new slot contains the entire generated return. A stopped Petri request can
return a packet; an outer generated failure or divergence cannot supply one.
These observations neither duplicate nor reconstruct a native capability.
-/

namespace Minerva.Verification.PetriCallFrame

open _root_.Petri.CallFrame Aeneas Aeneas.Std
open minerva.metis.petri

def returnedValue (size : Nat) : ScopedValue (size + 1) :=
  resultValue ⟨size, Nat.lt_succ_self size⟩

theorem decode_returned (inputs : Inputs) (earlier : List Datum) (returned : Datum) :
    decode inputs (earlier ++ [returned]) (returnedValue earlier.length).val = some returned := by
  simp [returnedValue, resultValue, decode]

theorem decode_returned_projection (inputs : Inputs) (earlier : List Datum)
    (returned : Datum) (field : Field) :
    decode inputs (earlier ++ [returned]) (.project (returnedValue earlier.length).val field) =
      projectDatum returned field := by
  simp only [decode, decode_returned]
  rfl

theorem returned_owner_report (inputs : Inputs) (earlier : List Datum)
    (owner : fusion.Execution) (report : vave.petri.Report) :
    decode inputs (earlier ++ [.pair (.owner owner) (.report report)])
      (.project (returnedValue earlier.length).val (.tuple 0)) = some (.owner owner) ∧
    decode inputs (earlier ++ [.pair (.owner owner) (.report report)])
      (.project (returnedValue earlier.length).val (.tuple 1)) = some (.report report) := by
  simp [decode_returned_projection, projectDatum]

theorem returned_owner_record (inputs : Inputs) (earlier : List Datum)
    (owner : fusion.Execution) (record : fusion.Record) :
    decode inputs (earlier ++ [.pair (.owner owner) (.record record)])
      (.project (returnedValue earlier.length).val (.tuple 0)) = some (.owner owner) ∧
    decode inputs (earlier ++ [.pair (.owner owner) (.record record)])
      (.project (returnedValue earlier.length).val (.tuple 1)) = some (.record record) := by
  simp [decode_returned_projection, projectDatum]

theorem failed_call_cannot_bind {inputs : Inputs} {earlier : List Datum} {call : Call}
    {error : Error} (failed : callMeaning inputs earlier call = some (.fail error))
    (calls : List Call) (returned : Datum) (values : List Datum) :
    ¬ Calls inputs earlier (call :: calls) (returned :: values) := by
  simp [Calls, failed]

theorem divergent_call_cannot_bind {inputs : Inputs} {earlier : List Datum} {call : Call}
    (diverged : callMeaning inputs earlier call = some .div)
    (calls : List Call) (returned : Datum) (values : List Datum) :
    ¬ Calls inputs earlier (call :: calls) (returned :: values) := by
  simp [Calls, diverged]

/-- Context substitution retains the packet justified by the actual wrapper call. -/
theorem client_return_substitute (prepared : vave.petri.Prepared) (code : Vav.Indexed.Term 1)
    (valid : _root_.Petri.Client.Admitted prepared code) (source : _root_.Petri.Fusion.ValidState)
    (commit nextCommit : Bool) (owner : fusion.Execution) (report : vave.petri.Report)
    (actual : vave.petri.Prepared.run prepared source.owner commit nextCommit = Result.ok (owner, report))
    {beforeSize afterSize : Nat} (σ : ResultSubstitution beforeSize afterSize)
    {before after : List Datum}
    (agree : σ.Corresponds (inputValues prepared source.owner commit nextCommit) before after)
    (value : Value) :
    Nonempty (Meaning (inputValues prepared source.owner commit nextCommit) wrapperPaths[0]
      (.pair (.owner owner) (.report report))) ∧
    decode (inputValues prepared source.owner commit nextCommit)
      (after ++ [.pair (.owner owner) (.report report)]) (substituteValue σ.lift value) =
    decode (inputValues prepared source.owner commit nextCommit)
      (before ++ [.pair (.owner owner) (.report report)]) value := by
  constructor
  · obtain ⟨target, state, ⟨run⟩, rfl, rfl⟩ :=
      _root_.Petri.Client.run_result prepared code valid source commit nextCommit owner report actual
    exact ⟨run.wrapper_meaning⟩
  · exact decode_substitute σ.lift (agree.lift _) value

end Minerva.Verification.PetriCallFrame

/-- info: 'Minerva.Verification.PetriCallFrame.decode_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.decode_returned

/-- info: 'Minerva.Verification.PetriCallFrame.decode_returned_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.decode_returned_projection

/-- info: 'Minerva.Verification.PetriCallFrame.returned_owner_report' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.returned_owner_report

/-- info: 'Minerva.Verification.PetriCallFrame.returned_owner_record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.returned_owner_record

/-- info: 'Minerva.Verification.PetriCallFrame.failed_call_cannot_bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.failed_call_cannot_bind

/-- info: 'Minerva.Verification.PetriCallFrame.divergent_call_cannot_bind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.divergent_call_cannot_bind

/-- info: 'Minerva.Verification.PetriCallFrame.client_return_substitute' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.client_return_substitute
