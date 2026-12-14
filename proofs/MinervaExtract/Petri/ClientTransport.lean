import Petri.Client
import Vav.VectorSource

/-! Capture transport preserves complete returns and their intermediate owners. -/

namespace Petri.Client

open Aeneas Aeneas.Std Result
open minerva.metis.petri
open Fusion

def withSource (prepared : vave.petri.Prepared) (replacement : vav.vector.CapturedView) :
    vave.petri.Prepared := { prepared with source := replacement }

def Admitted.withSource {prepared : vave.petri.Prepared} {code : Vav.Indexed.Term 1}
    (valid : Admitted prepared code) (replacement : vav.vector.CapturedView)
    (realized : Vav.VectorView.Realizes replacement code) :
    Admitted (withSource prepared replacement) code := ⟨realized, valid.first, valid.tail⟩

theorem source_selection {prepared : vave.petri.Prepared} {code : Vav.Indexed.Term 1}
    (valid : Admitted prepared code) (replacement : vav.vector.CapturedView)
    (realized : Vav.VectorView.Realizes replacement code)
    (same : Vav.VectorView.SameSource prepared.source replacement) (index : Usize) :
    vave.petri.select prepared.source index = vave.petri.select replacement index :=
  select_preserves_readout prepared.source replacement code valid.source realized same.field same.fields index

theorem run_state_transport {prepared : vave.petri.Prepared} {code : Vav.Indexed.Term 1}
    (valid : Admitted prepared code) (replacement : vav.vector.CapturedView)
    (realized : Vav.VectorView.Realizes replacement code)
    (same : Vav.VectorView.SameSource prepared.source replacement)
    (owner : fusion.Execution) (commit nextCommit : Bool) :
    vave.petri.Prepared.run_state (withSource prepared replacement) owner commit nextCommit =
      vave.petri.Prepared.run_state prepared owner commit nextCommit := by
  simp only [vave.petri.Prepared.run_state, withSource]
  simp_rw [source_selection valid replacement realized same]

theorem run_transport {prepared : vave.petri.Prepared} {code : Vav.Indexed.Term 1}
    (valid : Admitted prepared code) (replacement : vav.vector.CapturedView)
    (realized : Vav.VectorView.Realizes replacement code)
    (same : Vav.VectorView.SameSource prepared.source replacement)
    (owner : fusion.Execution) (commit nextCommit : Bool) :
    vave.petri.Prepared.run (withSource prepared replacement) owner commit nextCommit =
      (do let (target, report) ← vave.petri.Prepared.run prepared owner commit nextCommit
          ok (target, { report with source := withSource prepared replacement })) := by
  simp only [vave.petri.Prepared.run, run_state_transport valid replacement realized same]
  cases vave.petri.Prepared.run_state prepared owner commit nextCommit with
  | ok output => rcases output with ⟨target, state⟩; rfl
  | fail error => rfl
  | div => rfl

def Run.transport {prepared : vave.petri.Prepared} {code : Vav.Indexed.Term 1}
    {valid : Admitted prepared code} {source target : ValidState} {commit nextCommit : Bool}
    {state : vave.petri.State}
    (run : Run prepared code valid source commit nextCommit target state)
    (replacement : vav.vector.CapturedView) (realized : Vav.VectorView.Realizes replacement code)
    (same : Vav.VectorView.SameSource prepared.source replacement) :
    Run (withSource prepared replacement) code (valid.withSource replacement realized)
      source commit nextCommit target state := by
  cases run with
  | notSelected selected =>
    exact .notSelected ((source_selection valid replacement realized same _).symm.trans selected)
  | stopped selection selected first stopped =>
    exact Run.stopped (prepared := withSource prepared replacement) (valid := valid.withSource replacement realized)
      selection ((source_selection valid replacement realized same _).symm.trans selected)
      first stopped
  | selectionRefused selection selected first retired committed outside =>
    exact Run.selectionRefused (prepared := withSource prepared replacement) (valid := valid.withSource replacement realized)
      selection ((source_selection valid replacement realized same _).symm.trans selected)
      first retired committed ((source_selection valid replacement realized same _).symm.trans outside)
  | continued selection selected first retired committed next selectedNext tail =>
    exact Run.continued (prepared := withSource prepared replacement) (valid := valid.withSource replacement realized)
      selection ((source_selection valid replacement realized same _).symm.trans selected)
      first retired committed next ((source_selection valid replacement realized same _).symm.trans selectedNext) tail

theorem Run.transport_history {prepared : vave.petri.Prepared} {code : Vav.Indexed.Term 1}
    {valid : Admitted prepared code} {source target : ValidState} {commit nextCommit : Bool}
    {state : vave.petri.State}
    (run : Run prepared code valid source commit nextCommit target state)
    (replacement : vav.vector.CapturedView) (realized : Vav.VectorView.Realizes replacement code)
    (same : Vav.VectorView.SameSource prepared.source replacement) :
    (run.transport replacement realized same).history = run.history := by
  cases run <;> rfl

theorem Run.transport_identity {prepared : vave.petri.Prepared} {code : Vav.Indexed.Term 1}
    {valid : Admitted prepared code} {source target : ValidState} {commit nextCommit : Bool}
    {state : vave.petri.State}
    (run : Run prepared code valid source commit nextCommit target state) :
    run.transport prepared.source valid.source (.refl _) = run := by
  cases run <;> rfl

theorem Run.transport_composition {prepared : vave.petri.Prepared} {code : Vav.Indexed.Term 1}
    {valid : Admitted prepared code} {source target : ValidState} {commit nextCommit : Bool}
    {state : vave.petri.State}
    (run : Run prepared code valid source commit nextCommit target state)
    (second third : vav.vector.CapturedView)
    (secondRealized : Vav.VectorView.Realizes second code)
    (thirdRealized : Vav.VectorView.Realizes third code)
    (firstSame : Vav.VectorView.SameSource prepared.source second)
    (secondSame : Vav.VectorView.SameSource second third) :
    (run.transport second secondRealized firstSame).transport third thirdRealized secondSame =
      run.transport third thirdRealized (firstSame.trans secondSame) := by
  cases run <;> rfl

end Petri.Client

/-- info: 'Petri.Client.source_selection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Client.source_selection

/-- info: 'Petri.Client.run_state_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Client.run_state_transport

/-- info: 'Petri.Client.run_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Client.run_transport

/-- info: 'Petri.Client.Run.transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Client.Run.transport

/-- info: 'Petri.Client.Run.transport_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Client.Run.transport_history

/-- info: 'Petri.Client.Run.transport_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Client.Run.transport_identity

/-- info: 'Petri.Client.Run.transport_composition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Client.Run.transport_composition
