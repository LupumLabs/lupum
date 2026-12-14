import Petri.ClientTransport

/-! Source sites decorate the existing return witnesses within one finite invocation. -/

namespace Petri.Client

open Aeneas Aeneas.Std Result
open minerva.metis.petri
open Fusion

/-- Each successor receives the preceding call's actual returned owner. -/
inductive CallFrames : ValidState → List vave.Stage → ValidState → Type where
  | nil (source : ValidState) : CallFrames source [] source
  | cons {source target : ValidState} {request : Fusion.Request} {commit : Bool}
      {sites : List vave.Stage} (site : vave.Stage) (step : Returned source request commit)
      (tail : CallFrames step.target sites target) : CallFrames source (site :: sites) target

variable {source target : ValidState} {sites : List vave.Stage} {commit : Bool}

def CallFrames.history {source target : ValidState} {sites : List vave.Stage} :
    CallFrames source sites target → History source target
  | .nil source => .nil source
  | .cons _ step tail => .cons step tail.history

def CallFrames.entries {source target : ValidState} {sites : List vave.Stage} :
    CallFrames source sites target → List (vave.Stage × fusion.Record)
  | .nil _ => []
  | .cons site step tail => (site, step.record) :: tail.entries

theorem CallFrames.entry_sites (frames : CallFrames source sites target) :
    frames.entries.map Prod.fst = sites := by
  induction frames with
  | nil => rfl
  | cons site step tail ih => simp [entries, ih]

theorem CallFrames.entry_records (frames : CallFrames source sites target) :
    frames.entries.map Prod.snd = frames.history.records := by
  induction frames with
  | nil => rfl
  | cons site step tail ih => simp [entries, history, History.records, ih]

def callSites : vave.petri.State → List vave.Stage
  | .NotSelected => []
  | .Stopped _ _ | .SelectionRefused _ _ _ => [.First]
  | .Continued _ _ _ _ => [.First, .Then]

variable {prepared : vave.petri.Prepared} {code : Vav.Indexed.Term 1}
  {valid : Admitted prepared code} {nextCommit : Bool} {state : vave.petri.State}

def Run.callFrames (run : Run prepared code valid source commit nextCommit target state) :
    CallFrames source (callSites state) target :=
  match run with
  | .notSelected _ => .nil source
  | .stopped _ _ first _ | .selectionRefused _ _ first _ _ _ => .cons .First first (.nil _)
  | .continued _ _ first _ _ _ _ tail => .cons .First first (.cons .Then tail (.nil _))

theorem Run.call_history (run : Run prepared code valid source commit nextCommit target state) :
    run.callFrames.history = run.history := by
  cases run <;> rfl

theorem Run.call_records (run : Run prepared code valid source commit nextCommit target state) :
    run.callFrames.entries.map Prod.snd = records state := by
  rw [CallFrames.entry_records, run.call_history, run.history_records]

theorem Run.call_sites_unique (run : Run prepared code valid source commit nextCommit target state) :
    (run.callFrames.entries.map Prod.fst).Nodup := by
  rw [CallFrames.entry_sites]
  cases run <;> simp [callSites]

theorem Run.call_count (run : Run prepared code valid source commit nextCommit target state) :
    run.callFrames.entries.length = (records state).length := by
  rw [← run.call_records, List.length_map]

theorem stopped_call_present
    (selection : vave.petri.Selection)
    (selected : vave.petri.select prepared.source prepared.first_index = ok (some selection))
    (first : Returned source (selectedRequest prepared.first valid.first selection) commit)
    (stopped : ∀ retired, first.outcome ≠ .Committed retired) :
    (Run.stopped (code := code) (valid := valid) (nextCommit := nextCommit)
      selection selected first stopped).callFrames.entries = [(.First, first.record)] := rfl

theorem Run.transport_call_frames (run : Run prepared code valid source commit nextCommit target state)
    (replacement : vav.vector.CapturedView) (realized : Vav.VectorView.Realizes replacement code)
    (same : Vav.VectorView.SameSource prepared.source replacement) :
    (run.transport replacement realized same).callFrames = run.callFrames := by
  cases run <;> rfl

theorem cancelled_call_present
    (selection : vave.petri.Selection)
    (selected : vave.petri.select prepared.source prepared.first_index = ok (some selection))
    (first : Returned source (selectedRequest prepared.first valid.first selection) commit)
    (cancelled : first.outcome = .Cancelled) :
    (Run.stopped (code := code) (valid := valid) (nextCommit := nextCommit)
      selection selected first (by simp [cancelled])).callFrames.entries = [(.First, first.record)] ∧
      first.labels = [] := by
  exact ⟨rfl, by simp [Returned.labels, cancelled]⟩

end Petri.Client

/-- info: 'Petri.Client.CallFrames.entry_sites' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Client.CallFrames.entry_sites

/-- info: 'Petri.Client.CallFrames.entry_records' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Client.CallFrames.entry_records

/-- info: 'Petri.Client.Run.call_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Client.Run.call_history

/-- info: 'Petri.Client.Run.call_records' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Client.Run.call_records

/-- info: 'Petri.Client.Run.call_sites_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Client.Run.call_sites_unique

/-- info: 'Petri.Client.Run.call_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Client.Run.call_count

/-- info: 'Petri.Client.stopped_call_present' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Client.stopped_call_present

/-- info: 'Petri.Client.Run.transport_call_frames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Client.Run.transport_call_frames

/-- info: 'Petri.Client.cancelled_call_present' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Client.cancelled_call_present
