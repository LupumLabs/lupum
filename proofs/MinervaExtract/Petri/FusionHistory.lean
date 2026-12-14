import Petri.FusionModel

/-! Histories retain every generated return; only committed requests enter the physical path. -/

namespace Petri.Fusion

open Aeneas Aeneas.Std Result
open minerva.metis.petri
open MinervaOrder.PetriNet
open Petri.Execution Petri.AffineExecution

abbrev Request := { request : fusion.Request // RequestValid request }

structure Returned (source : ValidState) (request : Request) (commit : Bool) where
  target : ValidState
  outcome : hybrid.Handoff
  returned : fusion.Execution.execute source.owner request.val commit =
    ok (target.owner, ⟨request.val, commit, outcome⟩)

variable {source target : ValidState} {request : Request} {commit : Bool}

def Returned.record (step : Returned source request commit) : fusion.Record :=
  ⟨request.val, commit, step.outcome⟩

theorem Returned.specification (step : Returned source request commit) :
    Dispatch source.owner request.val commit step.target.owner step.outcome :=
  (execute_result source.owner step.target.owner source.shape source.content request.val request.property
    commit step.record step.returned).2.2

theorem execute_supported (source : ValidState) (request : Request) (commit : Bool) :
    Nonempty (Returned source request commit) := by
  obtain ⟨target, outcome, returned, _⟩ :=
    execute_spec source.owner source.shape source.content request.val request.property commit
  exact ⟨⟨source.after request.val request.property commit target _ returned, outcome, returned⟩⟩

noncomputable def Returned.labels (step : Returned source request commit) : List (Hybrid.Label Action) :=
  match step.outcome with
  | .Committed _ => [label request.val request.property]
  | _ => []

theorem Returned.stopped (step : Returned source request commit)
    (stopped : ∀ retired, step.outcome ≠ .Committed retired) : step.target.physical = source.physical := by
  have frame := step.specification.refusal_frame stopped
  apply Subtype.ext
  apply Prod.ext
  · change marking step.target.owner.inner = marking source.owner.inner
    exact congrArg (fun values => fun p => count (row values) (placeIndex p)) frame.2.1
  · change decode step.target.owner.inner.state.«local» = decode source.owner.inner.state.«local»
    rw [frame.2.2.1]

theorem Returned.path (step : Returned source request commit) :
    Samples.Fusion.model.system.Path step.labels source.physical step.target.physical := by
  cases outcome : step.outcome with
  | Committed retired =>
    have specification := step.specification
    rw [outcome] at specification
    simpa only [Returned.labels, outcome] using
      (MinervaOrder.Spine.LTS.Path.cons (specification.committed_step request.property) (.nil _))
  | Refused error | Cancelled =>
    have same := step.stopped (by simp [outcome])
    simp only [Returned.labels, outcome]
    rw [same]
    exact .nil _

theorem Returned.budget (step : Returned source request commit) :
    step.target.owner.inner.state.remaining.val + firings request.val step.outcome =
      source.owner.inner.state.remaining.val := step.specification.budget

inductive History : ValidState → ValidState → Type where
  | nil (source : ValidState) : History source source
  | cons {source target : ValidState} {request : Request} {commit : Bool}
      (step : Returned source request commit) (tail : History step.target target) : History source target

def History.records {source target : ValidState} : History source target → List fusion.Record
  | .nil _ => []
  | .cons step tail => step.record :: tail.records

noncomputable def History.labels {source target : ValidState} : History source target → List (Hybrid.Label Action)
  | .nil _ => []
  | .cons step tail => step.labels ++ tail.labels

theorem History.path (history : History source target) :
    Samples.Fusion.model.system.Path history.labels source.physical target.physical := by
  induction history with
  | nil source => exact .nil _
  | cons step tail ih => exact step.path.append ih

theorem History.views (history : History source target) :
    Runs Samples.Fusion.privateNet (Samples.Fusion.privateView source.physical.val.1)
      (history.labels.filterMap Hybrid.Label.action?) (Samples.Fusion.privateView target.physical.val.1) ∧
    Runs Samples.Fusion.interfaceNet (Samples.Fusion.interfaceView source.physical.val.1)
      (history.labels.filterMap Hybrid.Label.action?) (Samples.Fusion.interfaceView target.physical.val.1) :=
  Samples.Fusion.path_views history.path

theorem History.budget (history : History source target) :
    target.owner.inner.state.remaining.val +
      (history.records.map fun record => firings record.request record.outcome).sum =
      source.owner.inner.state.remaining.val := by
  induction history with
  | nil source => simp [records]
  | cons step tail ih =>
    have charged := step.budget
    simp only [records, Returned.record, List.map_cons, List.sum_cons]
    omega

theorem History.label_bound (history : History source target) : history.labels.length ≤ history.records.length := by
  induction history with
  | nil source => exact Nat.le_refl _
  | cons step tail ih =>
    have bound : step.labels.length ≤ 1 := by cases outcome : step.outcome <;> simp [Returned.labels, outcome]
    simp only [labels, records, List.length_append, List.length_cons]
    omega

end Petri.Fusion

/-- info: 'Petri.Fusion.Returned.specification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Fusion.Returned.specification
/-- info: 'Petri.Fusion.execute_supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Fusion.execute_supported
/-- info: 'Petri.Fusion.Returned.stopped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Fusion.Returned.stopped
/-- info: 'Petri.Fusion.Returned.path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Fusion.Returned.path
/-- info: 'Petri.Fusion.Returned.budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Fusion.Returned.budget
/-- info: 'Petri.Fusion.History.path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Fusion.History.path
/-- info: 'Petri.Fusion.History.views' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Fusion.History.views
/-- info: 'Petri.Fusion.History.budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Fusion.History.budget
/-- info: 'Petri.Fusion.History.label_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Fusion.History.label_bound
