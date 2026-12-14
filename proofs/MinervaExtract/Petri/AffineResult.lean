import Petri.AffineSupport
import ResultModel.State

/-! Reversible interpretation of affine returns in the existing state-result carrier. -/

namespace Petri.AffineResult

open Aeneas Aeneas.Std Result
open minerva.metis.petri
open Petri.Execution Petri.AffineSupport

abbrev Computation := MinervaExtract.ResultModel.State.Computation affine.AffineContent Stop State

def outcome : hybrid.Handoff → core.result.Result affine.AffineContent Stop
  | .Committed retired => .Ok retired
  | .Refused reason => .Err (.refused reason)
  | .Cancelled => .Err .cancelled

def handoff : core.result.Result affine.AffineContent Stop → hybrid.Handoff
  | .Ok retired => .Committed retired
  | .Err reason => reason.handoff

def normalize : Result (State × hybrid.Handoff) → Computation
  | .ok (owner, result) => ok (outcome result, owner)
  | .fail error => fail error
  | .div => div

def restore : Computation → Result (State × hybrid.Handoff)
  | .ok (result, owner) => ok (owner, handoff result)
  | .fail error => fail error
  | .div => div

theorem handoff_outcome (result : hybrid.Handoff) : handoff (outcome result) = result := by
  cases result <;> rfl

theorem outcome_handoff (result : core.result.Result affine.AffineContent Stop) :
    outcome (handoff result) = result := by
  cases result with
  | Ok _ => rfl
  | Err reason => cases reason <;> rfl

theorem restore_normalize (result : Result (State × hybrid.Handoff)) :
    restore (normalize result) = result := by
  cases result with
  | ok pair => rcases pair with ⟨owner, result⟩; simp only [normalize, restore, handoff_outcome]
  | fail _ => rfl
  | div => rfl

theorem normalize_restore (result : Computation) : normalize (restore result) = result := by
  cases result with
  | ok pair => rcases pair with ⟨result, owner⟩; simp only [restore, normalize, outcome_handoff]
  | fail _ => rfl
  | div => rfl

theorem normalize_commit (result : Result (State × hybrid.Handoff))
    (retired : affine.AffineContent) (owner : State) :
    normalize result = ok (.Ok retired, owner) ↔ result = ok (owner, .Committed retired) := by
  constructor
  · intro same
    have restored := congrArg restore same
    rw [restore_normalize] at restored
    exact restored
  · rintro rfl
    rfl

theorem normalize_stop (result : Result (State × hybrid.Handoff)) (reason : Stop) (owner : State) :
    normalize result = ok (.Err reason, owner) ↔ result = ok (owner, reason.handoff) := by
  constructor
  · intro same
    have restored := congrArg restore same
    rw [restore_normalize] at restored
    exact restored
  · rintro rfl
    cases reason <;> rfl

theorem normalize_fail (error : Error) : normalize (fail error) = fail error := rfl

theorem normalize_div : normalize div = div := rfl

end Petri.AffineResult

/-- info: 'Petri.AffineResult.handoff_outcome' does not depend on any axioms -/
#guard_msgs in
#print axioms Petri.AffineResult.handoff_outcome

/-- info: 'Petri.AffineResult.outcome_handoff' does not depend on any axioms -/
#guard_msgs in
#print axioms Petri.AffineResult.outcome_handoff

/-- info: 'Petri.AffineResult.restore_normalize' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Petri.AffineResult.restore_normalize

/-- info: 'Petri.AffineResult.normalize_restore' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Petri.AffineResult.normalize_restore

/-- info: 'Petri.AffineResult.normalize_commit' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Petri.AffineResult.normalize_commit

/-- info: 'Petri.AffineResult.normalize_stop' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Petri.AffineResult.normalize_stop

/-- info: 'Petri.AffineResult.normalize_fail' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Petri.AffineResult.normalize_fail

/-- info: 'Petri.AffineResult.normalize_div' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Petri.AffineResult.normalize_div
