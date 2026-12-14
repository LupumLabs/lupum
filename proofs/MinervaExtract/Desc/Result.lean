import Desc.Judgment
import ResultModel.StateDependent

/-!
# Protocol results at the dependent sequencing boundary

Success metadata is Cartesian. Authority remains the joint `Owns` relation
against the returned store. Protocol stops retain their exact raw payload.
-/

open Aeneas Aeneas.Std Result
open affectio
open MinervaExtract.ResultModel

namespace Desc.RunResult

structure Success where
  outcome : desc.Outcome
  claim : Claim
  tag : outcome.tag = .Ok
  resource : outcome.resource = some claim.state

def Success.raw (success : Success) : desc.Outcome × Option desc.Handle :=
  (success.outcome, some success.claim.handle)

def Success.returned (success : Success) : Returned success.outcome success.raw.2 :=
  ⟨success.claim, success.resource, rfl⟩

/-- A protocol stop is a returned observation, including any renewed handle. -/
inductive Stop where
  | startup (reason : desc.Refusal)
  | protocol (outcome : desc.Outcome) (renewed : Option desc.Handle)
      (tag : outcome.tag = .Refusal ∨ outcome.tag = .Fault)

abbrev Computation (A : Type) := State.Computation A Stop desc.Store

/-- Classification changes the sequencing branch, not the stored observation. -/
def normalize : RunComputation → Computation Success
  | .ok (.Err reason, after) => ok (.Err (.startup reason), after)
  | .ok (.Ok (outcome, renewed), after) =>
    match ht : outcome.tag with
    | .Ok =>
      match hr : outcome.resource, renewed with
      | some state, some handle => ok (.Ok ⟨outcome, ⟨handle, state⟩, ht, hr⟩, after)
      | _, _ => fail .assertionFailure
    | .Refusal => ok (.Err (.protocol outcome renewed (Or.inl ht)), after)
    | .Fault => ok (.Err (.protocol outcome renewed (Or.inr ht)), after)
  | .fail error => fail error
  | .div => div

def restore : Computation Success → RunComputation
  | .ok (.Ok success, after) => ok (.Ok success.raw, after)
  | .ok (.Err (.startup reason), after) => ok (.Err reason, after)
  | .ok (.Err (.protocol outcome renewed _), after) => ok (.Ok (outcome, renewed), after)
  | .fail error => fail error
  | .div => div

theorem normalize_success (success : Success) (after : desc.Store) :
    normalize (ok (.Ok success.raw, after)) = ok (.Ok success, after) := by
  rcases success with ⟨⟨tag, history, resource, trace⟩, ⟨handle, state⟩, ht, hr⟩
  dsimp only at ht hr
  cases ht
  cases hr
  rfl

theorem normalize_stopped (outcome : desc.Outcome) (renewed : Option desc.Handle)
    (after : desc.Store) (ht : outcome.tag = .Refusal ∨ outcome.tag = .Fault) :
    normalize (ok (.Ok (outcome, renewed), after)) =
      ok (.Err (.protocol outcome renewed ht), after) := by
  rcases outcome with ⟨tag, history, resource, trace⟩
  dsimp only at ht
  rcases ht with ht | ht <;> cases ht <;> rfl

theorem normalize_restore (r : Computation Success) : normalize (restore r) = r := by
  cases r with
  | fail _ => rfl
  | div => rfl
  | ok pair =>
    rcases pair with ⟨result, after⟩
    cases result with
    | Ok success => exact normalize_success success after
    | Err stop =>
      cases stop with
      | startup _ => rfl
      | protocol outcome renewed tag =>
        exact normalize_stopped outcome renewed after tag

/-- Malformed successes are excluded by the existing owned execution judgment. -/
theorem restore_normalize {program : desc.Program} {env : Slice Bool} {origin : Claim}
    {frame : List Claim} {before : desc.Store} {r : RunComputation}
    (h : RunJudgment program env origin frame before r) : restore (normalize r) = r := by
  cases r with
  | fail _ => rfl
  | div => rfl
  | ok pair =>
    rcases pair with ⟨result, after⟩
    cases result with
    | Err _ => rfl
    | Ok pair =>
      rcases pair with ⟨outcome, renewed⟩
      have post : RunPost program env origin frame before after outcome renewed := h
      cases ht : outcome.tag with
      | Refusal => rw [normalize_stopped _ _ _ (Or.inl ht)]; rfl
      | Fault => rw [normalize_stopped _ _ _ (Or.inr ht)]; rfl
      | Ok =>
        let packet := post.returned (Or.inl ht)
        let success : Success := ⟨outcome, packet.claim, ht, packet.resource⟩
        have raw : (outcome, renewed) = success.raw := by
          simp only [Success.raw, success, packet.handle]
        rw [raw, normalize_success]
        rfl

theorem success_iff {program : desc.Program} {env : Slice Bool} {origin : Claim}
    {frame : List Claim} {before : desc.Store} {r : RunComputation}
    (h : RunJudgment program env origin frame before r) (success : Success) (after : desc.Store) :
    normalize r = ok (.Ok success, after) ↔ r = ok (.Ok success.raw, after) := by
  constructor
  · intro hr
    have same := congrArg restore hr
    rwa [restore_normalize h] at same
  · rintro rfl
    exact normalize_success success after

theorem success_post {program : desc.Program} {env : Slice Bool} {origin : Claim}
    {frame : List Claim} {before : desc.Store} {r : RunComputation}
    (h : RunJudgment program env origin frame before r) {success : Success} {after : desc.Store}
    (hr : normalize r = ok (.Ok success, after)) :
    RunPost program env origin frame before after success.outcome success.raw.2 := by
  have call := (success_iff h success after).mp hr
  rwa [call] at h

end Desc.RunResult

/-- info: 'Desc.RunResult.Success' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.RunResult.Success

/-- info: 'Desc.RunResult.Success.raw' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.RunResult.Success.raw

/-- info: 'Desc.RunResult.Success.returned' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.RunResult.Success.returned

/-- info: 'Desc.RunResult.Stop' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.RunResult.Stop

/-- info: 'Desc.RunResult.Computation' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.RunResult.Computation

/-- info: 'Desc.RunResult.normalize' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.RunResult.normalize

/-- info: 'Desc.RunResult.restore' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.RunResult.restore

/-- info: 'Desc.RunResult.normalize_success' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.RunResult.normalize_success

/-- info: 'Desc.RunResult.normalize_stopped' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.RunResult.normalize_stopped

/-- info: 'Desc.RunResult.normalize_restore' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.RunResult.normalize_restore

/-- info: 'Desc.RunResult.restore_normalize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.RunResult.restore_normalize

/-- info: 'Desc.RunResult.success_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.RunResult.success_iff

/-- info: 'Desc.RunResult.success_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.RunResult.success_post
