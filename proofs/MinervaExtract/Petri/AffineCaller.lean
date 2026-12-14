import Petri.AffineContact

/-! The extracted bounded caller retains the actual intermediate owner in its witness. -/

namespace Petri.AffineCaller

open Aeneas Aeneas.Std Result WP
open minerva.metis.petri
open MinervaOrder.PetriNet
open Petri.Execution Petri.AffineExecution Petri.AffineSupport

variable {places : ℕ} {tokens : Net (Fin places) Std.Usize}
variable {source : ValidState tokens} {request : Request} {commit nextCommit : Bool}

def stoppedOutcome : Stop → hybrid.contact.Outcome
  | .refused error => .Refused error
  | .cancelled => .Cancelled

def selectedRecord (record : ContactExecution source request commit nextCommit) : hybrid.contact.Record :=
  ⟨request.val, commit, nextCommit, .Selected record.first.retired
    record.first.target.owner.state.«local» (AffineContact.selection record).numerator
    (AffineContact.selection record).duration (AffineContact.handoff record)⟩

theorem stopped_returned (first : Interrupted source request commit) :
    hybrid.contact.execute source.owner request.val commit nextCommit =
      ok (first.target.owner, ⟨request.val, commit, nextCommit, stoppedOutcome first.reason⟩) := by
  have returned := first.returned
  cases reason : first.reason <;>
    simp_all only [Stop.handoff, stoppedOutcome, hybrid.contact.execute, bind_tc_ok, uncurry_apply_pair]

theorem selected_returned (record : ContactExecution source request commit nextCommit) :
    hybrid.contact.execute source.owner request.val commit nextCommit =
      ok ((AffineContact.target record).owner, selectedRecord record) := by
  have second := AffineContact.second_returned record
  simp only [ContactSelection.request] at second
  simp only [hybrid.contact.execute, record.first.returned, bind_tc_ok, uncurry_apply_pair,
    execution.PetriExecution.local, affine.AffineContent.denominator, affine.AffineContent.numerator,
    affine.rational.Positive.get, (AffineContact.selection record).subtracted,
    (AffineContact.selection record).constructed, second, selectedRecord]

private theorem contact_zero (content : affine.AffineContent) (valid : ContentValid content)
    (atContact : content.fraction.numerator.val = content.fraction.denominator.val) :
    content.fraction.denominator - content.fraction.numerator = ok 0#u64 ∧
      affine.AffineDuration.new 0#u64 content.fraction.denominator = ok (.Err .Zero) := by
  obtain ⟨numerator, subtracted, amount⟩ := spec_imp_exists
    (U64.sub_spec (x := content.fraction.denominator) (y := content.fraction.numerator) valid.bound)
  have zero : numerator = 0#u64 := by scalar_tac
  have nonzero : content.fraction.denominator ≠ 0#u64 := by
    have positive := valid.denominator
    scalar_tac
  refine ⟨by simpa only [zero] using subtracted, ?_⟩
  simp [affine.AffineDuration.new, affine.rational.Positive.new, nonzero]

theorem at_contact_returned (first : Supported source request commit)
    (atContact : first.target.owner.state.«local».fraction.numerator.val =
      first.target.owner.state.«local».fraction.denominator.val) :
    hybrid.contact.execute source.owner request.val commit nextCommit =
      ok (first.target.owner, ⟨request.val, commit, nextCommit,
        .SelectionRefused first.retired first.target.owner.state.«local» .Zero⟩) := by
  obtain ⟨subtracted, constructed⟩ := contact_zero _ first.target.content atContact
  simp only [hybrid.contact.execute, first.returned, bind_tc_ok, uncurry_apply_pair,
    execution.PetriExecution.local, affine.AffineContent.denominator, affine.AffineContent.numerator,
    affine.rational.Positive.get, subtracted, constructed]

inductive Run (source : ValidState tokens) (request : Request) (commit nextCommit : Bool) where
  | stopped (first : Interrupted source request commit)
  | atContact (first : Supported source request commit)
      (atContact : first.target.owner.state.«local».fraction.numerator.val =
        first.target.owner.state.«local».fraction.denominator.val)
  | selected (record : ContactExecution source request commit nextCommit)

def Run.target : Run source request commit nextCommit → ValidState tokens
  | .stopped first => first.target
  | .atContact first _ => first.target
  | .selected record => AffineContact.target record

def Run.record : Run source request commit nextCommit → hybrid.contact.Record
  | .stopped first => ⟨request.val, commit, nextCommit, stoppedOutcome first.reason⟩
  | .atContact first _ => ⟨request.val, commit, nextCommit,
      .SelectionRefused first.retired first.target.owner.state.«local» .Zero⟩
  | .selected record => selectedRecord record

def Run.execution (run : Run source request commit nextCommit) :
    AffineHistory.Execution source run.target :=
  match run with
  | .stopped first => .stopped (.nil _) first
  | .atContact first _ => .returned (.cons first (.nil _))
  | .selected record => AffineContact.execution record

theorem Run.returned (run : Run source request commit nextCommit) :
    hybrid.contact.execute source.owner request.val commit nextCommit =
      ok (run.target.owner, run.record) := by
  cases run with
  | stopped first => exact stopped_returned first
  | atContact first atContact => exact at_contact_returned first atContact
  | selected record => exact selected_returned record

theorem execute_spec (source : ValidState tokens) (request : Request) (commit nextCommit : Bool) :
    ∃ run : Run source request commit nextCommit,
      hybrid.contact.execute source.owner request.val commit nextCommit =
        ok (run.target.owner, run.record) := by
  obtain ⟨first⟩ := execute_supported source request commit
  cases first with
  | inr first => exact ⟨.stopped first, stopped_returned first⟩
  | inl first =>
    by_cases below : first.target.owner.state.«local».fraction.numerator.val <
        first.target.owner.state.«local».fraction.denominator.val
    · obtain ⟨selection⟩ := contact_selected first.target below
      obtain ⟨second⟩ := execute_supported first.target selection.request nextCommit
      cases second with
      | inl second => exact ⟨.selected (.inl ⟨first, selection, second⟩), selected_returned _⟩
      | inr second => exact ⟨.selected (.inr ⟨first, selection, second⟩), selected_returned _⟩
    · have bound := first.target.content.bound
      have atContact : first.target.owner.state.«local».fraction.numerator.val =
          first.target.owner.state.«local».fraction.denominator.val := by omega
      exact ⟨.atContact first atContact, at_contact_returned first atContact⟩

/-- Every actual valid return has a witness retaining its internal call equations. -/
theorem execute_result (source : ValidState tokens) (request : Request) (commit nextCommit : Bool)
    (target : State) (record : hybrid.contact.Record)
    (returned : hybrid.contact.execute source.owner request.val commit nextCommit = ok (target, record)) :
    ∃ run : Run source request commit nextCommit, run.target.owner = target ∧ run.record = record := by
  obtain ⟨run, specification⟩ := execute_spec source request commit nextCommit
  rw [returned] at specification
  cases specification
  exact ⟨run, rfl, rfl⟩

theorem Run.path (run : Run source request commit nextCommit) :
    (Hybrid.Affine.profile tokens).system.Path run.execution.labels source.physical run.target.physical :=
  run.execution.path

/-- Counts represented affine calls, including cancellation, independently of firing budget. -/
def attempts (record : hybrid.contact.Record) : ℕ :=
  match record.outcome with
  | .Selected .. => 2
  | _ => 1

theorem Run.attempts (run : Run source request commit nextCommit) :
    run.execution.attempts = attempts run.record := by
  cases run with
  | stopped first =>
    cases reason : first.reason <;>
      simp only [execution, AffineHistory.Execution.attempts, AffineHistory.History.length,
        record, AffineCaller.attempts, reason, stoppedOutcome]
  | atContact first atContact => rfl
  | selected record => exact AffineContact.attempts record

theorem Run.attempt_bound (run : Run source request commit nextCommit) :
    run.execution.attempts ≤ 2 := by
  rw [run.attempts]
  unfold AffineCaller.attempts
  split <;> omega

theorem Run.selection_refusal_zero (run : Run source request commit nextCommit)
    (retired middle : affine.AffineContent) (error : affine.AffineDurationError)
    (refused : run.record.outcome = .SelectionRefused retired middle error) : error = .Zero := by
  cases run with
  | stopped first =>
    cases reason : first.reason <;> simp [record, reason, stoppedOutcome] at refused
  | atContact first atContact =>
    change hybrid.contact.Outcome.SelectionRefused _ _ .Zero = _ at refused
    cases refused
    rfl
  | selected record => simp [Run.record, selectedRecord] at refused

end Petri.AffineCaller

/-- info: 'Petri.AffineCaller.stopped_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.AffineCaller.stopped_returned

/-- info: 'Petri.AffineCaller.selected_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.AffineCaller.selected_returned

/-- info: 'Petri.AffineCaller.at_contact_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.AffineCaller.at_contact_returned

/-- info: 'Petri.AffineCaller.Run.returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.AffineCaller.Run.returned

/-- info: 'Petri.AffineCaller.execute_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.AffineCaller.execute_spec

/-- info: 'Petri.AffineCaller.execute_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.AffineCaller.execute_result

/-- info: 'Petri.AffineCaller.Run.path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.AffineCaller.Run.path

/-- info: 'Petri.AffineCaller.Run.attempts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.AffineCaller.Run.attempts

/-- info: 'Petri.AffineCaller.Run.attempt_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.AffineCaller.Run.attempt_bound

/-- info: 'Petri.AffineCaller.Run.selection_refusal_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.AffineCaller.Run.selection_refusal_zero
