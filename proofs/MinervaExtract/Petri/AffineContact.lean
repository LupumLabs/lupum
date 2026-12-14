import Petri.AffineHistory
import Petri.AffineResult

/-! The contact caller retains its selection while projecting to finite execution records. -/

namespace Petri.AffineContact

open Aeneas Aeneas.Std Result
open minerva.metis.petri
open MinervaOrder.PetriNet
open Petri.Execution Petri.AffineExecution Petri.AffineSupport Petri.AffineHistory

variable {places : ℕ} {tokens : Net (Fin places) Std.Usize}
variable {source : ValidState tokens} {request : Request} {commit nextCommit : Bool}

def target : ContactExecution source request commit nextCommit → ValidState tokens
  | .inl result => result.2.2.target
  | .inr result => result.2.2.target

def selection (record : ContactExecution source request commit nextCommit) :
    ContactSelection record.first.target :=
  match record with
  | .inl result => result.2.1
  | .inr result => result.2.1

def handoff : ContactExecution source request commit nextCommit → hybrid.Handoff
  | .inl result => .Committed result.2.2.retired
  | .inr result => result.2.2.reason.handoff

def continuation (record : ContactExecution source request commit nextCommit) :
    Execution record.first.target (target record) :=
  match record with
  | .inl result => .returned (.cons result.2.2 (.nil _))
  | .inr result => .stopped (.nil _) result.2.2

def execution (record : ContactExecution source request commit nextCommit) :
    Execution source (target record) :=
  (continuation record).prepend (.cons record.first (.nil _))

theorem second_returned (record : ContactExecution source request commit nextCommit) :
    hybrid.execute record.first.target.owner (selection record).request.val nextCommit =
      ok ((target record).owner, handoff record) := by
  cases record with
  | inl result => exact result.2.2.returned
  | inr result => exact result.2.2.returned

/-- The selector equations use the first call's actual returned owner. -/
theorem selection_sequence (record : ContactExecution source request commit nextCommit) :
    (do
      let (middle, first) ← hybrid.execute source.owner request.val commit
      let numerator ← middle.state.«local».fraction.denominator -
        middle.state.«local».fraction.numerator
      let duration ← affine.AffineDuration.new numerator middle.state.«local».fraction.denominator
      ok (middle, first, numerator, duration)) =
    ok (record.first.target.owner, .Committed record.first.retired,
      (selection record).numerator, .Ok (selection record).duration) := by
  simp only [record.first.returned, bind_tc_ok, uncurry_apply_pair, (selection record).subtracted,
    (selection record).constructed]

/-- This is composition of generated calls, not a separately extracted driver. -/
theorem call_sequence (record : ContactExecution source request commit nextCommit) :
    (do
      let (middle, first) ← hybrid.execute source.owner request.val commit
      let (last, second) ← hybrid.execute middle (selection record).request.val nextCommit
      ok (last, first, second)) =
    ok ((target record).owner, .Committed record.first.retired, handoff record) := by
  simp only [record.first.returned, bind_tc_ok, uncurry_apply_pair, second_returned record]

theorem state_sequence (record : ContactExecution source request commit nextCommit) :
    MinervaExtract.ResultModel.State.chain
      (AffineResult.normalize (hybrid.execute source.owner request.val commit))
      (fun _ middle => AffineResult.normalize
        (hybrid.execute middle (selection record).request.val nextCommit)) =
      AffineResult.normalize (ok ((target record).owner, handoff record)) := by
  rw [record.first.returned]
  change MinervaExtract.ResultModel.State.chain
    (ok (.Ok record.first.retired, record.first.target.owner)) _ = _
  rw [MinervaExtract.ResultModel.State.chain_return, second_returned record]

theorem split_first (record : ContactExecution source request commit nextCommit) :
    (execution record).split 1 =
      ⟨record.first.target, .cons record.first (.nil _), continuation record⟩ :=
  Execution.split_prepend (.cons record.first (.nil _)) (continuation record)

theorem path (record : ContactExecution source request commit nextCommit) :
    (Hybrid.Affine.profile tokens).system.Path (execution record).labels
      source.physical (target record).physical :=
  (execution record).path

theorem attempts (record : ContactExecution source request commit nextCommit) :
    (execution record).attempts = 2 := by
  cases record <;> rfl

theorem returned_spec (record : ContactReturns source request commit nextCommit) :
    (execution (.inl record)).labels.length = 2 ∧
      decode (target (.inl record)).owner.state.«local» = 1 :=
  ⟨rfl, record.contact⟩

theorem interrupted_spec (record : ContactInterrupted source request commit nextCommit) :
    handoff (.inr record) = .Cancelled ∧
      (execution (.inr record)).labels = [label request.val request.property] ∧
      CommittedFrame record.1.target.owner (target (.inr record)).owner := by
  refine ⟨?_, rfl, record.2.2.frame⟩
  change record.2.2.reason.handoff = .Cancelled
  rw [record.cancelled]
  rfl

end Petri.AffineContact

/-- info: 'Petri.AffineContact.second_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.AffineContact.second_returned

/-- info: 'Petri.AffineContact.selection_sequence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.AffineContact.selection_sequence

/-- info: 'Petri.AffineContact.call_sequence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.AffineContact.call_sequence

/-- info: 'Petri.AffineContact.state_sequence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.AffineContact.state_sequence

/-- info: 'Petri.AffineContact.split_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.AffineContact.split_first

/-- info: 'Petri.AffineContact.path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.AffineContact.path

/-- info: 'Petri.AffineContact.attempts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.AffineContact.attempts

/-- info: 'Petri.AffineContact.returned_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.AffineContact.returned_spec

/-- info: 'Petri.AffineContact.interrupted_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.AffineContact.interrupted_spec
