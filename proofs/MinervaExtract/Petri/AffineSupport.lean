import Petri.AffineExecution

/-! Actual affine returns support physical paths and outcome-sensitive continuation. -/

namespace Petri.AffineSupport

open Aeneas Aeneas.Std Result
open minerva.metis.petri
open MinervaOrder.PetriNet
open Petri.Execution Petri.AffineExecution

variable {places : ℕ} {tokens : Net (Fin places) Std.Usize}

/-- These are invariants of a generated state, not a native ownership capability. -/
structure ValidState (tokens : Net (Fin places) Std.Usize) where
  owner : State
  shape : Shape owner
  content : ContentValid owner.state.«local»
  model : TokenModel owner places tokens

abbrev Request := { request : hybrid.AffineRequest // RequestValid request }

noncomputable def ValidState.physical (source : ValidState tokens) :
    (Hybrid.Affine.profile tokens).State :=
  state tokens source.owner source.content

private theorem model_after {source target : State} {request : hybrid.AffineRequest}
    {commit : Bool} {outcome : hybrid.Handoff}
    (specification : Petri.AffineExecution.HandoffSpec source request commit target outcome)
    (shape : Shape source) (model : TokenModel source places tokens) :
    TokenModel target places tokens := by
  have sameNet : target.net = source.net := by cases specification <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [(specification.shape shape).marking, sameNet, ← shape.marking]
    exact model.width
  · intro action transition selected p
    rw [sameNet] at selected
    exact model.pre action transition selected p
  · intro action transition selected p
    rw [sameNet] at selected
    exact model.post action transition selected p

def ValidState.after (source : ValidState tokens) (request : Request) (commit : Bool)
    (target : State) (outcome : hybrid.Handoff)
    (returned : hybrid.execute source.owner request.val commit = ok (target, outcome)) :
    ValidState tokens :=
  let specification := execute_result source.owner target source.shape source.content
    request.val request.property commit outcome returned
  ⟨target, specification.shape source.shape,
    specification.content source.content request.property, model_after specification source.shape source.model⟩

structure Supported (source : ValidState tokens) (request : Request) (commit : Bool) where
  target : ValidState tokens
  retired : affine.AffineContent
  returned : hybrid.execute source.owner request.val commit = ok (target.owner, .Committed retired)

def supported_commit (source : ValidState tokens) (request : Request) (commit : Bool)
    (target : State) (retired : affine.AffineContent)
    (returned : hybrid.execute source.owner request.val commit = ok (target, .Committed retired)) :
    Supported source request commit :=
  ⟨source.after request commit target (.Committed retired) returned, retired, returned⟩

noncomputable def Supported.accepted {source : ValidState tokens} {request : Request} {commit : Bool}
    (result : Supported source request commit) :
    Hybrid.Accepted (Hybrid.Affine.profile tokens) source.physical
      (label request.val request.property) :=
  let accepted := Petri.AffineExecution.accepted_commit source.owner result.target.owner
    source.shape source.content request.val request.property commit result.retired result.returned
    tokens source.model
  ⟨result.target.physical, by
    have step := accepted.val.step
    rw [accepted.property] at step
    exact step⟩

private theorem retired_of_commit {source target : State} {request : hybrid.AffineRequest}
    {commit : Bool} {retired : affine.AffineContent}
    (specification : Petri.AffineExecution.HandoffSpec source request commit target (.Committed retired)) :
    retired = source.state.«local» := by
  cases specification <;> rfl

theorem Supported.retired_source {source : ValidState tokens} {request : Request} {commit : Bool}
    (result : Supported source request commit) : result.retired = source.owner.state.«local» :=
  retired_of_commit (execute_result source.owner result.target.owner source.shape source.content
    request.val request.property commit (.Committed result.retired) result.returned)

theorem Supported.path {source : ValidState tokens} {request : Request} {commit : Bool}
    (result : Supported source request commit) :
    (Hybrid.Affine.profile tokens).system.Path [label request.val request.property]
      source.physical result.target.physical :=
  result.accepted.path _

theorem Supported.then_path {source : ValidState tokens} {request next : Request} {commit nextCommit : Bool}
    (first : Supported source request commit) (second : Supported first.target next nextCommit) :
    (Hybrid.Affine.profile tokens).system.Path
      [label request.val request.property, label next.val next.property]
      source.physical second.target.physical :=
  first.accepted.then_path _ second.accepted

inductive Stop where
  | refused (reason : hybrid.AffinePreparationError)
  | cancelled

def Stop.handoff : Stop → hybrid.Handoff
  | .refused reason => .Refused reason
  | .cancelled => .Cancelled

structure Interrupted (source : ValidState tokens) (request : Request) (commit : Bool) where
  target : ValidState tokens
  reason : Stop
  returned : hybrid.execute source.owner request.val commit = ok (target.owner, reason.handoff)

theorem Interrupted.frame {source : ValidState tokens} {request : Request} {commit : Bool}
    (result : Interrupted source request commit) : CommittedFrame source.owner result.target.owner := by
  have specification := execute_result source.owner result.target.owner source.shape source.content
    request.val request.property commit result.reason.handoff result.returned
  apply specification.refusal_frame
  cases result.reason <;> simp [Stop.handoff]

theorem Interrupted.physical {source : ValidState tokens} {request : Request} {commit : Bool}
    (result : Interrupted source request commit) : result.target.physical = source.physical := by
  apply Subtype.ext
  apply Prod.ext
  · change (fun p : Fin places => count (row result.target.owner.state.marking) p.val) = _
    rw [result.frame.2.1]
    rfl
  · change decode result.target.owner.state.«local» = decode source.owner.state.«local»
    rw [result.frame.2.2.1]

theorem Supported.interrupted_path {source : ValidState tokens} {request next : Request}
    {commit nextCommit : Bool} (first : Supported source request commit)
    (second : Interrupted first.target next nextCommit) :
    (Hybrid.Affine.profile tokens).system.Path [label request.val request.property]
      source.physical second.target.physical := by
  rw [second.physical]
  exact first.path

abbrev Outcome (source : ValidState tokens) (request : Request) (commit : Bool) :=
  Supported source request commit ⊕ Interrupted source request commit

/-- Each normal branch retains its actual owner; outer failure is excluded by the source invariants. -/
theorem execute_supported (source : ValidState tokens) (request : Request) (commit : Bool) :
    Nonempty (Outcome source request commit) := by
  obtain ⟨target, outcome, returned, _⟩ :=
    execute_spec source.owner source.shape source.content request.val request.property commit
  cases outcome with
  | Committed retired => exact ⟨.inl (supported_commit source request commit target retired returned)⟩
  | Refused reason =>
    exact ⟨.inr ⟨source.after request commit target (.Refused reason) returned, .refused reason, returned⟩⟩
  | Cancelled =>
    exact ⟨.inr ⟨source.after request commit target .Cancelled returned, .cancelled, returned⟩⟩

structure ContactSelection (source : ValidState tokens) where
  numerator : Std.U64
  duration : affine.AffineDuration
  subtracted : source.owner.state.«local».fraction.denominator -
    source.owner.state.«local».fraction.numerator = ok numerator
  constructed : affine.AffineDuration.new numerator source.owner.state.«local».fraction.denominator =
    ok (.Ok duration)
  positive : DurationValid duration
  amount : Petri.Affine.durationValue duration = 1 - Petri.Affine.fractionValue source.owner.state.«local».fraction

def ContactSelection.request {source : ValidState tokens} (selection : ContactSelection source) : Request :=
  ⟨.Delay selection.duration, selection.positive⟩

theorem contact_selected (source : ValidState tokens)
    (below : source.owner.state.«local».fraction.numerator.val <
      source.owner.state.«local».fraction.denominator.val) : Nonempty (ContactSelection source) := by
  obtain ⟨numerator, duration, subtracted, constructed, positive, amount⟩ :=
    contact_duration source.owner.state.«local» source.content below
  exact ⟨⟨numerator, duration, subtracted, constructed, positive, amount⟩⟩

theorem ContactSelection.admitted {source : ValidState tokens} (selection : ContactSelection source) :
    ∃ segment, affine.AffineContent.advance source.owner.state.«local» selection.duration = ok (.Ok segment) ∧
      Petri.Affine.SegmentResult source.owner.state.«local» selection.duration (.Ok segment) := by
  have positive : 0 < Petri.Affine.endpointDenominator source.owner.state.«local» selection.duration :=
    Nat.mul_pos source.content.denominator selection.positive.denominator
  have value : (Petri.Affine.endpointNumerator source.owner.state.«local» selection.duration : ℚ) /
      Petri.Affine.endpointDenominator source.owner.state.«local» selection.duration = 1 := by
    rw [Petri.Affine.endpoint_value _ _ source.content.denominator selection.positive.denominator,
      selection.amount]
    ring
  have equal : Petri.Affine.endpointNumerator source.owner.state.«local» selection.duration =
      Petri.Affine.endpointDenominator source.owner.state.«local» selection.duration := by
    have nonzero : (Petri.Affine.endpointDenominator source.owner.state.«local» selection.duration : ℚ) ≠ 0 := by
      exact_mod_cast positive.ne'
    exact_mod_cast (div_eq_one_iff_eq nonzero).mp value
  obtain ⟨result, returned, specification⟩ := Petri.Affine.advance_spec source.owner.state.«local»
    selection.duration source.content.denominator source.content.bound selection.positive.denominator
  cases result with
  | Ok segment => exact ⟨segment, returned, specification⟩
  | Err error =>
    cases error with
    | OutsideDomain => simp [Petri.Affine.SegmentResult, equal] at specification
    | Representation =>
      simp [Petri.Affine.SegmentResult, equal, Nat.div_self positive,
        U64.max, U64.numBits, UScalarTy.numBits] at specification

theorem ContactSelection.not_refused {source : ValidState tokens} (selection : ContactSelection source)
    (commit : Bool) (target : State) (reason : hybrid.AffinePreparationError) :
    hybrid.execute source.owner selection.request.val commit ≠ ok (target, .Refused reason) := by
  obtain ⟨segment, returned, _⟩ := selection.admitted
  cases commit <;>
    simp [hybrid.execute, ContactSelection.request, hybrid.PetriExecution0AffineContent.prepare_affine,
      returned, hybrid.AffineStep.commit, affine.AffineSegment.impl.target, core.mem.replace]

abbrev ContactReturns (source : ValidState tokens) (request : Request) (commit nextCommit : Bool) :=
  Sigma fun first : Supported source request commit =>
    Sigma fun selection : ContactSelection first.target =>
      Supported first.target selection.request nextCommit

abbrev ContactInterrupted (source : ValidState tokens) (request : Request) (commit nextCommit : Bool) :=
  Sigma fun first : Supported source request commit =>
    Sigma fun selection : ContactSelection first.target =>
      Interrupted first.target selection.request nextCommit

theorem ContactReturns.path {source : ValidState tokens} {request : Request} {commit nextCommit : Bool}
    (result : ContactReturns source request commit nextCommit) :
    (Hybrid.Affine.profile tokens).system.Path
      [label request.val request.property, label result.2.1.request.val result.2.1.request.property]
      source.physical result.2.2.target.physical :=
  result.1.then_path result.2.2

theorem ContactReturns.contact {source : ValidState tokens} {request : Request} {commit nextCommit : Bool}
    (result : ContactReturns source request commit nextCommit) :
    decode result.2.2.target.owner.state.«local» = 1 := by
  have endpoint := result.2.2.accepted.step.2.endpoint
  change decode result.2.2.target.owner.state.«local» =
    decode result.1.target.owner.state.«local» + (Petri.Affine.durationValue result.2.1.duration : ℝ) at endpoint
  have amount : (Petri.Affine.durationValue result.2.1.duration : ℝ) =
      1 - decode result.1.target.owner.state.«local» := by
    unfold decode
    exact_mod_cast result.2.1.amount
  rw [amount] at endpoint
  linarith

theorem ContactInterrupted.path {source : ValidState tokens} {request : Request} {commit nextCommit : Bool}
    (result : ContactInterrupted source request commit nextCommit) :
    (Hybrid.Affine.profile tokens).system.Path [label request.val request.property]
      source.physical result.2.2.target.physical :=
  result.1.interrupted_path result.2.2

theorem ContactInterrupted.cancelled {source : ValidState tokens} {request : Request} {commit nextCommit : Bool}
    (result : ContactInterrupted source request commit nextCommit) : result.2.2.reason = .cancelled := by
  have returned := result.2.2.returned
  cases reason : result.2.2.reason with
  | cancelled => rfl
  | refused error =>
    rw [reason] at returned
    exact False.elim (result.2.1.not_refused nextCommit result.2.2.target.owner error returned)

abbrev ContactExecution (source : ValidState tokens) (request : Request) (commit nextCommit : Bool) :=
  ContactReturns source request commit nextCommit ⊕ ContactInterrupted source request commit nextCommit

def ContactExecution.first {source : ValidState tokens} {request : Request} {commit nextCommit : Bool} :
    ContactExecution source request commit nextCommit → Supported source request commit
  | .inl result => result.1
  | .inr result => result.1

/-- The first call must commit; the second may return its typed stop and the committed prefix. -/
theorem execute_then_contact_supported (source : ValidState tokens) (request : Request)
    (commit nextCommit : Bool) (middle : State) (retired : affine.AffineContent)
    (returned : hybrid.execute source.owner request.val commit = ok (middle, .Committed retired))
    (below : middle.state.«local».fraction.numerator.val < middle.state.«local».fraction.denominator.val) :
    ∃ result : ContactExecution source request commit nextCommit,
      result.first.target.owner = middle ∧ result.first.retired = retired := by
  let first := supported_commit source request commit middle retired returned
  obtain ⟨selection⟩ := contact_selected first.target below
  obtain ⟨second⟩ := execute_supported first.target selection.request nextCommit
  cases second with
  | inl result => exact ⟨.inl ⟨first, selection, result⟩, rfl, rfl⟩
  | inr result => exact ⟨.inr ⟨first, selection, result⟩, rfl, rfl⟩

end Petri.AffineSupport

/-- info: 'Petri.AffineSupport.Supported.retired_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.AffineSupport.Supported.retired_source

/-- info: 'Petri.AffineSupport.Supported.path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.AffineSupport.Supported.path

/-- info: 'Petri.AffineSupport.Supported.then_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.AffineSupport.Supported.then_path

/-- info: 'Petri.AffineSupport.Interrupted.frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.AffineSupport.Interrupted.frame

/-- info: 'Petri.AffineSupport.Interrupted.physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.AffineSupport.Interrupted.physical

/-- info: 'Petri.AffineSupport.Supported.interrupted_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.AffineSupport.Supported.interrupted_path

/-- info: 'Petri.AffineSupport.execute_supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.AffineSupport.execute_supported

/-- info: 'Petri.AffineSupport.contact_selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.AffineSupport.contact_selected

/-- info: 'Petri.AffineSupport.ContactReturns.path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.AffineSupport.ContactReturns.path

/-- info: 'Petri.AffineSupport.ContactInterrupted.path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.AffineSupport.ContactInterrupted.path

/-- info: 'Petri.AffineSupport.execute_then_contact_supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.AffineSupport.execute_then_contact_supported

/-- info: 'Petri.AffineSupport.supported_commit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.AffineSupport.supported_commit

/-- info: 'Petri.AffineSupport.Supported.accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.AffineSupport.Supported.accepted

/-- info: 'Petri.AffineSupport.ContactReturns.contact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.AffineSupport.ContactReturns.contact

/-- info: 'Petri.AffineSupport.ContactSelection.admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.AffineSupport.ContactSelection.admitted

/-- info: 'Petri.AffineSupport.ContactSelection.not_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.AffineSupport.ContactSelection.not_refused

/-- info: 'Petri.AffineSupport.ContactInterrupted.cancelled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.AffineSupport.ContactInterrupted.cancelled
