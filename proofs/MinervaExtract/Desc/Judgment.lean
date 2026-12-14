import Desc.OwnershipEvaluation
import ResultModel.State

/-!
# A concrete owned execution judgment

The Cartesian inputs are a description and its environment. Claims interpret
selected authority against the actual store. This is an extracted-call
judgment, not a source ownership checker or a native evidence algebra.
-/

open Aeneas Aeneas.Std Result
open affectio

namespace Desc

abbrev RunComputation := MinervaExtract.ResultModel.State.Computation
  (desc.Outcome × Option desc.Handle) desc.Refusal desc.Store

/-- Cartesian source data with evidence of the actual generated admission. -/
structure Request where
  program : desc.Program
  env : Slice Bool
  admitted : desc.Program.new program.arity program.steps = ok (.Ok program)
  environment : env.val.length = program.arity.val

/-- Accepted execution retains observations even when the protocol refuses or faults. -/
structure RunPost (program : desc.Program) (env : Slice Bool) (origin : Claim)
    (frame : List Claim) (before after : desc.Store)
    (outcome : desc.Outcome) (renewed : Option desc.Handle) : Prop where
  owns : RunOwns after origin.handle outcome renewed frame
  shape : OutcomeShape outcome
  trace : after.trace.val = before.trace.val ++ outcome.trace.val
  stale : desc.Store.view after origin.handle = ok (.Err .Stale)
  provenance : RunProvenance program env origin.state outcome

/-- The judgment excludes outer failure under the admitted scope and capacity premises. -/
def RunJudgment (program : desc.Program) (env : Slice Bool) (origin : Claim)
    (frame : List Claim) (before : desc.Store) : RunComputation → Prop
  | .ok (.Ok (outcome, renewed), after) => RunPost program env origin frame before after outcome renewed
  | .ok (.Err _, after) => after = before
  | .fail _ | .div => False

theorem Owns.run_judgment {before : desc.Store} {origin : Claim} {frame : List Claim}
    (h : Owns before (origin :: frame)) (program : desc.Program) (env : Slice Bool)
    (hs : Scoped program) (hroom : StoreRunRoom before program origin.state) :
    RunJudgment program env origin frame before
      (desc.Store.run before program origin.handle env) := by
  obtain ⟨result, after, hr, hp⟩ := h.run program env hs hroom
  rw [hr]
  cases result with
  | Err _ => exact hp
  | Ok pair => exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2⟩

/-- The immutable returned index and its handle cannot be replaced independently. -/
structure Returned (outcome : desc.Outcome) (renewed : Option desc.Handle) where
  claim : Claim
  resource : outcome.resource = some claim.state
  handle : renewed = some claim.handle

/-- Metadata comes from the actual return; authority comes from `RunPost.owns`. -/
def RunPost.returned {program : desc.Program} {env : Slice Bool} {origin : Claim}
    {frame : List Claim} {before after : desc.Store} {outcome : desc.Outcome}
    {renewed : Option desc.Handle}
    (h : RunPost program env origin frame before after outcome renewed)
    (ht : outcome.tag = .Ok ∨ outcome.tag = .Refusal) : Returned outcome renewed := by
  cases hr : outcome.resource with
  | none =>
    have impossible : False := by
      rcases ht with ht | ht <;> simpa [OutcomeShape, ht, hr] using h.shape
    exact impossible.elim
  | some state =>
    cases hh : renewed with
    | none => exact (show False by simpa [RunOwns, hr, hh] using h.owns).elim
    | some handle => exact ⟨⟨handle, state⟩, hr, rfl⟩

theorem RunPost.returned_owns {program : desc.Program} {env : Slice Bool} {origin : Claim}
    {frame : List Claim} {before after : desc.Store} {outcome : desc.Outcome}
    {renewed : Option desc.Handle}
    (h : RunPost program env origin frame before after outcome renewed)
    (packet : Returned outcome renewed) :
    Owns after (packet.claim :: frame) ∧ resourceId packet.claim.handle = resourceId origin.handle := by
  simpa [RunOwns, packet.resource, packet.handle] using h.owns

theorem RunPost.returned_state {program : desc.Program} {env : Slice Bool} {origin : Claim}
    {frame : List Claim} {before after : desc.Store} {outcome : desc.Outcome}
    {renewed : Option desc.Handle}
    (h : RunPost program env origin frame before after outcome renewed)
    (packet : Returned outcome renewed) : RunState program env origin.state outcome packet.claim.state := by
  obtain ⟨state, hs, _⟩ := h.provenance.realized_state
  have heq := hs.returned packet.resource
  cases heq
  exact hs

theorem Returned.unique {outcome : desc.Outcome} {renewed : Option desc.Handle}
    (first second : Returned outcome renewed) : first = second := by
  have hs := Option.some.inj (first.resource.symm.trans second.resource)
  have hh := Option.some.inj (first.handle.symm.trans second.handle)
  cases first with
  | mk first hr hh' =>
    cases second with
    | mk second hr' hh'' =>
      have hc : first = second := by cases first; cases second; cases hs; cases hh; rfl
      cases hc
      rfl

theorem RunPost.frame {program : desc.Program} {env : Slice Bool} {origin : Claim}
    {frame : List Claim} {before after : desc.Store} {outcome : desc.Outcome}
    {renewed : Option desc.Handle}
    (h : RunPost program env origin frame before after outcome renewed) : Owns after frame := by
  have ho := h.owns
  cases hr : outcome.resource <;> cases hh : renewed <;> simp only [RunOwns, hr, hh] at ho
  · exact ho
  · exact ho.1.tail

theorem RunJudgment.observation {program : desc.Program} {env : Slice Bool} {origin : Claim}
    {frame : List Claim} {before : desc.Store} {r : RunComputation}
    (h : RunJudgment program env origin frame before r) (hf : Owns before frame) :
    ∃ result after events, r = ok (result, after) ∧ Owns after frame ∧
      after.trace.val = before.trace.val ++ events := by
  cases r with
  | fail _ => exact h.elim
  | div => exact h.elim
  | ok pair =>
    rcases pair with ⟨result, after⟩
    cases result with
    | Err reason =>
      have heq : after = before := h
      subst after
      exact ⟨.Err reason, before, [], rfl, hf, by simp⟩
    | Ok pair =>
      rcases pair with ⟨outcome, renewed⟩
      have post : RunPost program env origin frame before after outcome renewed := h
      exact ⟨.Ok (outcome, renewed), after, outcome.trace.val, rfl, post.frame, post.trace⟩

/-- The raw dispatcher enters the continuation only for protocol success. -/
def thenRun (first : RunComputation)
    (next : desc.Outcome → Option desc.Handle → desc.Store → RunComputation) : RunComputation :=
  MinervaExtract.ResultModel.State.chain first (fun result after =>
    match result.1.tag with
    | .Ok => next result.1 result.2 after
    | .Refusal | .Fault => ok (.Ok result, after))

theorem thenRun_success (outcome : desc.Outcome) (renewed : Option desc.Handle)
    (after : desc.Store) (ht : outcome.tag = .Ok)
    (next : desc.Outcome → Option desc.Handle → desc.Store → RunComputation) :
    thenRun (ok (.Ok (outcome, renewed), after)) next = next outcome renewed after := by
  simp [thenRun, MinervaExtract.ResultModel.State.chain_return, ht]

theorem thenRun_stopped (outcome : desc.Outcome) (renewed : Option desc.Handle)
    (after : desc.Store) (ht : outcome.tag = .Refusal ∨ outcome.tag = .Fault)
    (next : desc.Outcome → Option desc.Handle → desc.Store → RunComputation) :
    thenRun (ok (.Ok (outcome, renewed), after)) next = ok (.Ok (outcome, renewed), after) := by
  rcases ht with ht | ht <;>
    simp [thenRun, MinervaExtract.ResultModel.State.chain_return, ht]

theorem thenRun_startup (reason : desc.Refusal) (after : desc.Store)
    (next : desc.Outcome → Option desc.Handle → desc.Store → RunComputation) :
    thenRun (ok (.Err reason, after)) next = ok (.Err reason, after) := rfl

theorem thenRun_fail (error : Error)
    (next : desc.Outcome → Option desc.Handle → desc.Store → RunComputation) :
    thenRun (fail error) next = fail error := rfl

theorem thenRun_div
    (next : desc.Outcome → Option desc.Handle → desc.Store → RunComputation) :
    thenRun div next = div := rfl

theorem thenRun_assoc (r : RunComputation)
    (first second : desc.Outcome → Option desc.Handle → desc.Store → RunComputation) :
    thenRun (thenRun r first) second =
      thenRun r (fun outcome handle after => thenRun (first outcome handle after) second) := by
  cases r with
  | fail _ => rfl
  | div => rfl
  | ok pair =>
    rcases pair with ⟨result, after⟩
    cases result with
    | Err _ => rfl
    | Ok pair =>
      rcases pair with ⟨outcome, renewed⟩
      cases ht : outcome.tag <;>
        simp [thenRun, MinervaExtract.ResultModel.State.chain_return, ht]

/-- The derivation retains the producer when a continuation advances its owner. -/
inductive RunSequence (program : desc.Program) (env : Slice Bool) (origin : Claim)
    (frame : List Claim) (before : desc.Store)
    (next : desc.Outcome → desc.State → Request) : RunComputation → Prop
  | startup (reason after)
      (call : desc.Store.run before program origin.handle env = ok (.Err reason, after))
      (unchanged : after = before) : RunSequence program env origin frame before next (ok (.Err reason, after))
  | stopped (outcome renewed after)
      (call : desc.Store.run before program origin.handle env = ok (.Ok (outcome, renewed), after))
      (post : RunPost program env origin frame before after outcome renewed)
      (tag : outcome.tag = .Refusal ∨ outcome.tag = .Fault) :
      RunSequence program env origin frame before next (ok (.Ok (outcome, renewed), after))
  | continued (outcome renewed after) (packet : Returned outcome renewed)
      (call : desc.Store.run before program origin.handle env = ok (.Ok (outcome, renewed), after))
      (post : RunPost program env origin frame before after outcome renewed)
      (tag : outcome.tag = .Ok)
      (judgment : RunJudgment (next outcome packet.claim.state).program (next outcome packet.claim.state).env
        packet.claim frame after
        (desc.Store.run after (next outcome packet.claim.state).program packet.claim.handle
          (next outcome packet.claim.state).env)) :
      RunSequence program env origin frame before next
        (desc.Store.run after (next outcome packet.claim.state).program packet.claim.handle
          (next outcome packet.claim.state).env)

/-- Admission excludes malformed raw pairs; the dispatcher rejects them. -/
def runNext (next : desc.Outcome → desc.State → Request)
    (outcome : desc.Outcome) (renewed : Option desc.Handle) (after : desc.Store) : RunComputation :=
  match outcome.resource, renewed with
  | some state, some handle => desc.Store.run after (next outcome state).program handle (next outcome state).env
  | _, _ => fail .assertionFailure

/-- Capacity is discharged at the actual return; descriptions carry generated admission. -/
theorem Owns.sequence {before : desc.Store} {origin : Claim} {frame : List Claim}
    (h : Owns before (origin :: frame)) (request : Request)
    (hroom : StoreRunRoom before request.program origin.state)
    (next : desc.Outcome → desc.State → Request)
    (room : ∀ outcome renewed after (packet : Returned outcome renewed),
      desc.Store.run before request.program origin.handle request.env = ok (.Ok (outcome, renewed), after) →
      RunPost request.program request.env origin frame before after outcome renewed → outcome.tag = .Ok →
      StoreRunRoom after (next outcome packet.claim.state).program packet.claim.state) :
    RunSequence request.program request.env origin frame before next
      (thenRun (desc.Store.run before request.program origin.handle request.env) (runNext next)) := by
  have hs := admitted_scoped request.admitted
  obtain ⟨result, after, hr, hp⟩ := h.run request.program request.env hs hroom
  have hj := h.run_judgment request.program request.env hs hroom
  rw [hr] at hj ⊢
  cases result with
  | Err reason => exact .startup reason after hr hp
  | Ok pair =>
    rcases pair with ⟨outcome, renewed⟩
    have post : RunPost request.program request.env origin frame before after outcome renewed := hj
    cases ht : outcome.tag with
    | Refusal =>
      rw [thenRun_stopped _ _ _ (Or.inl ht)]
      exact .stopped outcome renewed after hr post (Or.inl ht)
    | Fault =>
      rw [thenRun_stopped _ _ _ (Or.inr ht)]
      exact .stopped outcome renewed after hr post (Or.inr ht)
    | Ok =>
      let packet := post.returned (Or.inl ht)
      have ho := (post.returned_owns packet).1
      rw [thenRun_success _ _ _ ht]
      simp only [runNext, packet.resource, packet.handle]
      exact .continued outcome renewed after packet hr post ht
        (ho.run_judgment _ _ (admitted_scoped (next outcome packet.claim.state).admitted)
          (room outcome renewed after packet hr post ht))

/-- Sequential execution preserves the frame and concatenates the complete producer prefix. -/
theorem RunSequence.observation {program : desc.Program} {env : Slice Bool} {origin : Claim}
    {frame : List Claim} {before : desc.Store}
    {next : desc.Outcome → desc.State → Request} {r : RunComputation}
    (h : RunSequence program env origin frame before next r) (hf : Owns before frame) :
    ∃ result after events, r = ok (result, after) ∧ Owns after frame ∧
      after.trace.val = before.trace.val ++ events := by
  cases h with
  | startup reason after call unchanged =>
    subst after
    exact ⟨.Err reason, before, [], rfl, hf, by simp⟩
  | stopped outcome renewed after call post tag =>
    exact ⟨.Ok (outcome, renewed), after, outcome.trace.val, rfl, post.frame, post.trace⟩
  | continued outcome renewed after packet call post tag judgment =>
    obtain ⟨result, final, events, heq, howns, htrace⟩ := judgment.observation post.frame
    exact ⟨result, final, outcome.trace.val ++ events, heq, howns,
      by rw [htrace, post.trace, List.append_assoc]⟩

/-- Each source keeps its own environment and prior-packet scope. -/
inductive SequencePath (program : desc.Program) (env : Slice Bool) (initial : desc.State)
    (next : desc.Outcome → desc.State → Request) (final : desc.Outcome) : List desc.Event → Prop
  | stopped (path : RunProvenance program env initial final)
      (tag : final.tag = .Refusal ∨ final.tag = .Fault) :
      SequencePath program env initial next final final.trace.val
  | continued (outcome : desc.Outcome) (state : desc.State)
      (path : RunState program env initial outcome state) (tag : outcome.tag = .Ok)
      (returned : outcome.resource = some state)
      (tail : RunProvenance (next outcome state).program (next outcome state).env state final) :
      SequencePath program env initial next final (outcome.trace.val ++ final.trace.val)

theorem RunOwns.rebase {after : desc.Store} {first second : desc.Handle}
    {outcome : desc.Outcome} {renewed : Option desc.Handle} {frame : List Claim}
    (same : resourceId first = resourceId second) (h : RunOwns after first outcome renewed frame) :
    RunOwns after second outcome renewed frame := by
  simpa only [RunOwns, same] using h

/-- Both source derivations meet at the actual returned state; their traces remain ordered. -/
theorem RunSequence.accepted {program : desc.Program} {env : Slice Bool} {origin : Claim}
    {frame : List Claim} {before : desc.Store}
    {next : desc.Outcome → desc.State → Request} {r : RunComputation}
    (h : RunSequence program env origin frame before next r)
    {outcome : desc.Outcome} {renewed : Option desc.Handle} {after : desc.Store}
    (hr : r = ok (.Ok (outcome, renewed), after)) :
    ∃ events, RunOwns after origin.handle outcome renewed frame ∧ OutcomeShape outcome ∧
      after.trace.val = before.trace.val ++ events ∧
      SequencePath program env origin.state next outcome events := by
  cases h with
  | startup reason final call unchanged => cases hr
  | stopped first handle final call post tag =>
    cases hr
    exact ⟨outcome.trace.val, post.owns, post.shape, post.trace, .stopped post.provenance tag⟩
  | continued first handle middle packet call post tag judgment =>
    rw [hr] at judgment
    have tail : RunPost (next first packet.claim.state).program (next first packet.claim.state).env
      packet.claim frame middle after outcome renewed := judgment
    exact ⟨first.trace.val ++ outcome.trace.val,
      tail.owns.rebase (post.returned_owns packet).2, tail.shape,
      by rw [tail.trace, post.trace, List.append_assoc],
      .continued first packet.claim.state (post.returned_state packet) tag packet.resource tail.provenance⟩

/-- Returned states replay the concatenated writes of both admitted sources. -/
theorem SequencePath.returned_replay {program : desc.Program} {env : Slice Bool} {initial : desc.State}
    {next : desc.Outcome → desc.State → Request} {outcome : desc.Outcome} {events : List desc.Event}
    (h : SequencePath program env initial next outcome events)
    {state : desc.State} (hr : outcome.resource = some state) : FaultReplay initial state events := by
  cases h with
  | stopped path tag =>
    obtain ⟨final, hs, replay⟩ := path.realized_state
    cases hs.returned hr
    exact replay
  | continued first middle path tag returned tail =>
    obtain ⟨final, hs, replay⟩ := tail.realized_state
    cases hs.returned hr
    exact path.replay.trans replay

end Desc

/-- info: 'Desc.Request' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Request

/-- info: 'Desc.RunPost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.RunPost

/-- info: 'Desc.RunJudgment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.RunJudgment

/-- info: 'Desc.Owns.run_judgment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Owns.run_judgment

/-- info: 'Desc.Returned' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Returned

/-- info: 'Desc.RunPost.returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.RunPost.returned

/-- info: 'Desc.RunPost.returned_owns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.RunPost.returned_owns

/-- info: 'Desc.RunPost.returned_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.RunPost.returned_state

/-- info: 'Desc.Returned.unique' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Returned.unique

/-- info: 'Desc.RunPost.frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.RunPost.frame

/-- info: 'Desc.RunJudgment.observation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.RunJudgment.observation

/-- info: 'Desc.thenRun' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.thenRun

/-- info: 'Desc.thenRun_success' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.thenRun_success

/-- info: 'Desc.thenRun_stopped' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.thenRun_stopped

/-- info: 'Desc.thenRun_startup' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.thenRun_startup

/-- info: 'Desc.thenRun_fail' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.thenRun_fail

/-- info: 'Desc.thenRun_div' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.thenRun_div

/-- info: 'Desc.thenRun_assoc' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.thenRun_assoc

/-- info: 'Desc.RunSequence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.RunSequence

/-- info: 'Desc.runNext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.runNext

/-- info: 'Desc.Owns.sequence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Owns.sequence

/-- info: 'Desc.RunSequence.observation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.RunSequence.observation

/-- info: 'Desc.SequencePath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.SequencePath

/-- info: 'Desc.RunOwns.rebase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.RunOwns.rebase

/-- info: 'Desc.RunSequence.accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.RunSequence.accepted

/-- info: 'Desc.SequencePath.returned_replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.SequencePath.returned_replay
