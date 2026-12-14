import Minerva.Verification.DescPacket
import Desc.SourceDependent

/-!
# Actual descriptor stops at the affine packet boundary

These views describe the exact classified stop and its actual returned store.
Refusal retains the matching renewed claim; fault supplies only the preserved
frame. Ordered resource-family matching and unordered native inventory remain
separate obligations. None of these views is a recovery or disposal operation.
-/

namespace Minerva.Verification.DescPacketResidual

open Aeneas Aeneas.Std Result
open affectio vav_core
open Minerva.Process.Packet
open MinervaExtract.ResultModel
open _root_.Desc _root_.Desc.RunResult _root_.Desc.DependentResult
open Minerva.Verification.DescPacket

/-- The frame code checks the ordered fields in the existing frame value. -/
def frameCode : List Claim → ResourceCode Key Key 0
  | [] => .unit
  | claim :: rest =>
      .tensor (.owner (.literal (.key (resourceId claim.handle)))
        (.literal (.rightName (resourceId claim.handle)))) (frameCode rest)

theorem frame_code_formed (claims : List Claim) :
    (frameCode claims).Formed Fin.elim0 := by
  induction claims with
  | nil => trivial
  | cons claim rest ih => exact ⟨⟨rfl, rfl⟩, ih⟩

theorem frame_matches (claims : List Claim) :
    (frameCode claims).Matches Fin.elim0 (frame claims) := by
  induction claims with
  | nil => rfl
  | cons claim rest ih => exact ⟨⟨rfl, rfl⟩, ih⟩

theorem refusal_code_formed (claims : List Claim) :
    (ResourceCode.tensor packetCode (frameCode claims)).Formed Fin.elim0 :=
  ⟨packet_code_formed, frame_code_formed claims⟩

theorem frame_context {store : desc.Store} {claims : List Claim}
    (owns : Owns store claims) :
    (frameCode claims).Matches Fin.elim0 (frame claims) ∧
      Represents store claims (frame claims) :=
  ⟨frame_matches claims, represents_frame owns⟩

/-- Descriptive fields and native inventory agree with the same supplied current claim. -/
theorem claim_frame_context {store : desc.Store} {claim : Claim} {claims : List Claim}
    (owns : Owns store (claim :: claims)) :
    (ResourceCode.tensor packetCode (frameCode claims)).Matches Fin.elim0
        (.tensor (claimPacket claim) (frame claims)) ∧
      Represents store (claim :: claims) (.tensor (claimPacket claim) (frame claims)) := by
  refine ⟨⟨claim_packet_matches claim, frame_matches claims⟩, owns, ?_⟩
  simp [claimPacket, owner, ResourceValue.occurrences, frame_occurrences]

/-- Erasure retains the complete actual protocol payload and actual post-state. -/
theorem protocol_post {request : Request} {origin : Claim} {claims : List Claim}
    {before : desc.Store} {P : Success → Type} {r : RunComputation}
    (judgment : RunJudgment request.program request.env origin claims before r)
    (rule : Rule request origin.state P) {outcome : desc.Outcome}
    {renewed : Option desc.Handle} {after : desc.Store}
    (tag : outcome.tag = .Refusal ∨ outcome.tag = .Fault)
    (stopped : interpret judgment rule = ok (.Err (.protocol outcome renewed tag), after)) :
    RunPost request.program request.env origin claims before after outcome renewed := by
  have erased := interpret_erases judgment rule
  rw [stopped] at erased
  change ok (.Ok (outcome, renewed), after) = r at erased
  rw [← erased] at judgment
  exact judgment

theorem protocol_trace {request : Request} {origin : Claim} {claims : List Claim}
    {before : desc.Store} {P : Success → Type} {r : RunComputation}
    (judgment : RunJudgment request.program request.env origin claims before r)
    (rule : Rule request origin.state P) {outcome : desc.Outcome}
    {renewed : Option desc.Handle} {after : desc.Store}
    (tag : outcome.tag = .Refusal ∨ outcome.tag = .Fault)
    (stopped : interpret judgment rule = ok (.Err (.protocol outcome renewed tag), after)) :
    after.trace.val = before.trace.val ++ outcome.trace.val :=
  (protocol_post judgment rule tag stopped).trace

/-- Source terminal-state replay is observational data, including after fault. -/
theorem protocol_state {request : Request} {origin : Claim} {claims : List Claim}
    {before : desc.Store} {P : Success → Type} {r : RunComputation}
    (judgment : RunJudgment request.program request.env origin claims before r)
    (rule : Rule request origin.state P) {outcome : desc.Outcome}
    {renewed : Option desc.Handle} {after : desc.Store}
    (tag : outcome.tag = .Refusal ∨ outcome.tag = .Fault)
    (stopped : interpret judgment rule = ok (.Err (.protocol outcome renewed tag), after)) :
    ∃ state, RunState request.program request.env origin.state outcome state ∧
      FaultReplay origin.state state outcome.trace.val :=
  (protocol_post judgment rule tag stopped).provenance.realized_state

theorem protocol_stale {request : Request} {origin : Claim} {claims : List Claim}
    {before : desc.Store} {P : Success → Type} {r : RunComputation}
    (judgment : RunJudgment request.program request.env origin claims before r)
    (rule : Rule request origin.state P) {outcome : desc.Outcome}
    {renewed : Option desc.Handle} {after : desc.Store}
    (tag : outcome.tag = .Refusal ∨ outcome.tag = .Fault)
    (stopped : interpret judgment rule = ok (.Err (.protocol outcome renewed tag), after)) :
    desc.Store.view after origin.handle = ok (.Err .Stale) :=
  (protocol_post judgment rule tag stopped).stale

theorem protocol_old_unusable {request : Request} {origin : Claim} {claims : List Claim}
    {before : desc.Store} {P : Success → Type} {r : RunComputation}
    (judgment : RunJudgment request.program request.env origin claims before r)
    (rule : Rule request origin.state P) {outcome : desc.Outcome}
    {renewed : Option desc.Handle} {after : desc.Store}
    (tag : outcome.tag = .Refusal ∨ outcome.tag = .Fault)
    (stopped : interpret judgment rule = ok (.Err (.protocol outcome renewed tag), after))
    (value : ResourceValue Key Key) : ¬ Represents after (origin :: claims) value :=
  stale_not_represents (protocol_stale judgment rule tag stopped) value

/-- A protocol refusal has an exact renewed packet beside the complete caller frame. -/
theorem refusal_context {request : Request} {origin : Claim} {claims : List Claim}
    {before : desc.Store} {P : Success → Type} {r : RunComputation}
    (judgment : RunJudgment request.program request.env origin claims before r)
    (rule : Rule request origin.state P) {outcome : desc.Outcome}
    {renewed : Option desc.Handle} {after : desc.Store}
    (tag : outcome.tag = .Refusal)
    (stopped : interpret judgment rule = ok (.Err (.protocol outcome renewed (Or.inl tag)), after)) :
    ∃ native : Returned outcome renewed,
      (ResourceCode.tensor packetCode (frameCode claims)).Matches Fin.elim0
          (.tensor (claimPacket native.claim) (frame claims)) ∧
        Represents after (native.claim :: claims)
          (.tensor (claimPacket native.claim) (frame claims)) := by
  have post := protocol_post judgment rule (Or.inl tag) stopped
  let native := post.returned (Or.inr tag)
  exact ⟨native, claim_frame_context (post.returned_owns native).1⟩

theorem refusal_association {request : Request} {origin : Claim} {claims : List Claim}
    {before : desc.Store} {P : Success → Type} {r : RunComputation}
    (judgment : RunJudgment request.program request.env origin claims before r)
    (rule : Rule request origin.state P) {outcome : desc.Outcome}
    {renewed : Option desc.Handle} {after : desc.Store}
    (tag : outcome.tag = .Refusal)
    (stopped : interpret judgment rule = ok (.Err (.protocol outcome renewed (Or.inl tag)), after))
    (native : Returned outcome renewed) : association native.claim = association origin := by
  have same := ((protocol_post judgment rule (Or.inl tag) stopped).returned_owns native).2
  simp [association, same]

theorem refusal_lease {request : Request} {origin : Claim} {claims : List Claim}
    {before : desc.Store} {P : Success → Type} {r : RunComputation}
    (judgment : RunJudgment request.program request.env origin claims before r)
    (rule : Rule request origin.state P) {outcome : desc.Outcome}
    {renewed : Option desc.Handle} {after : desc.Store}
    (tag : outcome.tag = .Refusal)
    (stopped : interpret judgment rule = ok (.Err (.protocol outcome renewed (Or.inl tag)), after))
    (native : Returned outcome renewed) :
    desc.Store.view after native.claim.handle = ok (.Ok native.claim.state) :=
  ((protocol_post judgment rule (Or.inl tag) stopped).returned_owns native).1.head

theorem refusal_state {request : Request} {origin : Claim} {claims : List Claim}
    {before : desc.Store} {P : Success → Type} {r : RunComputation}
    (judgment : RunJudgment request.program request.env origin claims before r)
    (rule : Rule request origin.state P) {outcome : desc.Outcome}
    {renewed : Option desc.Handle} {after : desc.Store}
    (tag : outcome.tag = .Refusal)
    (stopped : interpret judgment rule = ok (.Err (.protocol outcome renewed (Or.inl tag)), after))
    (native : Returned outcome renewed) :
    RunState request.program request.env origin.state outcome native.claim.state :=
  (protocol_post judgment rule (Or.inl tag) stopped).returned_state native

theorem fault_metadata {request : Request} {origin : Claim} {claims : List Claim}
    {before : desc.Store} {P : Success → Type} {r : RunComputation}
    (judgment : RunJudgment request.program request.env origin claims before r)
    (rule : Rule request origin.state P) {outcome : desc.Outcome}
    {renewed : Option desc.Handle} {after : desc.Store}
    (tag : outcome.tag = .Fault)
    (stopped : interpret judgment rule = ok (.Err (.protocol outcome renewed (Or.inr tag)), after)) :
    outcome.resource = none ∧ renewed = none := by
  have post := protocol_post judgment rule (Or.inr tag) stopped
  have absent : outcome.resource = none := by simpa [OutcomeShape, tag] using post.shape
  cases hh : renewed with
  | none => exact ⟨absent, rfl⟩
  | some _ => have impossible := post.owns; simp [RunOwns, absent, hh] at impossible

/-- Fault interpretation exposes the exact preserved frame, with no active return. -/
theorem fault_context {request : Request} {origin : Claim} {claims : List Claim}
    {before : desc.Store} {P : Success → Type} {r : RunComputation}
    (judgment : RunJudgment request.program request.env origin claims before r)
    (rule : Rule request origin.state P) {outcome : desc.Outcome}
    {renewed : Option desc.Handle} {after : desc.Store}
    (tag : outcome.tag = .Fault)
    (stopped : interpret judgment rule = ok (.Err (.protocol outcome renewed (Or.inr tag)), after)) :
    (frameCode claims).Matches Fin.elim0 (frame claims) ∧
      Represents after claims (frame claims) :=
  frame_context (protocol_post judgment rule (Or.inr tag) stopped).frame

theorem fault_cannot_returned {request : Request} {origin : Claim} {claims : List Claim}
    {before : desc.Store} {P : Success → Type} {r : RunComputation}
    (judgment : RunJudgment request.program request.env origin claims before r)
    (rule : Rule request origin.state P) {outcome : desc.Outcome}
    {renewed : Option desc.Handle} {after : desc.Store}
    (tag : outcome.tag = .Fault)
    (stopped : interpret judgment rule = ok (.Err (.protocol outcome renewed (Or.inr tag)), after)) :
    ¬ Nonempty (Returned outcome renewed) := by
  rintro ⟨native⟩
  have absent := (fault_metadata judgment rule tag stopped).1
  have impossible := native.resource
  rw [absent] at impossible
  cases impossible

theorem startup_unchanged {request : Request} {origin : Claim} {claims : List Claim}
    {before : desc.Store} {P : Success → Type} {r : RunComputation}
    (judgment : RunJudgment request.program request.env origin claims before r)
    (rule : Rule request origin.state P) {reason : desc.Refusal} {after : desc.Store}
    (stopped : interpret judgment rule = ok (.Err (.startup reason), after)) : after = before := by
  have erased := interpret_erases judgment rule
  rw [stopped] at erased
  change ok (.Err reason, after) = r at erased
  rw [← erased] at judgment
  exact judgment

/-- The ordinary source binder is entered only by the actual successful branch. -/
def bindActual {P : Success → Type} {n m : Nat}
    (continuation : Value Key Key (n + 1) (m + 1))
    (env : DataEnvironment Key Key n) (resources : ResourceEnvironment Key Key m) :
    Computation (Sigma P) → Option (ResourceValue Key Key)
  | .ok (.Ok actual, _) => continuation.bindReturned env resources (.returned (packet actual.1))
  | .ok (.Err _, _) | .fail _ | .div => none

theorem bindActual_returned {P : Success → Type} {n m : Nat}
    (continuation : Value Key Key (n + 1) (m + 1))
    (env : DataEnvironment Key Key n) (resources : ResourceEnvironment Key Key m)
    (actual : Sigma P) (after : desc.Store) :
    bindActual continuation env resources (ok (.Ok actual, after)) =
      continuation.bindReturned env resources (.returned (packet actual.1)) := rfl

theorem bindActual_stopped {P : Success → Type} {n m : Nat}
    (continuation : Value Key Key (n + 1) (m + 1))
    (env : DataEnvironment Key Key n) (resources : ResourceEnvironment Key Key m)
    (stop : Stop) (after : desc.Store) :
    bindActual (P := P) continuation env resources (ok (.Err stop, after)) = none := rfl

theorem bindActual_failed {P : Success → Type} {n m : Nat}
    (continuation : Value Key Key (n + 1) (m + 1))
    (env : DataEnvironment Key Key n) (resources : ResourceEnvironment Key Key m) (error : Error) :
    bindActual (P := P) continuation env resources (fail error) = none := rfl

theorem bindActual_divergent {P : Success → Type} {n m : Nat}
    (continuation : Value Key Key (n + 1) (m + 1))
    (env : DataEnvironment Key Key n) (resources : ResourceEnvironment Key Key m) :
    bindActual (P := P) continuation env resources div = none := rfl

/-- Source sequencing preserves its exact refusal claim; it does not enter the success binder. -/
theorem source_refusal_context {source : owned.Source} {checked : Source.Checked source}
    {inputs : Source.Inputs checked.program} {before after : desc.Store} {origin : Claim}
    {claims : List Claim} (ready : Source.Ready checked inputs before origin claims)
    {outcome : desc.Outcome} {renewed : Option desc.Handle} (tag : outcome.tag = .Refusal)
    (stopped : SourceDependent.execute ready =
      ok (.Err (.protocol outcome renewed (Or.inl tag)), after)) :
    ∃ native : Returned outcome renewed,
      (ResourceCode.tensor packetCode (frameCode claims)).Matches Fin.elim0
          (.tensor (claimPacket native.claim) (frame claims)) ∧
        Represents after (native.claim :: claims)
          (.tensor (claimPacket native.claim) (frame claims)) ∧
        association native.claim = association origin := by
  obtain ⟨claim, _, resource, handle, owns, same, _, _⟩ :=
    SourceDependent.execute_refusal ready outcome renewed tag stopped
  exact ⟨⟨claim, resource, handle⟩, (claim_frame_context owns).1,
    (claim_frame_context owns).2, by simp [association, same]⟩

/-- Writes from both source calls remain in order at the actual refusal endpoint. -/
theorem source_refusal_trace {source : owned.Source} {checked : Source.Checked source}
    {inputs : Source.Inputs checked.program} {before after : desc.Store} {origin : Claim}
    {claims : List Claim} (ready : Source.Ready checked inputs before origin claims)
    {outcome : desc.Outcome} {renewed : Option desc.Handle} (tag : outcome.tag = .Refusal)
    (stopped : SourceDependent.execute ready =
      ok (.Err (.protocol outcome renewed (Or.inl tag)), after))
    (native : Returned outcome renewed) :
    ∃ events, after.trace.val = before.trace.val ++ events ∧
      native.claim.state.prefix.val = origin.state.prefix.val ++ writeBits events ∧
      SequencePath (Source.first checked inputs).program (Source.first checked inputs).env
        origin.state (Source.next checked inputs) outcome events := by
  obtain ⟨events, _, _, trace, path⟩ :=
    SourceDependent.execute_protocol_stop ready outcome renewed (Or.inl tag) stopped
  exact ⟨events, trace, (path.returned_replay native.resource).prefix_eq, path⟩

theorem source_fault_context {source : owned.Source} {checked : Source.Checked source}
    {inputs : Source.Inputs checked.program} {before after : desc.Store} {origin : Claim}
    {claims : List Claim} (ready : Source.Ready checked inputs before origin claims)
    {outcome : desc.Outcome} {renewed : Option desc.Handle} (tag : outcome.tag = .Fault)
    (stopped : SourceDependent.execute ready =
      ok (.Err (.protocol outcome renewed (Or.inr tag)), after)) :
    (frameCode claims).Matches Fin.elim0 (frame claims) ∧
      Represents after claims (frame claims) := by
  have fault := SourceDependent.execute_fault ready outcome renewed tag stopped
  exact frame_context fault.2.2.1

theorem source_fault_trace {source : owned.Source} {checked : Source.Checked source}
    {inputs : Source.Inputs checked.program} {before after : desc.Store} {origin : Claim}
    {claims : List Claim} (ready : Source.Ready checked inputs before origin claims)
    {outcome : desc.Outcome} {renewed : Option desc.Handle} (tag : outcome.tag = .Fault)
    (stopped : SourceDependent.execute ready =
      ok (.Err (.protocol outcome renewed (Or.inr tag)), after)) :
    outcome.resource = none ∧ renewed = none ∧
      ∃ events, after.trace.val = before.trace.val ++ events ∧
        SequencePath (Source.first checked inputs).program (Source.first checked inputs).env
          origin.state (Source.next checked inputs) outcome events := by
  have fault := SourceDependent.execute_fault ready outcome renewed tag stopped
  exact ⟨fault.1, fault.2.1, fault.2.2.2⟩

end Minerva.Verification.DescPacketResidual

/-- info: 'Minerva.Verification.DescPacketResidual.frame_code_formed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DescPacketResidual.frame_code_formed
/-- info: 'Minerva.Verification.DescPacketResidual.frame_matches' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DescPacketResidual.frame_matches
/-- info: 'Minerva.Verification.DescPacketResidual.refusal_code_formed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DescPacketResidual.refusal_code_formed
/-- info: 'Minerva.Verification.DescPacketResidual.frame_context' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DescPacketResidual.frame_context
/-- info: 'Minerva.Verification.DescPacketResidual.claim_frame_context' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DescPacketResidual.claim_frame_context
/-- info: 'Minerva.Verification.DescPacketResidual.protocol_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DescPacketResidual.protocol_post
/-- info: 'Minerva.Verification.DescPacketResidual.protocol_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DescPacketResidual.protocol_trace
/-- info: 'Minerva.Verification.DescPacketResidual.protocol_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DescPacketResidual.protocol_state
/-- info: 'Minerva.Verification.DescPacketResidual.protocol_stale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DescPacketResidual.protocol_stale
/-- info: 'Minerva.Verification.DescPacketResidual.protocol_old_unusable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DescPacketResidual.protocol_old_unusable
/-- info: 'Minerva.Verification.DescPacketResidual.refusal_context' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DescPacketResidual.refusal_context
/-- info: 'Minerva.Verification.DescPacketResidual.refusal_association' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DescPacketResidual.refusal_association
/-- info: 'Minerva.Verification.DescPacketResidual.refusal_lease' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DescPacketResidual.refusal_lease
/-- info: 'Minerva.Verification.DescPacketResidual.refusal_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DescPacketResidual.refusal_state
/-- info: 'Minerva.Verification.DescPacketResidual.fault_metadata' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DescPacketResidual.fault_metadata
/-- info: 'Minerva.Verification.DescPacketResidual.fault_context' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DescPacketResidual.fault_context
/-- info: 'Minerva.Verification.DescPacketResidual.fault_cannot_returned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DescPacketResidual.fault_cannot_returned
/-- info: 'Minerva.Verification.DescPacketResidual.startup_unchanged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DescPacketResidual.startup_unchanged
/-- info: 'Minerva.Verification.DescPacketResidual.bindActual_returned' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DescPacketResidual.bindActual_returned
/-- info: 'Minerva.Verification.DescPacketResidual.bindActual_stopped' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DescPacketResidual.bindActual_stopped
/-- info: 'Minerva.Verification.DescPacketResidual.bindActual_failed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DescPacketResidual.bindActual_failed
/-- info: 'Minerva.Verification.DescPacketResidual.bindActual_divergent' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DescPacketResidual.bindActual_divergent
/-- info: 'Minerva.Verification.DescPacketResidual.source_refusal_context' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DescPacketResidual.source_refusal_context
/-- info: 'Minerva.Verification.DescPacketResidual.source_refusal_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DescPacketResidual.source_refusal_trace
/-- info: 'Minerva.Verification.DescPacketResidual.source_fault_context' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DescPacketResidual.source_fault_context
/-- info: 'Minerva.Verification.DescPacketResidual.source_fault_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DescPacketResidual.source_fault_trace
