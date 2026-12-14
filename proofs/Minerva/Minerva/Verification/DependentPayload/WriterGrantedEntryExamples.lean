import Minerva.Verification.DependentPayload.WriterGrantedEntryRetiring

/-! A supplied sequential acquisition service with explicit open/held/spent phases.
Epoch association is a service premise; permission observations are not grants.
All producer packets are quantified in the positive construction. -/

namespace Minerva.Verification.DependentPayload.WriterGrantedEntryExamples

open Aeneas Aeneas.Std Result
open dependent_writer (Packet Written)
open dependent_payload.collection (Input)
open dependent_payload.continuation (Completion)
open issy_lifecycle.runtime (Retiring)
open issy_lifecycle.release.borrowed (Borrowed)
open Minerva.Process.Scoped MinervaOrder.Spine Minerva.Transition
open Minerva.Verification.Issy BorrowLoans
open WriterGrantedEntry

private def names : Handoff.Names := ⟨⟨7⟩, ⟨11⟩, by decide⟩

/-- Representations need not be unique. The actual chosen value must be retained. -/
private structure Grant where
  occurrence : Origin
  epoch : U32
  observation : Nat
  representation : Bool

private def grant (observation : Nat) (epoch : U32) (representation : Bool := false) : Grant :=
  ⟨names.owner, epoch, observation, representation⟩

private inductive Current where
  | open (observation : Nat) (epoch : U32)
  | held (observation : Nat) (grant : Grant)
  | spent (observation : Nat) (grant : Grant) (response : Written) (value : U32)
  | revoked (observation : Nat) (epoch : U32)

private inductive Action where
  | tick
  | revoke
  | rotate

private inductive EnvironmentStep : Current → Action → Current → Prop
  | tick (n : Nat) (epoch : U32) :
      EnvironmentStep (.open n epoch) .tick (.open (n + 1) epoch)
  | revoke (n : Nat) (epoch : U32) :
      EnvironmentStep (.open n epoch) .revoke (.revoked (n + 1) epoch)
  | rotate : EnvironmentStep (.open 0 7#u32) .rotate (.open 1 8#u32)

private inductive Acquire : Current → Acquisition Current Grant → Prop
  | take (n : Nat) (epoch : U32) (representation : Bool) :
      Acquire (.open n epoch)
        ⟨.held n (grant n epoch representation), grant n epoch representation⟩

private def Consume (held : Current) (acquired : Grant)
    (result : ConsumingResult Current Grant U32 acquired) : Prop :=
  held = .held acquired.observation acquired ∧
    result.restoration.residual =
      .spent acquired.observation acquired result.response result.restoration.value

private def Recorded (record : Restoration Current Grant U32) : Prop :=
  record.residual = .spent record.grant.observation record.grant record.response record.value ∧
    record.occurrence = record.grant.occurrence ∧ record.epoch = record.grant.epoch

private def policy : Policy Current Action U32 where
  environment := ⟨EnvironmentStep⟩
  Grant := Grant
  grantOccurrence := Grant.occurrence
  grantEpoch := Grant.epoch
  acquire := Acquire
  consume := Consume
  recorded := Recorded

private def acquired (n : Nat) (epoch : U32) (representation : Bool := false) :
    Acquisition Current Grant :=
  ⟨.held n (grant n epoch representation), grant n epoch representation⟩

private def retained {input : Input} {capacity index remaining : Usize} {before : U32}
    (receipt : WriterHandoff.Receipt input capacity index remaining before) :
    WriterEnvironment.Return Current input capacity index remaining before :=
  ⟨receipt, names, .open 0 7#u32⟩

private def successor {input : Input} {capacity index remaining : Usize} {before : U32}
    (receipt : WriterHandoff.Receipt input capacity index remaining before) : Current :=
  .spent 1 (grant 1 7#u32) (WriterCorrespondence.written receipt.owner.packet)
    (WriterModel.numeral receipt.owner.packet.completion)

/-- This is the explicitly supplied, proof-local acquisition transition, not an
implementation extracted from an availability observation or an existence proof. -/
private def entry {input : Input} {capacity index remaining : Usize} {before : U32}
    (receipt : WriterHandoff.Receipt input capacity index remaining before) :
    Entry (retained receipt) 7#u32 policy :=
  Entry.ofAcquisition (retained receipt) 7#u32 policy (.open 1 7#u32) (acquired 1 7#u32)
    ⟨.take 1 7#u32 false, rfl, rfl⟩ (successor receipt) ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl⟩

private def delayedSuffix {input : Input} {capacity index remaining : Usize} {before : U32}
    (receipt : WriterHandoff.Receipt input capacity index remaining before) :
    Execution policy.environment (retained receipt).returnedResidual (entry receipt).pre :=
  .cons .tick (.tick 0 7#u32) (.nil _)

/-- Both representations can be legally acquired. Affinity is not uniqueness of
the mathematical grant type, and completion may not substitute one for the other. -/
theorem multiple_grants_can_be_admitted {input : Input} {capacity index remaining : Usize}
    {before : U32} (receipt : WriterHandoff.Receipt input capacity index remaining before) :
    Admission (retained receipt) 7#u32 policy (.open 1 7#u32) (acquired 1 7#u32 false) ∧
      Admission (retained receipt) 7#u32 policy (.open 1 7#u32) (acquired 1 7#u32 true) ∧
      (acquired 1 7#u32 false).grant ≠ (acquired 1 7#u32 true).grant := by
  refine ⟨⟨.take 1 7#u32 false, rfl, rfl⟩, ⟨.take 1 7#u32 true, rfl, rfl⟩, ?_⟩
  intro same
  have impossible : false = true := congrArg Grant.representation same
  cases impossible

/-- Universally quantified source-derived packet data survives the suffix and both
actual generated calls. The restored scalar is computed from that exact packet. -/
theorem every_actual_packet_restores {input : Input} {capacity index remaining : Usize}
    {before : U32} (receipt : WriterHandoff.Receipt input capacity index remaining before) :
    let use := entry receipt
    let reply := (WriterEnvironment.selector (retained receipt)).run
      (use.suffix (delayedSuffix receipt)) .offered ⟨(retained receipt).returnedResidual⟩
    reply.memory.receipt = receipt ∧ reply.memory.current = successor receipt ∧
      policy.acquire use.pre use.acquisition ∧
      policy.consume use.acquisition.held use.acquisition.grant use.result ∧
      use.result.restoration.grant = use.acquisition.grant ∧
      use.result.response.packet = receipt.owner.packet ∧
      policy.recorded use.result.restoration ∧
      use.result.restoration.value = WriterModel.numeral receipt.owner.packet.completion ∧
      dependent_writer.produce input capacity index remaining before =
        ok (.Ok reply.memory.receipt.owner, reply.memory.receipt.back, reply.memory.receipt.after) ∧
      dependent_writer.Produced.write receipt.owner =
        ok (.Written use.result.response, use.result.writeBack) ∧
      dependent_writer.Written.release use.result.response =
        ok (.Released receipt.owner.packet, use.result.releaseBack) ∧
      receipt.back (.Ok (use.result.writeBack (.Written
        (use.result.releaseBack (.Released receipt.owner.packet))))) = use.result.restoration.value := by
  have association := (entry receipt).suffix_association (delayedSuffix receipt)
  have calls := (entry receipt).actual_calls
  exact ⟨association.1, association.2.1, association.2.2.1, association.2.2.2.1,
    association.2.2.2.2.1, association.2.2.2.2.2.1, association.2.2.2.2.2.2,
    (entry receipt).restoration_value, receipt.returned, calls.1, calls.2.2.1, calls.2.2.2⟩

/-- A former open observation and the actual receipt survive, but revocation
leaves no current acquisition transition. The observation does not create a grant. -/
theorem stale_observation_cannot_acquire {input : Input} {capacity index remaining : Usize}
    {before : U32} (receipt : WriterHandoff.Receipt input capacity index remaining before) :
    policy.acquire (.open 0 7#u32) (acquired 0 7#u32) ∧
      Nonempty (Execution policy.environment (retained receipt).returnedResidual (.revoked 1 7#u32)) ∧
      dependent_writer.produce input capacity index remaining before =
        ok (.Ok receipt.owner, receipt.back, receipt.after) ∧
      (∀ candidate, ¬ policy.acquire (.revoked 1 7#u32) candidate) ∧
      ¬ policy.acquire (.open 1 7#u32) (acquired 0 7#u32) := by
  refine ⟨.take 0 7#u32 false, ⟨.cons .revoke (.revoke 0 7#u32) (.nil _)⟩,
    receipt.returned, ?_, ?_⟩
  · intro candidate legal
    cases legal
  · intro legal
    cases legal

/-- A legal acquisition for the new epoch cannot authorize the retained old epoch. -/
theorem changed_epoch_cannot_enter_old_return {input : Input} {capacity index remaining : Usize}
    {before : U32} (receipt : WriterHandoff.Receipt input capacity index remaining before) :
    Nonempty (Execution policy.environment (retained receipt).returnedResidual (.open 1 8#u32)) ∧
      policy.acquire (.open 1 8#u32) (acquired 1 8#u32) ∧
      ¬ Admission (retained receipt) 7#u32 policy (.open 1 8#u32) (acquired 1 8#u32) := by
  refine ⟨⟨.cons .rotate .rotate (.nil _)⟩, .take 1 8#u32 false, ?_⟩
  intro proposed
  exact (by decide : (8#u32 : U32) ≠ 7#u32) proposed.epoch

private def swappedGrant {input : Input} {capacity index remaining : Usize} {before : U32}
    (receipt : WriterHandoff.Receipt input capacity index remaining before) :
    ConsumingResult Current Grant U32 (acquired 1 7#u32).grant :=
  { (entry receipt).result with restoration :=
    { (entry receipt).result.restoration with grant := grant 1 7#u32 true } }

/-- Even a different admissible representation cannot replace the grant that
indexed this use. The exact equality in `Completed` rejects the substitution. -/
theorem wrong_grant_cannot_complete {input : Input} {capacity index remaining : Usize}
    {before : U32} (receipt : WriterHandoff.Receipt input capacity index remaining before) :
    ¬ Completed (retained receipt) 7#u32 policy (acquired 1 7#u32) (swappedGrant receipt) := by
  intro proposed
  have impossible : true = false := congrArg Grant.representation proposed.sameGrant
  cases impossible

/-- The same logical grant value remains available as historical data, while its
completed residual admits neither another acquisition nor another consuming call. -/
theorem consumed_grant_cannot_be_reused {input : Input} {capacity index remaining : Usize}
    {before : U32} (receipt : WriterHandoff.Receipt input capacity index remaining before) :
    (entry receipt).result.restoration.grant = (acquired 1 7#u32).grant ∧
      (∀ candidate, ¬ policy.acquire (entry receipt).post candidate) ∧
      ∀ result : ConsumingResult Current Grant U32 (acquired 1 7#u32).grant,
        ¬ policy.consume (entry receipt).post (acquired 1 7#u32).grant result := by
  refine ⟨(entry receipt).completed.sameGrant, ?_, ?_⟩
  · intro candidate legal
    cases legal
  · intro result legal
    cases legal.1

private def completion : Completion :=
  ⟨⟨.Two, _root_.DependentPayload.Collection.vector .Two⟩, .Two .Two, .Two .Three⟩

private def packet : Packet := ⟨4#usize, completion⟩

private theorem producerRun : dependent_payload.continuation.run .Two 5#usize 4#usize 9#usize =
    ok (.Ok completion, 3#usize) := by
  rw [_root_.DependentPayload.Continuation.run_exact]
  rfl

private def receipt : WriterHandoff.Receipt .Two 5#usize 4#usize 9#usize 91#u32 :=
  ⟨WriterCorrespondence.pending packet 91#u32, WriterCorrespondence.productionBack 91#u32,
    3#usize, WriterCorrespondence.produce_exact 91#u32 producerRun⟩

private def owner : Retiring Bool (Borrowed U32 Bool) :=
  ⟨7#u32, true, ⟨91#u32, false⟩, ()⟩

private def emptyFrame : Context (WriterRetiringCallerLoans.Atom Bool Bool) :=
  ⟨[], [], [], [], 0⟩

private theorem emptyFrameOK : LifecycleLoanFrames.FrameOK 0 emptyFrame := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro index within candidate member
  cases member

/-- Concrete success contacts the actual generated retiring-owner call and its
ordered loan cleanup, while retaining the actual grant and original outer owner. -/
theorem actual_retiring_caller_restores_selected_packet :
    let use := entry receipt
    let finalOwner := WriterRetiringCaller.resourceBack owner
      (WriterRetiringCaller.successViewBack owner packet (.Ok (.Written
        (use.result.releaseBack (.Released packet)))))
    policy.grantEpoch use.acquisition.grant = owner.incarnation ∧
      use.result.restoration.epoch = owner.incarnation ∧
      finalOwner = WriterRetiringCaller.restoreResource owner use.result.restoration.value ∧
      finalOwner.release.resource = 3#u32 ∧ use.result.response.packet = packet ∧
      use.result.response.packet.completion.advanced = .Two .Three ∧
      use.result.restoration.grant = use.acquisition.grant := by
  have contact := WriterRetiringCaller.success_exact owner producerRun
  have native := WriterGrantedEntryRetiring.retiring_contact (entry receipt)
    contact rfl rfl 0 emptyFrame emptyFrameOK
  have scalar : (entry receipt).result.restoration.value = 3#u32 := by
    apply UScalar.eq_of_val_eq
    rfl
  refine ⟨native.1, native.2.1, native.2.2.1, ?_, rfl, rfl,
    (entry receipt).completed.sameGrant⟩
  exact (congrArg (fun restored : Retiring Bool (Borrowed U32 Bool) =>
    restored.release.resource) native.2.2.1).trans scalar

end Minerva.Verification.DependentPayload.WriterGrantedEntryExamples

/-- info: 'Minerva.Verification.DependentPayload.WriterGrantedEntryExamples.multiple_grants_can_be_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterGrantedEntryExamples.multiple_grants_can_be_admitted

/-- info: 'Minerva.Verification.DependentPayload.WriterGrantedEntryExamples.every_actual_packet_restores' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterGrantedEntryExamples.every_actual_packet_restores

/-- info: 'Minerva.Verification.DependentPayload.WriterGrantedEntryExamples.stale_observation_cannot_acquire' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterGrantedEntryExamples.stale_observation_cannot_acquire

/-- info: 'Minerva.Verification.DependentPayload.WriterGrantedEntryExamples.changed_epoch_cannot_enter_old_return' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterGrantedEntryExamples.changed_epoch_cannot_enter_old_return

/-- info: 'Minerva.Verification.DependentPayload.WriterGrantedEntryExamples.wrong_grant_cannot_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterGrantedEntryExamples.wrong_grant_cannot_complete

/-- info: 'Minerva.Verification.DependentPayload.WriterGrantedEntryExamples.consumed_grant_cannot_be_reused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterGrantedEntryExamples.consumed_grant_cannot_be_reused

/-- info: 'Minerva.Verification.DependentPayload.WriterGrantedEntryExamples.actual_retiring_caller_restores_selected_packet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterGrantedEntryExamples.actual_retiring_caller_restores_selected_packet
