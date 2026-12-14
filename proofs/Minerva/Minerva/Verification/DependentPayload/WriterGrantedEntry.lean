import Minerva.Verification.DependentPayload.WriterEnvironment

/-! A conditional acquisition/use adapter for one retained actual producer return.
Acquisition data is supplied at the current residual, separately from its legality.
The consuming result and recorded restoration name that same computational grant.
The environment suffix and administrative send reuse the existing execution fold.
No acquisition implementation, protected interval, freshness or native custody is
inferred from a historical return or from the existence of an admission proof. -/

namespace Minerva.Verification.DependentPayload.WriterGrantedEntry

open Aeneas Aeneas.Std Result
open dependent_writer (Produced Written WriteOutcome ReleaseOutcome)
open dependent_payload.collection (Input)
open Minerva.Process.Scoped MinervaOrder.Spine Minerva.Transition
open WriterEnvironment (Return Frame)

universe u v w x

/-- The actual acquisition result, including the residual reached while holding it. -/
structure Acquisition (R : Type u) (Grant : Type w) where
  held : R
  grant : Grant

/-- Computational association to be recorded at the completed successor residual.
The response retains its packet in the existing generated `Written` carrier. -/
structure Restoration (R : Type u) (Grant : Type w) (Epoch : Type x) where
  grant : Grant
  occurrence : Origin
  epoch : Epoch
  response : Written
  residual : R
  value : U32

/-- A completed use, indexed by the grant supplied to the consuming call.
The release callback remains explicit: a written response alone is not completion. -/
structure ConsumingResult (R : Type u) (Grant : Type w) (Epoch : Type x) (_grant : Grant) where
  writeBack : WriteOutcome → Produced
  releaseBack : ReleaseOutcome → Written
  restoration : Restoration R Grant Epoch

def ConsumingResult.response {R : Type u} {Grant : Type w} {Epoch : Type x} {grant : Grant}
    (result : ConsumingResult R Grant Epoch grant) : Written := result.restoration.response

/-- Only local service relations are assumed. In particular `acquire` is an
actual supplied transition relation, not a witness chosen from current availability. -/
structure Policy (R : Type u) (A : Type v) (Epoch : Type x) where
  environment : LTS R A
  Grant : Type w
  grantOccurrence : Grant → Origin
  grantEpoch : Grant → Epoch
  acquire : R → Acquisition R Grant → Prop
  consume : R → (grant : Grant) → ConsumingResult R Grant Epoch grant → Prop
  recorded : Restoration R Grant Epoch → Prop

variable {R : Type u} {A : Type v} {Epoch : Type x}
  {input : Input} {capacity index remaining : Usize} {before : U32}

/-- Deterministic generated response data computed from the retained packet.
This constructs no grant or acquisition: both the grant and successor are supplied. -/
def generatedResult (returned : Return R input capacity index remaining before)
    {Grant : Type w} (grant : Grant) (epoch : Epoch) (post : R) :
    ConsumingResult R Grant Epoch grant where
  writeBack outcome := WriterCorrespondence.pending returned.receipt.owner.packet
    (match outcome with
      | .Written next => next.writer.resource
      | _ => WriterModel.numeral returned.receipt.owner.packet.completion)
  releaseBack _ := WriterCorrespondence.written returned.receipt.owner.packet
  restoration := ⟨grant, returned.names.owner, epoch,
    WriterCorrespondence.written returned.receipt.owner.packet, post,
    WriterModel.numeral returned.receipt.owner.packet.completion⟩

/-- Every source-derived packet, not a finite list of payloads, has these exact
generated write/release equations. Legality of acquisition and use remains separate. -/
theorem generatedResult_calls (returned : Return R input capacity index remaining before)
    {Grant : Type w} (grant : Grant) (epoch : Epoch) (post : R) :
    let result := generatedResult returned grant epoch post
    dependent_writer.Produced.write returned.receipt.owner =
        ok (.Written result.response, result.writeBack) ∧
      dependent_writer.Written.release result.response =
        ok (.Released returned.receipt.owner.packet, result.releaseBack) ∧
      returned.receipt.back (.Ok (result.writeBack (.Written
          (result.releaseBack (.Released returned.receipt.owner.packet))))) =
        result.restoration.value := by
  refine ⟨?_, WriterCorrespondence.release_exact _, ?_⟩
  · conv_lhs => rw [WriterCorrespondence.produced_representation _ returned.receipt.laws.1]
    exact WriterCorrespondence.write_exact _ _
  · rw [returned.receipt.laws.2.2.2.2]
    rfl

/-- The epoch is explicit external association data; the existing return supplies
the actual name/packet association but contains no native epoch field. -/
structure Admission (returned : Return R input capacity index remaining before)
    (epoch : Epoch) (policy : Policy R A Epoch) (current : R)
    (acquired : Acquisition R policy.Grant) : Prop where
  transition : policy.acquire current acquired
  occurrence : policy.grantOccurrence acquired.grant = returned.names.owner
  epoch : policy.grantEpoch acquired.grant = epoch

/-- Exact use and restoration facts are indexed by the acquired grant and the
existing source-derived return. `recorded` relates the record to its own successor. -/
structure Completed (returned : Return R input capacity index remaining before)
    (epoch : Epoch) (policy : Policy R A Epoch) (acquired : Acquisition R policy.Grant)
    (result : ConsumingResult R policy.Grant Epoch acquired.grant) : Prop where
  consumed : policy.consume acquired.held acquired.grant result
  sameGrant : result.restoration.grant = acquired.grant
  sameOccurrence : result.restoration.occurrence = returned.names.owner
  sameEpoch : result.restoration.epoch = epoch
  recorded : policy.recorded result.restoration
  write : dependent_writer.Produced.write returned.receipt.owner =
    ok (.Written result.response, result.writeBack)
  packet : result.response.packet = returned.receipt.owner.packet
  release : dependent_writer.Written.release result.response =
    ok (.Released returned.receipt.owner.packet, result.releaseBack)
  restore : returned.receipt.back
      (.Ok (result.writeBack (.Written
        (result.releaseBack (.Released returned.receipt.owner.packet))))) = result.restoration.value

/-- An acquired pending phase and a completed phase are retained separately.
Neither the result data nor a historical receipt supplies the acquisition premise. -/
structure Entry (returned : Return R input capacity index remaining before)
    (epoch : Epoch) (policy : Policy R A Epoch) where
  pre : R
  acquisition : Acquisition R policy.Grant
  admission : Admission returned epoch policy pre acquisition
  result : ConsumingResult R policy.Grant Epoch acquisition.grant
  completed : Completed returned epoch policy acquisition result

/-- Construct the generated response from any actual return after the caller has
supplied this acquisition, its local use legality and its recorded successor. -/
def Entry.ofAcquisition (returned : Return R input capacity index remaining before)
    (epoch : Epoch) (policy : Policy R A Epoch) (current : R)
    (acquired : Acquisition R policy.Grant)
    (admission : Admission returned epoch policy current acquired) (post : R)
    (consumed : policy.consume acquired.held acquired.grant
      (generatedResult returned acquired.grant epoch post))
    (recorded : policy.recorded
      (generatedResult returned acquired.grant epoch post).restoration) :
    Entry returned epoch policy where
  pre := current
  acquisition := acquired
  admission := admission
  result := generatedResult returned acquired.grant epoch post
  completed :=
    let calls := generatedResult_calls returned acquired.grant epoch post
    ⟨consumed, rfl, rfl, rfl, recorded, calls.1, rfl, calls.2.1, calls.2.2⟩

variable {returned : Return R input capacity index remaining before} {epoch : Epoch}
  {policy : Policy R A Epoch}

def Entry.post (entry : Entry returned epoch policy) : R := entry.result.restoration.residual

theorem Entry.current_acquisition (entry : Entry returned epoch policy) :
    policy.acquire entry.pre entry.acquisition := entry.admission.transition

theorem Entry.same_grant (entry : Entry returned epoch policy) :
    policy.consume entry.acquisition.held entry.acquisition.grant entry.result ∧
      entry.result.restoration.grant = entry.acquisition.grant :=
  ⟨entry.completed.consumed, entry.completed.sameGrant⟩

theorem Entry.same_occurrence_epoch (entry : Entry returned epoch policy) :
    policy.grantOccurrence entry.acquisition.grant = returned.names.owner ∧
      policy.grantEpoch entry.acquisition.grant = epoch ∧
      entry.result.restoration.occurrence = returned.names.owner ∧
      entry.result.restoration.epoch = epoch :=
  ⟨entry.admission.occurrence, entry.admission.epoch,
    entry.completed.sameOccurrence, entry.completed.sameEpoch⟩

theorem Entry.recorded (entry : Entry returned epoch policy) :
    policy.recorded entry.result.restoration := entry.completed.recorded

/-- The calls use the retained actual owner and return its complete original packet. -/
theorem Entry.actual_calls (entry : Entry returned epoch policy) :
    dependent_writer.Produced.write returned.receipt.owner =
        ok (.Written entry.result.response, entry.result.writeBack) ∧
      entry.result.response.packet = returned.receipt.owner.packet ∧
      dependent_writer.Written.release entry.result.response =
        ok (.Released returned.receipt.owner.packet, entry.result.releaseBack) ∧
      returned.receipt.back (.Ok (entry.result.writeBack (.Written
          (entry.result.releaseBack (.Released returned.receipt.owner.packet))))) =
        entry.result.restoration.value :=
  ⟨entry.completed.write, entry.completed.packet, entry.completed.release, entry.completed.restore⟩

theorem Entry.response_valid (entry : Entry returned epoch policy) :
    WriterCorrespondence.WrittenValid entry.result.response := by
  obtain ⟨next, writeBack, _, write, _, _, _, _, valid, _, _⟩ :=
    WriterCorrespondence.complete_from_return returned.receipt.returned
  have same := WriteOutcome.Written.inj
    (congrArg Prod.fst (Result.ok.inj (entry.completed.write.symm.trans write)))
  exact same.symm ▸ valid

/-- Determinism of both actual generated calls identifies the restored scalar.
This proves no acquisition or native ownership fact. -/
theorem Entry.restoration_value (entry : Entry returned epoch policy) :
    entry.result.restoration.value = WriterModel.numeral returned.receipt.owner.packet.completion := by
  obtain ⟨next, writeBack, releaseBack, write, release, restore, _⟩ :=
    WriterHandoff.complete_from_receipt returned.receipt returned.names
  have writes := Result.ok.inj (entry.completed.write.symm.trans write)
  have sameResponse := WriteOutcome.Written.inj (congrArg Prod.fst writes)
  have sameWriteBack : entry.result.writeBack = writeBack := congrArg Prod.snd writes
  rw [← sameResponse] at release
  have sameReleaseBack : entry.result.releaseBack = releaseBack := congrArg Prod.snd
    (Result.ok.inj (entry.completed.release.symm.trans release))
  rw [← sameWriteBack, ← sameReleaseBack] at restore
  exact entry.completed.restore.symm.trans restore

/-- Erasure exposes only the old existence-based entry interface. It deliberately
forgets witness equality, generated response and restoration recording. Strong
clients must retain `Entry`, rather than reconstruct these facts from the erasure. -/
def erasedPolicy (returned : Return R input capacity index remaining before)
    (epoch : Epoch) (policy : Policy R A Epoch) : WriterEnvironment.Policy R A where
  environment := policy.environment
  Permission current := { acquired : Acquisition R policy.Grant //
    Admission returned epoch policy current acquired }
  consume current post := ∃ acquired, Admission returned epoch policy current acquired ∧
    ∃ result, Completed returned epoch policy acquired result ∧ result.restoration.residual = post

def Entry.erase (entry : Entry returned epoch policy) :
    WriterEnvironment.Entry (erasedPolicy returned epoch policy) where
  pre := entry.pre
  post := entry.post
  permission := ⟨entry.acquisition, entry.admission⟩
  witnessed := .entry ⟨⟨entry.acquisition, entry.admission⟩⟩
    ⟨entry.acquisition, entry.admission, entry.result, entry.completed, rfl⟩

/-- Use the original typed execution carrier and selector for the finite suffix. -/
def Entry.suffix (entry : Entry returned epoch policy)
    (suffix : Execution policy.environment returned.returnedResidual entry.pre) :
    Execution (WriterEnvironment.system (erasedPolicy returned epoch policy))
      ⟨returned.returnedResidual, .offered⟩ ⟨entry.post, .received⟩ :=
  WriterEnvironment.suffixEntry _ entry.erase suffix

/-- The administrative projection is exactly the existing selector fold. It
projects the send only; the completed writer result remains in the stronger entry. -/
theorem Entry.suffix_reply (entry : Entry returned epoch policy)
    (suffix : Execution policy.environment returned.returnedResidual entry.pre) :
    let reply := (WriterEnvironment.selector returned).run (entry.suffix suffix)
      .offered ⟨returned.returnedResidual⟩
    reply.word = [AcknowledgedHandoff.sendEvent returned.names] ∧
      reply.state = .received ∧ reply.memory.current = entry.post ∧
      (AcknowledgedHandoff.system returned.names).Path reply.word .offered reply.state ∧
      WriterModel.Checked input reply.memory.receipt.owner.packet ∧
      reply.memory.receipt.owner.packet.index = index ∧
      reply.memory.receipt.back = WriterCorrespondence.productionBack before :=
  WriterEnvironment.suffix_entry_certificate returned _ entry.erase suffix

/-- At the reached endpoint the original receipt survives beside the exact grant
and recorded restoration. No observation or earlier permission replaces admission. -/
theorem Entry.suffix_association (entry : Entry returned epoch policy)
    (suffix : Execution policy.environment returned.returnedResidual entry.pre) :
    let reply := (WriterEnvironment.selector returned).run (entry.suffix suffix)
      .offered ⟨returned.returnedResidual⟩
    reply.memory.receipt = returned.receipt ∧ reply.memory.current = entry.post ∧
      policy.acquire entry.pre entry.acquisition ∧
      policy.consume entry.acquisition.held entry.acquisition.grant entry.result ∧
      entry.result.restoration.grant = entry.acquisition.grant ∧
      entry.result.response.packet = reply.memory.receipt.owner.packet ∧
      policy.recorded entry.result.restoration :=
  ⟨rfl, (entry.suffix_reply suffix).2.2.1, entry.current_acquisition,
    entry.completed.consumed, entry.completed.sameGrant, entry.completed.packet, entry.recorded⟩

end Minerva.Verification.DependentPayload.WriterGrantedEntry

/-- info: 'Minerva.Verification.DependentPayload.WriterGrantedEntry.generatedResult' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterGrantedEntry.generatedResult

/-- info: 'Minerva.Verification.DependentPayload.WriterGrantedEntry.generatedResult_calls' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterGrantedEntry.generatedResult_calls

/-- info: 'Minerva.Verification.DependentPayload.WriterGrantedEntry.Entry.ofAcquisition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterGrantedEntry.Entry.ofAcquisition

/-- info: 'Minerva.Verification.DependentPayload.WriterGrantedEntry.Entry.current_acquisition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterGrantedEntry.Entry.current_acquisition

/-- info: 'Minerva.Verification.DependentPayload.WriterGrantedEntry.Entry.same_grant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterGrantedEntry.Entry.same_grant

/-- info: 'Minerva.Verification.DependentPayload.WriterGrantedEntry.Entry.same_occurrence_epoch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterGrantedEntry.Entry.same_occurrence_epoch

/-- info: 'Minerva.Verification.DependentPayload.WriterGrantedEntry.Entry.recorded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterGrantedEntry.Entry.recorded

/-- info: 'Minerva.Verification.DependentPayload.WriterGrantedEntry.Entry.actual_calls' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterGrantedEntry.Entry.actual_calls

/-- info: 'Minerva.Verification.DependentPayload.WriterGrantedEntry.Entry.response_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterGrantedEntry.Entry.response_valid

/-- info: 'Minerva.Verification.DependentPayload.WriterGrantedEntry.Entry.restoration_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterGrantedEntry.Entry.restoration_value

/-- info: 'Minerva.Verification.DependentPayload.WriterGrantedEntry.Entry.suffix_reply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterGrantedEntry.Entry.suffix_reply

/-- info: 'Minerva.Verification.DependentPayload.WriterGrantedEntry.Entry.suffix_association' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterGrantedEntry.Entry.suffix_association
