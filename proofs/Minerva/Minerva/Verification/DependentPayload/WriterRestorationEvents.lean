import Minerva.Verification.DependentPayload.WriterAccessorRestorationCompatibility
import MinervaOrder.FutureEvidenceDelayedBirth
import Minerva.Experiments.FutureEvidence.FutureEvidencePrincipal

/-!
# Returned evidence at an accepted generated release

The five cuts annotate the existing name-sensitive protocol and one later reference
cleanup. They are neither native steps nor clock ticks or work charges. An accepted
event retains the actual producer receipt and complete generated phase returns,
including callbacks and remaining allowance. Only the accepted release contributes
returned evidence. The earlier packet and reconstructed value confer no return event.

The reference accessor starts from an independently supplied `FrameOK` context.
Child release and parent cleanup stay distinct, and cleanup retains the original
resource borrow. This correspondence supplies no native loan identity, custody,
cancellation, unwinding, scheduler, or whole-chain adequacy theorem.
-/

namespace Minerva.Verification.DependentPayload.WriterRestorationEvents

open Aeneas Aeneas.Std Result CategoryTheory
open dependent_writer (Produced Written Packet WriteOutcome ReleaseOutcome)
open dependent_payload.collection (Input)
open Minerva.Process.Scoped
open Minerva.Verification.Issy BorrowLoans
open MinervaOrder.FutureEvidence

/-- Offered, received, worked, acknowledged, then reference-only parent cleanup. -/
abbrev Cut := Fin 5

def stage (cut : Cut) : AcknowledgedHandoff.Stage :=
  if cut.val = 0 then .offered else if cut.val = 1 then .received
  else if cut.val = 2 then .worked else .acknowledged

def protocolPrefix (names : Handoff.Names) (cut : Cut) : List Zipper.Event :=
  (WriterHandoff.protocolWord names).take cut.val

/-- The annotation retains the actual protocol's ordered prefixes; cleanup adds no
invented communication event. -/
theorem protocol_path (names : Handoff.Names) (cut : Cut) :
    (AcknowledgedHandoff.system names).Path (protocolPrefix names cut)
      .offered (stage cut) := by
  fin_cases cut
  · exact .nil _
  · exact .cons .send (.nil _)
  · exact .cons .send (.cons .work (.nil _))
  · exact .cons .send (.cons .work (.cons .ack (.nil _)))
  · exact .cons .send (.cons .work (.cons .ack (.nil _)))

theorem release_mem_prefix (names : Handoff.Names) (cut : Cut) :
    AcknowledgedHandoff.ackEvent names ∈ protocolPrefix names cut ↔ 3 ≤ cut.val := by
  fin_cases cut <;>
    simp [protocolPrefix, WriterHandoff.protocolWord, AcknowledgedHandoff.ackEvent,
      AcknowledgedHandoff.sendEvent, AcknowledgedHandoff.workEvent]

/-- A successful source return and both complete generated phase returns. No caller
can supply just a packet, scalar, or guessed release label. -/
structure Accepted (input : Input) (capacity index remaining : Usize) (before : U32) where
  receipt : WriterHandoff.Receipt input capacity index remaining before
  written : Written
  writeBack : WriteOutcome → Produced
  releaseBack : ReleaseOutcome → Written
  write_returned : dependent_writer.Produced.write receipt.owner = ok (.Written written, writeBack)
  release_returned : dependent_writer.Written.release written =
    ok (.Released receipt.owner.packet, releaseBack)
  written_valid : WriterCorrespondence.WrittenValid written
  packet_eq : written.packet = receipt.owner.packet
  restored : receipt.back (.Ok (writeBack (.Written (releaseBack (.Released receipt.owner.packet))))) =
    WriterModel.numeral receipt.owner.packet.completion

variable {input : Input} {capacity index remaining : Usize} {before : U32}

/-- Existence is derived from the actual producer return, with no predicted final value. -/
theorem accepted_from_receipt (receipt : WriterHandoff.Receipt input capacity index remaining before) :
    ∃ accepted : Accepted input capacity index remaining before, accepted.receipt = receipt := by
  obtain ⟨next, writeBack, releaseBack, write, release, restored, _, _, valid, packet, _⟩ :=
    WriterCorrespondence.complete_from_return receipt.returned
  exact ⟨⟨receipt, next, writeBack, releaseBack, write, release, valid, packet, restored⟩, rfl⟩

namespace Accepted

variable (accepted : Accepted input capacity index remaining before)

/-- Evidence retains the logical name, whole packet and actual latest generated scalar. -/
abbrev Witness := Origin × Packet × U32

def witness (names : Handoff.Names) : Witness :=
  (names.owner, accepted.receipt.owner.packet, accepted.written.writer.resource)

abbrev values : Cut ⥤ Type := (Functor.const Cut).obj Witness

theorem latest : accepted.written.writer.resource =
    WriterModel.numeral accepted.receipt.owner.packet.completion := by
  rw [accepted.written_valid.2, accepted.packet_eq]

/-- Ordered decoding comes from the existing protocol path, not a set of observations. -/
theorem prefix_observations (names : Handoff.Names) (cut : Cut) :
    ∃ word, (accepted.receipt.bind names).decodeWord (protocolPrefix names cut) = some word ∧
      WriterModel.Run (.pending accepted.receipt.owner.packet before)
        (WriterHandoff.observed word) ((accepted.receipt.bind names).state before (stage cut)) ∧
      ∀ event ∈ word, event.packet = accepted.receipt.owner.packet :=
  WriterHandoff.path_projection (accepted.receipt.bind names) before (protocol_path names cut)

noncomputable def evidence (names : Handoff.Names) : Behavior values (0 : Cut) := by
  classical
  refine ⟨fun {cut} _ =>
    if AcknowledgedHandoff.ackEvent names ∈ protocolPrefix names cut
    then {accepted.witness names} else ∅, ?_⟩
  intro first last f g value member
  change value ∈ (if _ then {accepted.witness names} else ∅ : Finset Witness) at member
  change value ∈ (if _ then {accepted.witness names} else ∅ : Finset Witness)
  by_cases occurred : AcknowledgedHandoff.ackEvent names ∈ protocolPrefix names first
  · have later : AcknowledgedHandoff.ackEvent names ∈ protocolPrefix names last :=
      (release_mem_prefix names last).mpr
        (Nat.le_trans ((release_mem_prefix names first).mp occurred) (leOfHom g))
    simpa only [if_pos occurred, if_pos later] using member
  · rw [if_neg occurred] at member
    exact (Finset.notMem_empty (α := Witness) value member).elim

theorem mem_evidence (names : Handoff.Names) {cut : Cut} (f : (0 : Cut) ⟶ cut) (value : Witness) :
    value ∈ (accepted.evidence names).app f ↔ 3 ≤ cut.val ∧ value = accepted.witness names := by
  classical
  change value ∈ (if _ then {_} else ∅ : Finset Witness) ↔ _
  by_cases occurred : AcknowledgedHandoff.ackEvent names ∈ protocolPrefix names cut
  · simp only [if_pos occurred, Finset.mem_singleton]
    exact ⟨fun same => ⟨(release_mem_prefix names cut).mp occurred, same⟩, fun h => h.2⟩
  · simp only [if_neg occurred, Finset.notMem_empty, false_iff, not_and]
    exact fun later _ => occurred ((release_mem_prefix names cut).mpr later)

def releaseArrow : (0 : Cut) ⟶ 3 := homOfLE (by decide)

instance release_epi : Epi releaseArrow := ⟨fun _ _ _ => Subsingleton.elim _ _⟩

/-- The event-defined profile is delayed at the accepted release, even though its
packet and mathematical backward functions already existed at earlier cuts. -/
theorem evidence_eq_delayed (names : Handoff.Names) :
    accepted.evidence names = delayed releaseArrow (accepted.witness names) := by
  apply Behavior.ext
  intro cut f
  ext value
  rw [mem_delayed]
  constructor
  · intro member
    obtain ⟨occurred, rfl⟩ := (accepted.mem_evidence names f value).mp member
    exact ⟨homOfLE occurred, Subsingleton.elim _ _, rfl⟩
  · rintro ⟨k, _, same⟩
    exact (accepted.mem_evidence names f value).mpr ⟨leOfHom k, same.symm⟩

instance finiteFutures : FiniteFutures Cut := FiniteFutures.ofFinite Cut

/-- The finite principal theory describes the same source-derived event profile. -/
theorem evidence_eq_principal (names : Handoff.Names) :
    accepted.evidence names = Behavior.principal releaseArrow (accepted.witness names) := by
  apply Behavior.ext
  intro cut f
  ext value
  rw [Behavior.mem_principal]
  constructor
  · intro member
    obtain ⟨occurred, rfl⟩ := (accepted.mem_evidence names f value).mp member
    exact ⟨homOfLE occurred, Subsingleton.elim _ _, rfl⟩
  · rintro ⟨k, _, same⟩
    exact (accepted.mem_evidence names f value).mpr ⟨leOfHom k, same.symm⟩

/-- A later cleanup occurrence has its own frame admission and actual reference
return equation. Accepted child release alone supplies no such occurrence. -/
structure ReferenceCleanup where
  offset : Nat
  i : U32
  s : U32
  c : U32
  b : U32
  frame : Context U32
  allowed : LifecycleLoanFrames.FrameOK offset frame
  returned : restore (LifecycleLoanFrames.parentContinuation offset)
      (LifecycleLoanFrames.childReleased offset i s accepted.written.writer.resource c b frame) =
    some (LifecycleLoanFrames.restored offset i s accepted.written.writer.resource c b frame)

/-- Frame admission derives the successful reference cleanup; it does not create
a native parent end or change the generated protocol word. -/
def referenceCleanup (n : Nat) (i s c b : U32) (frame : Context U32)
    (allowed : LifecycleLoanFrames.FrameOK n frame) : ReferenceCleanup accepted :=
  ⟨n, i, s, c, b, frame, allowed, LifecycleLoanFrames.restore_parents n i s _ c b frame allowed⟩

/-- The certified reference cleanup is observed after generated child release. -/
noncomputable def cleanupEvidence (_cleanup : ReferenceCleanup accepted)
    (names : Handoff.Names) : Behavior values (0 : Cut) := by
  classical
  refine ⟨fun {cut} _ => if 4 ≤ cut.val then {accepted.witness names} else ∅, ?_⟩
  intro first last f g value member
  change value ∈ (if _ then {accepted.witness names} else ∅ : Finset Witness) at member
  change value ∈ (if _ then {accepted.witness names} else ∅ : Finset Witness)
  by_cases occurred : 4 ≤ first.val
  · have later : 4 ≤ last.val := Nat.le_trans occurred (leOfHom g)
    simpa only [if_pos occurred, if_pos later] using member
  · rw [if_neg occurred] at member
    exact (Finset.notMem_empty (α := Witness) value member).elim

def cleanupArrow : (3 : Cut) ⟶ 4 := homOfLE (by decide)

/-- Reuse principal composition: the later reference observation does not inherit
the earlier child-return availability merely because its scalar was already known. -/
theorem cleanup_eq_nested (cleanup : ReferenceCleanup accepted) (names : Handoff.Names) :
    accepted.cleanupEvidence cleanup names =
      (Behavior.principal releaseArrow
        (Behavior.principal cleanupArrow (accepted.witness names))).join := by
  rw [Behavior.principal_join]
  apply Behavior.ext
  intro cut f
  ext value
  change (value : Witness) ∈
    (if 4 ≤ cut.val then {accepted.witness names} else ∅ : Finset Witness) ↔ _
  rw [Behavior.mem_principal]
  constructor
  · intro member
    by_cases occurred : 4 ≤ cut.val
    · rw [if_pos occurred] at member
      have same : value = accepted.witness names := Finset.mem_singleton.mp member
      subst value
      exact ⟨homOfLE occurred, Subsingleton.elim _ _, rfl⟩
    · rw [if_neg occurred] at member
      exact (Finset.notMem_empty (α := Witness) value member).elim
  · rintro ⟨k, _, same⟩
    have occurred : 4 ≤ cut.val := leOfHom k
    rw [if_pos occurred]
    exact Finset.mem_singleton.mpr same.symm

/-- The source-derived latest scalar agrees with explicit child release and later
parent cleanup; all generated callbacks and the producer allowance remain in `accepted`. -/
theorem reference_contact (names : Handoff.Names) (n : Nat) (i s c b : U32)
    (frame : Context U32) (allowed : LifecycleLoanFrames.FrameOK n frame) :
    run LifecycleLoans.accessorCalls
        [.call 0 Issy.Lifecycle.ReferenceBodies.retiringDeclaration 1 3 []]
        (LifecycleLoanFrames.entry n i s before c b frame) =
      some (LifecycleLoanFrames.current n i s before c b frame) ∧
    LifecycleLoans.writeThrough 3 (.atom accepted.written.writer.resource)
        (LifecycleLoanFrames.current n i s before c b frame) =
      some (LifecycleLoanFrames.current n i s accepted.written.writer.resource c b frame) ∧
    endBorrow (LifecycleLoanFrames.loan n 6)
        (LifecycleLoanFrames.current n i s accepted.written.writer.resource c b frame) =
      some (LifecycleLoanFrames.childReleased n i s accepted.written.writer.resource c b frame) ∧
    WriterAccessorRestoration.Realizes (accepted.receipt.bind names) names.owner n i s c b frame
      (.released accepted.receipt.owner.packet)
      (LifecycleLoanFrames.childReleased n i s accepted.written.writer.resource c b frame) ∧
    restore (LifecycleLoanFrames.parentContinuation n)
        (LifecycleLoanFrames.childReleased n i s accepted.written.writer.resource c b frame) =
      some (LifecycleLoanFrames.restored n i s accepted.written.writer.resource c b frame) := by
  obtain ⟨access, _, _⟩ := WriterAccessorRestorationCompatibility.access_from_receipt
    accepted.receipt names n i s c b frame allowed |>.2.2.2.2.2
  exact ⟨access, LifecycleLoanFrames.write_current ..,
    LifecycleLoanFrames.release_current n i s _ c b frame allowed,
    ⟨(accepted.receipt.bind names).packetAt_bound, by rw [accepted.latest]⟩,
    LifecycleLoanFrames.restore_parents n i s _ c b frame allowed⟩

end Accepted

/-- Evidence requires an actual accepted source return and a reached release prefix. -/
def Returned (input : Input) (capacity index remaining : Usize) (before : U32)
    (names : Handoff.Names) (cut : Cut) (value : Accepted.Witness) : Prop :=
  ∃ accepted : Accepted input capacity index remaining before,
    value ∈ (accepted.evidence names).app (homOfLE (show (0 : Cut) ≤ cut from Nat.zero_le cut.val))

/-- A normal generated refusal retains its exact error, callback and allowance, and
cannot be reinterpreted as a successful receipt or release event. -/
theorem refusal_no_returned {after : Usize} {error : dependent_payload.continuation.Error}
    {back : core.result.Result Produced dependent_payload.continuation.Error → U32}
    (returned : dependent_writer.produce input capacity index remaining before =
      ok (.Err error, back, after)) (names : Handoff.Names) (cut : Cut) (value : Accepted.Witness) :
    ¬ Returned input capacity index remaining before names cut value := by
  rintro ⟨accepted, _⟩
  have impossible := Result.ok.inj (returned.symm.trans accepted.receipt.returned)
  cases impossible

theorem outer_no_returned
    (outer : dependent_writer.produce input capacity index remaining before = div ∨
      ∃ error, dependent_writer.produce input capacity index remaining before = fail error)
    (names : Handoff.Names) (cut : Cut) (value : Accepted.Witness) :
    ¬ Returned input capacity index remaining before names cut value := by
  rintro ⟨accepted, _⟩
  rcases outer with diverged | ⟨error, failed⟩
  · rw [accepted.receipt.returned] at diverged
    cases diverged
  · rw [accepted.receipt.returned] at failed
    cases failed

end Minerva.Verification.DependentPayload.WriterRestorationEvents

/-- info: 'Minerva.Verification.DependentPayload.WriterRestorationEvents.Cut' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRestorationEvents.Cut

/-- info: 'Minerva.Verification.DependentPayload.WriterRestorationEvents.stage' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRestorationEvents.stage

/-- info: 'Minerva.Verification.DependentPayload.WriterRestorationEvents.protocolPrefix' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRestorationEvents.protocolPrefix

/-- info: 'Minerva.Verification.DependentPayload.WriterRestorationEvents.protocol_path' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRestorationEvents.protocol_path

/-- info: 'Minerva.Verification.DependentPayload.WriterRestorationEvents.release_mem_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRestorationEvents.release_mem_prefix

/-- info: 'Minerva.Verification.DependentPayload.WriterRestorationEvents.Accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRestorationEvents.Accepted

/-- info: 'Minerva.Verification.DependentPayload.WriterRestorationEvents.accepted_from_receipt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRestorationEvents.accepted_from_receipt

/-- info: 'Minerva.Verification.DependentPayload.WriterRestorationEvents.Accepted.Witness' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRestorationEvents.Accepted.Witness

/-- info: 'Minerva.Verification.DependentPayload.WriterRestorationEvents.Accepted.witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRestorationEvents.Accepted.witness

/-- info: 'Minerva.Verification.DependentPayload.WriterRestorationEvents.Accepted.values' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRestorationEvents.Accepted.values

/-- info: 'Minerva.Verification.DependentPayload.WriterRestorationEvents.Accepted.latest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRestorationEvents.Accepted.latest

/-- info: 'Minerva.Verification.DependentPayload.WriterRestorationEvents.Accepted.prefix_observations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRestorationEvents.Accepted.prefix_observations

/-- info: 'Minerva.Verification.DependentPayload.WriterRestorationEvents.Accepted.evidence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRestorationEvents.Accepted.evidence

/-- info: 'Minerva.Verification.DependentPayload.WriterRestorationEvents.Accepted.mem_evidence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRestorationEvents.Accepted.mem_evidence

/-- info: 'Minerva.Verification.DependentPayload.WriterRestorationEvents.Accepted.releaseArrow' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRestorationEvents.Accepted.releaseArrow

/-- info: 'Minerva.Verification.DependentPayload.WriterRestorationEvents.Accepted.release_epi' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRestorationEvents.Accepted.release_epi

/-- info: 'Minerva.Verification.DependentPayload.WriterRestorationEvents.Accepted.evidence_eq_delayed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRestorationEvents.Accepted.evidence_eq_delayed

/-- info: 'Minerva.Verification.DependentPayload.WriterRestorationEvents.Accepted.finiteFutures' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRestorationEvents.Accepted.finiteFutures

/-- info: 'Minerva.Verification.DependentPayload.WriterRestorationEvents.Accepted.evidence_eq_principal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRestorationEvents.Accepted.evidence_eq_principal

/-- info: 'Minerva.Verification.DependentPayload.WriterRestorationEvents.Accepted.ReferenceCleanup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRestorationEvents.Accepted.ReferenceCleanup

/-- info: 'Minerva.Verification.DependentPayload.WriterRestorationEvents.Accepted.referenceCleanup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRestorationEvents.Accepted.referenceCleanup

/-- info: 'Minerva.Verification.DependentPayload.WriterRestorationEvents.Accepted.cleanupEvidence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRestorationEvents.Accepted.cleanupEvidence

/-- info: 'Minerva.Verification.DependentPayload.WriterRestorationEvents.Accepted.cleanupArrow' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRestorationEvents.Accepted.cleanupArrow

/-- info: 'Minerva.Verification.DependentPayload.WriterRestorationEvents.Accepted.cleanup_eq_nested' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRestorationEvents.Accepted.cleanup_eq_nested

/-- info: 'Minerva.Verification.DependentPayload.WriterRestorationEvents.Accepted.reference_contact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRestorationEvents.Accepted.reference_contact

/-- info: 'Minerva.Verification.DependentPayload.WriterRestorationEvents.Returned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRestorationEvents.Returned

/-- info: 'Minerva.Verification.DependentPayload.WriterRestorationEvents.refusal_no_returned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRestorationEvents.refusal_no_returned

/-- info: 'Minerva.Verification.DependentPayload.WriterRestorationEvents.outer_no_returned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRestorationEvents.outer_no_returned
