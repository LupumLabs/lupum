import Desc.PreparedRetirement

/-! A caller can record copyable fields while a bank receipt is live. This
client interpretation composes the extracted roots on the side of checkout
where native backing has passed the capacity check. Neither native allocation
identity nor a right to borrow the consumed receipt occurs in the archive. -/

open Aeneas Aeneas.Std Result
open affectio _root_.Desc _root_.Desc.Prepared

namespace Minerva.Verification.PublishedReceiptCustody

/-- Source fields with Rust `Copy` implementations. The receipt's vectors are
only read while the bank receipt is live. -/
structure Observation where
  tag : desc.Tag
  packet : Option (Bool × desc.Witness)

def observe (outcome : desc.Outcome) : Observation :=
  ⟨outcome.tag, outcome.history.val.head?.map (fun p => (p.value, p.witness))⟩

structure Publication where
  origin : desc.Handle
  observation : Observation

/-- An occurrence in this linear store history is identified by the complete
consumed handle. Different store histories need separate archives. -/
def lookup (origin : desc.Handle) (archive : List Publication) : Option Publication :=
  archive.find? fun p =>
    decide ((p.origin.store, p.origin.key, p.origin.lease) = (origin.store, origin.key, origin.lease))

structure Client (R : Type) where
  store : desc.Store
  home : Option Bank.Buffers
  retirement : R
  archive : List Publication

/-- At checked checkout the generated reservations are initialized with exactly
the returned buffers. Only the generated borrow writebacks update store and
home. The caller chooses whether to record the observed scalar fields. -/
def useBank {R : Type} (retire : desc.prepared.bank.Retirement R) (keep : Bool)
    (request : Request) (handle : desc.Handle) (limits : desc.prepared.Limits) (c : Client R) :
    Result (core.result.Result (Option desc.Handle) (desc.prepared.PrepareError desc.prepared.bank.Error) ×
      Client R) := do
  let decision ← desc.prepared.admit desc.prepared.bank.Error c.store request.program handle request.env limits
  match decision with
  | .Err reason => ok (.Err reason, c)
  | .Ok admission =>
    match c.home with
    | none => ok (.Err (.Storage .Unavailable), c)
    | some buffers =>
      let storage ← desc.prepared.bank.bank_reservations_extraction_root admission buffers
      let (result, storeBack, rest) ← desc.prepared.bank.bank_factory_extraction_root c.store
        request.program handle request.env limits storage
      match result with
      | .Err reason =>
        ok (.Err reason, { c with store := storeBack (.Err reason), home := some rest.buffers })
      | .Ok prepared =>
        let (held, homeBack, written) ← desc.prepared.bank.bank_commit_extraction_root
          ⟨prepared, none, rest.buffers⟩
        let outcome ← desc.prepared.receipt_outcome_extraction_root held.receipt
        let owner ← desc.prepared.receipt_owner_extraction_root held.receipt
        let archive := if keep then ⟨handle, observe outcome⟩ :: c.archive else c.archive
        let (writeback, next) ← desc.prepared.bank.bank_retire_extraction_root retire held c.retirement
        ok (.Ok owner, ⟨storeBack (.Ok written.prepared), (homeBack writeback).home, next, archive⟩)

/-- The erased receipt in the retirement result comes from this particular
admission, factory and commit. Forward source reads and the reconstructed
receipt describe the same values on return. Only the home is applied to the
bank and only the written store is applied to the store borrow. -/
def WritebackAt {R : Type} (retire : desc.prepared.bank.Retirement R)
    (request : Request) (handle : desc.Handle) (limits : desc.prepared.Limits)
    (c : Client R) (after : desc.Store) (next : R) (outcome : desc.Outcome)
    (owner : Option desc.Handle) : Prop :=
  ∃ admission storage p held back written restored,
    c.home = some Bank.emptyBuffers ∧
    desc.prepared.admit desc.prepared.bank.Error c.store request.program handle request.env limits =
      ok (.Ok admission) ∧
    desc.prepared.bank.bank_reservations_extraction_root admission Bank.emptyBuffers = ok storage ∧
    desc.prepared.bank.bank_factory_extraction_root c.store request.program handle request.env limits storage =
      ok (.Ok p, factoryWriteback c.store, Bank.atStage admission .Done) ∧
    desc.prepared.bank.bank_commit_extraction_root ⟨p, none, (Bank.atStage admission .Done).buffers⟩ =
      ok (held, back, written) ∧
    desc.prepared.bank.bank_retire_extraction_root retire held c.retirement = ok (restored, next) ∧
    restored.receipt = held.receipt ∧
    desc.prepared.receipt_outcome_extraction_root restored.receipt = ok outcome ∧
    desc.prepared.receipt_owner_extraction_root restored.receipt = ok owner ∧
    (back restored).home = some Bank.emptyBuffers ∧ written.prepared.store = after

/-- A successful admission and the local retirement laws suffice. The written
observation agrees with the independently generated interpreter call at this
exact input handle. The generated retirement actions run on the old store's
displaced state and trace and on the returned outcome. -/
theorem use_admitted {R : Type} (retire : desc.prepared.bank.Retirement R)
    {Valid : R → Prop} (law : Retirement.Primitives retire Valid) (keep : Bool)
    (request : Request) (handle : desc.Handle) (limits : desc.prepared.Limits)
    (c : Client R) (admission : desc.prepared.Admission) (wf : Wf c.store)
    (available : c.home = some Bank.emptyBuffers) (valid : Valid c.retirement)
    (admitted : desc.prepared.admit desc.prepared.bank.Error c.store request.program handle
      request.env limits = ok (.Ok admission)) :
    ∃ before p next packet, p.store = c.store ∧
      Ready p ⟨handle, before⟩ request ∧ Valid next ∧
      useBank retire keep request handle limits c =
        ok (.Ok (p.outcome.resource.map fun _ => p.renewed),
          ⟨committed p, some Bank.emptyBuffers, next,
            if keep then ⟨handle, observe p.outcome⟩ :: c.archive else c.archive⟩) ∧
      desc.Store.run c.store request.program handle request.env =
        ok (.Ok (p.outcome, p.outcome.resource.map fun _ => p.renewed), committed p) ∧
      p.outcome.history.val = packet.toList ∧
      Retirement.Calls retire c.retirement (Retirement.plan before c.store.trace p.outcome packet) next ∧
      WritebackAt retire request handle limits c (committed p) next p.outcome
        (p.outcome.resource.map fun _ => p.renewed) := by
  obtain ⟨storage, before, p, packet, entry, factory, same, ready, single, _⟩ :=
    Retirement.factory_single c.store wf request handle limits admission Bank.emptyBuffers rfl admitted
  let wrapped : desc.prepared.bank.Prepared := ⟨p, none, Bank.emptyBuffers⟩
  obtain ⟨next, retired, validNext, calls⟩ := Retirement.retire_receipt retire law
    (Retirement.held wrapped ready.bounds) packet single c.retirement valid
  have returned := Retirement.returned_empty Bank.emptyBuffers packet p.outcome.resource rfl
  have operation := ready.correspondence
  rw [_root_.Desc.Prepared.commit_eq p ready.bounds] at operation
  refine ⟨before, p, next, packet, same, ready, validNext, ?_, same ▸ operation.symm, single, ?_, ?_⟩
  · simp only [useBank, admitted, available, entry, factory, bind_tc_ok]
    change (show Result (core.result.Result (Option desc.Handle)
      (desc.prepared.PrepareError desc.prepared.bank.Error) × Client R) from do
      let (held, back, written) ← desc.prepared.bank.bank_commit_extraction_root wrapped
      let (restored, next) ← desc.prepared.bank.bank_retire_extraction_root retire held c.retirement
      ok (.Ok held.receipt.owner, ⟨written.prepared.store, (back restored).home, next,
        if keep then ⟨handle, observe held.receipt.outcome⟩ :: c.archive else c.archive⟩)) = _
    rw [Retirement.commit_eq wrapped ready.bounds]
    change (do
      let (restored, next) ← desc.prepared.bank.bank_retire_extraction_root retire
        (Retirement.held wrapped ready.bounds) c.retirement
      ok (core.result.Result.Ok (p.outcome.resource.map fun _ => p.renewed),
        Client.mk (committed p) restored.home next
          (if keep then ⟨handle, observe p.outcome⟩ :: c.archive else c.archive))) = _
    rw [retired]
    rw [show Retirement.returned (Retirement.held wrapped ready.bounds).remaining packet
        (Retirement.held wrapped ready.bounds).receipt.outcome.resource = Bank.emptyBuffers from returned]
    rfl
  · change Retirement.Calls retire c.retirement
      (Retirement.plan (retained p ready.bounds).retired_state p.store.trace p.outcome packet) next at calls
    simpa only [ready.retired_state, same] using calls
  · exact ⟨admission, storage, p, _, _, _, _, available, admitted, entry, factory,
      Retirement.commit_eq wrapped ready.bounds, retired, rfl, rfl, rfl, congrArg some returned, rfl⟩

/-- The generated retirement result carries the *same* logical receipt when the
slot is written back. The only part of that result consumed by the commit's
bank writeback is its home, even if a different logical receipt is supplied. -/
theorem writeback_only_home {R : Type} (retire : desc.prepared.bank.Retirement R)
    {Valid : R → Prop} (law : Retirement.Primitives retire Valid)
    (p : desc.prepared.bank.Prepared) (bounds : Bounds p.prepared)
    (packet : Option desc.Packet) (single : p.prepared.outcome.history.val = packet.toList)
    (storage : R) (valid : Valid storage) :
    ∃ held back written restored next,
      desc.prepared.bank.bank_commit_extraction_root p = ok (held, back, written) ∧
      desc.prepared.bank.bank_retire_extraction_root retire held storage = ok (restored, next) ∧
      restored.receipt = held.receipt ∧
      (back restored).home = some (Retirement.returned p.remaining packet p.prepared.outcome.resource) ∧
      ∀ replacement, back { restored with receipt := replacement } = back restored := by
  obtain ⟨next, returned, _, _⟩ :=
    Retirement.retire_receipt retire law (Retirement.held p bounds) packet single storage valid
  exact ⟨_, _, _, _, _, Retirement.commit_eq p bounds, returned, rfl, rfl, fun _ => rfl⟩

end Minerva.Verification.PublishedReceiptCustody

/-- info: 'Minerva.Verification.PublishedReceiptCustody.Observation' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.PublishedReceiptCustody.Observation

/-- info: 'Minerva.Verification.PublishedReceiptCustody.observe' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.PublishedReceiptCustody.observe

/-- info: 'Minerva.Verification.PublishedReceiptCustody.Publication' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.PublishedReceiptCustody.Publication

/-- info: 'Minerva.Verification.PublishedReceiptCustody.lookup' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.PublishedReceiptCustody.lookup

/-- info: 'Minerva.Verification.PublishedReceiptCustody.Client' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.PublishedReceiptCustody.Client

/-- info: 'Minerva.Verification.PublishedReceiptCustody.useBank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PublishedReceiptCustody.useBank

/-- info: 'Minerva.Verification.PublishedReceiptCustody.WritebackAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PublishedReceiptCustody.WritebackAt

/-- info: 'Minerva.Verification.PublishedReceiptCustody.use_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PublishedReceiptCustody.use_admitted

/-- info: 'Minerva.Verification.PublishedReceiptCustody.writeback_only_home' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PublishedReceiptCustody.writeback_only_home
