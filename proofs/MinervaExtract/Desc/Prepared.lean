import Desc.Judgment

open Aeneas Aeneas.Std Result
open affectio

namespace Desc.Prepared

/-- Index safety is independent of the semantic preparation obligations. -/
structure Bounds (p : desc.prepared.Prepared) : Prop where
  lease : p.renewed.key.val < p.store.leases.val.length
  state : p.renewed.key.val < p.store.resources.val.length

def committed (p : desc.prepared.Prepared) : desc.Store :=
  { p.store with
    resources := p.store.resources.set p.renewed.key p.state,
    leases := p.store.leases.set p.renewed.key p.renewed.lease,
    trace := p.trace }

def retained (p : desc.prepared.Prepared) (h : Bounds p) : desc.prepared.Receipt :=
  { outcome := p.outcome, owner := p.outcome.resource.map (fun _ => p.renewed),
    retired_state := p.store.resources.val[p.renewed.key.val]'h.state,
    retired_trace := p.store.trace }

/-- The second component writes back the exclusive store borrow, not a reusable Rust owner. -/
theorem commit_eq (p : desc.prepared.Prepared) (h : Bounds p) :
    desc.prepared.Prepared.commit p = ok (retained p h, { p with store := committed p }) := by
  simp only [desc.prepared.Prepared.commit, vec_index_mut _ _ h.lease,
    vec_index_mut _ _ h.state, bind_tc_ok, core.mem.replace]
  cases hr : p.outcome.resource <;> simp [core.option.Option.is_some, hr, retained, committed]

theorem root_eq (p : desc.prepared.Prepared) (h : Bounds p) :
    desc.prepared.prepared_commit_extraction_root p =
      ok (retained p h, { p with store := committed p }) := by
  simp [desc.prepared.prepared_commit_extraction_root, commit_eq p h]

theorem retained_outcome (p : desc.prepared.Prepared) (h : Bounds p) :
    desc.prepared.Receipt.impl.outcome (retained p h) = ok p.outcome := rfl

theorem retained_owner (p : desc.prepared.Prepared) (h : Bounds p) :
    desc.prepared.Receipt.impl.owner (retained p h) =
      ok (p.outcome.resource.map (fun _ => p.renewed)) := rfl

/-- These are logical materialization obligations; native reservation success is not modeled. -/
structure Ready (p : desc.prepared.Prepared) (origin : Claim) (request : Request) : Prop where
  wf : Wf p.store
  view : desc.Store.view p.store origin.handle = ok (.Ok origin.state)
  identity : p.renewed.store = p.store.identity
  key : p.renewed.key = origin.handle.key
  generation : p.renewed.lease.val = origin.handle.lease.val + 1
  evaluation : desc.run_admitted request.program request.env origin.state = ok p.outcome
  stored : StoredOutcome origin.state p.outcome p.state
  trace : p.trace.val = p.store.trace.val ++ p.outcome.trace.val

theorem Ready.bounds {p : desc.prepared.Prepared} {origin : Claim} {request : Request}
    (h : Ready p origin request) : Bounds p := by
  obtain ⟨hc, _, _⟩ := view_ok h.wf h.view
  exact ⟨by simpa [h.key] using hc.key, by simpa [h.key] using hc.slot_lt h.wf⟩

theorem Ready.retired_state {p : desc.prepared.Prepared} {origin : Claim} {request : Request}
    (h : Ready p origin request) : (retained p h.bounds).retired_state = origin.state := by
  obtain ⟨hc, hs, _⟩ := view_ok h.wf h.view
  simpa [retained, slot, h.key] using hs.symm

theorem Ready.stale {p : desc.prepared.Prepared} {origin : Claim} {request : Request}
    (h : Ready p origin request) :
    desc.Store.view (committed p) origin.handle = ok (.Err .Stale) := by
  obtain ⟨hc, _, _⟩ := view_ok h.wf h.view
  exact stale_of_set hc.identity (by simp [committed, h.key]) hc.key h.generation

/-- Releasing the receipt is deliberately absent from this value-level projection. -/
def observe (result : Result (desc.prepared.Receipt × desc.prepared.Prepared)) : RunComputation := do
  let (receipt, returned) ← result
  ok (.Ok (receipt.outcome, receipt.owner), returned.store)

theorem Ready.correspondence {p : desc.prepared.Prepared} {origin : Claim} {request : Request}
    (h : Ready p origin request) :
    observe (desc.prepared.Prepared.commit p) =
      desc.Store.run p.store request.program origin.handle request.env := by
  obtain ⟨hc, hs, hlive⟩ := view_ok h.wf h.view
  have hlt : origin.handle.lease.val < U64.max := by
    have := p.renewed.lease.hmax
    have := h.generation
    scalar_tac
  have htrace : p.store.trace.val.length + p.outcome.trace.val.length ≤ Usize.max := by
    have hp := p.trace.property
    rw [h.trace, List.length_append] at hp
    exact hp
  obtain ⟨next, hnext, trace, htr, hsome, hnone⟩ := run_ok h.wf hc
    (hs ▸ hlive) request.environment hlt (hs ▸ h.evaluation) htrace
  have hn : next = p.renewed.lease := UScalar.eq_of_val_eq (hnext.trans h.generation.symm)
  have ht : trace = p.trace := Subtype.ext (htr.trans h.trace.symm)
  subst next trace
  have hh : ({ store := p.store.identity, key := origin.handle.key, lease := p.renewed.lease } :
      desc.Handle) = p.renewed := by
    cases hh' : p.renewed
    simpa [hh'] using And.intro h.identity.symm h.key.symm
  rw [commit_eq p h.bounds]
  simp only [observe, bind_tc_ok, retained]
  cases hr : p.outcome.resource with
  | some state =>
    have heq : p.state = state := by simpa [StoredOutcome, hr] using h.stored
    simpa [committed, h.key, heq, hr, hh] using (hsome state hr).symm
  | none =>
    have replay : FaultReplay origin.state p.state p.outcome.trace.val := by
      simpa [StoredOutcome, hr] using h.stored
    have room : origin.state.prefix.val.length + (writeBits p.outcome.trace.val).length ≤
        Usize.max := by
      have hp := p.state.prefix.property
      rw [replay.prefix_eq, List.length_append] at hp
      exact hp
    obtain ⟨state, hf, hfrel⟩ := private_fault_total p.outcome origin.state room
    have heq := replay.unique hfrel
    subst state
    simpa [committed, h.key, hr] using (hnone hr p.state (hs ▸ hf)).symm

/-- All observations refer to the same actual commit and interpreter result. -/
theorem Ready.handoff {p : desc.prepared.Prepared} {origin : Claim} {request : Request}
    (h : Ready p origin request) :
    ∃ receipt after,
      desc.prepared.prepared_commit_extraction_root p = ok (receipt, { p with store := after }) ∧
      desc.Store.run p.store request.program origin.handle request.env =
        ok (.Ok (receipt.outcome, receipt.owner), after) ∧
      desc.prepared.receipt_outcome_extraction_root receipt = ok p.outcome ∧
      desc.prepared.receipt_owner_extraction_root receipt =
        ok (p.outcome.resource.map (fun _ => p.renewed)) ∧
      receipt.retired_state = origin.state ∧ receipt.retired_trace = p.store.trace ∧
      after = committed p ∧ desc.Store.view after origin.handle = ok (.Err .Stale) := by
  refine ⟨retained p h.bounds, committed p, root_eq p h.bounds, ?_,
    rfl, rfl, h.retired_state, rfl, rfl, h.stale⟩
  rw [← h.correspondence, commit_eq p h.bounds]
  rfl

theorem Ready.fault {p : desc.prepared.Prepared} {origin : Claim} {request : Request}
    (h : Ready p origin request) (hf : p.outcome.resource = none) :
    (retained p h.bounds).owner = none ∧
      FaultReplay origin.state p.state p.outcome.trace.val ∧
      (retained p h.bounds).retired_state = origin.state ∧
      (retained p h.bounds).retired_trace = p.store.trace := by
  exact ⟨by simp [retained, hf], by simpa [StoredOutcome, hf] using h.stored, h.retired_state, rfl⟩

/-- Borrowed historical data does not depend on a later store or its current generation. -/
theorem retained_after_later_commit (first second : desc.prepared.Prepared)
    (hfirst : Bounds first) (hsecond : Bounds second) :
    (do
      let (_, written) ← desc.prepared.Prepared.commit second
      let outcome ← desc.prepared.Receipt.impl.outcome (retained first hfirst)
      ok (outcome, written.store)) = ok (first.outcome, committed second) := by
  simp [commit_eq second hsecond, retained_outcome]

/-- Capacity establishes a logical witness, not successful native allocation. -/
theorem realizable (store : desc.Store) (origin : Claim) (request : Request)
    (hwf : Wf store) (hv : desc.Store.view store origin.handle = ok (.Ok origin.state))
    (hlt : origin.handle.lease.val < U64.max)
    (hroom : StoreRunRoom store request.program origin.state) :
    ∃ p, p.store = store ∧ Ready p origin request := by
  obtain ⟨hc, hs, hlive⟩ := view_ok hwf hv
  obtain ⟨outcome, state, next, trace, heval, _, hstored, _, hnext, htrace, _⟩ :=
    run_live_spec hwf hc (hs ▸ hlive) request.environment hlt
      (admitted_scoped request.admitted) (hs ▸ hroom)
  exact ⟨{ store, renewed := { store := store.identity, key := origin.handle.key, lease := next }, state, trace, outcome }, rfl,
    hwf, hv, rfl, rfl, hnext, hs ▸ heval, hs ▸ hstored, htrace⟩

theorem Ready.owned {p : desc.prepared.Prepared} {origin : Claim} {request : Request}
    {frame : List Claim} (h : Ready p origin request) (ho : Owns p.store (origin :: frame))
    (hroom : StoreRunRoom p.store request.program origin.state) :
    RunPost request.program request.env origin frame p.store (committed p)
      (retained p h.bounds).outcome (retained p h.bounds).owner := by
  have post := ho.run_judgment request.program request.env
    (admitted_scoped request.admitted) hroom
  rw [← h.correspondence, commit_eq p h.bounds] at post
  exact post

end Desc.Prepared

/-- info: 'Desc.Prepared.Bounds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Bounds

/-- info: 'Desc.Prepared.committed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.committed

/-- info: 'Desc.Prepared.retained' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.retained

/-- info: 'Desc.Prepared.commit_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.commit_eq

/-- info: 'Desc.Prepared.root_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.root_eq

/-- info: 'Desc.Prepared.retained_outcome' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.retained_outcome

/-- info: 'Desc.Prepared.retained_owner' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.retained_owner

/-- info: 'Desc.Prepared.Ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Ready

/-- info: 'Desc.Prepared.Ready.bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Ready.bounds

/-- info: 'Desc.Prepared.Ready.retired_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Ready.retired_state

/-- info: 'Desc.Prepared.Ready.stale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Ready.stale

/-- info: 'Desc.Prepared.observe' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.observe

/-- info: 'Desc.Prepared.Ready.correspondence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Ready.correspondence

/-- info: 'Desc.Prepared.Ready.handoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Ready.handoff

/-- info: 'Desc.Prepared.Ready.fault' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Ready.fault

/-- info: 'Desc.Prepared.retained_after_later_commit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.retained_after_later_commit

/-- info: 'Desc.Prepared.realizable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.realizable

/-- info: 'Desc.Prepared.Ready.owned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Ready.owned

/-- info: 'affectio.desc.prepared.Prepared' depends on axioms: [propext] -/
#guard_msgs in
#print axioms affectio.desc.prepared.Prepared

/-- info: 'affectio.desc.prepared.Receipt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms affectio.desc.prepared.Receipt

/-- info: 'affectio.desc.prepared.Prepared.commit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms affectio.desc.prepared.Prepared.commit

/-- info: 'affectio.desc.prepared.Receipt.impl.outcome' depends on axioms: [propext] -/
#guard_msgs in
#print axioms affectio.desc.prepared.Receipt.impl.outcome

/-- info: 'affectio.desc.prepared.Receipt.impl.owner' depends on axioms: [propext] -/
#guard_msgs in
#print axioms affectio.desc.prepared.Receipt.impl.owner

/-- info: 'affectio.desc.prepared.prepared_commit_extraction_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms affectio.desc.prepared.prepared_commit_extraction_root

/-- info: 'affectio.desc.prepared.receipt_outcome_extraction_root' depends on axioms: [propext] -/
#guard_msgs in
#print axioms affectio.desc.prepared.receipt_outcome_extraction_root

/-- info: 'affectio.desc.prepared.receipt_owner_extraction_root' depends on axioms: [propext] -/
#guard_msgs in
#print axioms affectio.desc.prepared.receipt_owner_extraction_root
