import Minerva.Verification.Issy.SignedReceiptLet

/-! The generated issuances and both native calls are checked at the caller's
actual first return. The extra lexical Boolean is reusable metadata. -/

namespace Minerva.Verification.Issy.SignedReceiptLet.Examples

open Aeneas Aeneas.Std Result issy_lifecycle bounds shared_bounds CategoryTheory
open Minerva.Verification.ReceiptLetJoin
open MinervaOrder.FunctorToTypesSlice
open scoped Classical

private def lower (four : Bool) : U32 := if four then 4#u32 else 3#u32

private def root (four : Bool) : SharedBoundsFutureCore.State :=
  ⟨⟨⟨⟨lower four, 6#u32⟩⟩, ⟨⟨1#u32, 2#u32⟩⟩, ⟨2#u32⟩⟩,
    by cases four <;> constructor <;> unfold BoundsObservation.Valid <;> decide⟩

private def entry (four : Bool) : Issuance :=
  ⟨lower four, 6#u32, 1#u32, 2#u32, 2#u32, root four, by
    rw [SharedBoundsGenerated.issue_complete]
    cases four <;> rfl⟩

private abbrev frame := [entry false, entry true]

private def site (four : Bool) (request : Request) : CallSite frame :=
  let position : Fin frame.length := if four then 1 else 0
  ⟨position, [], (frame.get position).root, .nil _, request⟩

private abbrev refused := SharedBoundsFollowup.refusalRequest
private abbrev accepted := SharedBoundsFollowup.successRequest

/-- The unordered refusal retains the middle owner. The actual second call
succeeds on the other side, consumes a credit and changes that owner. -/
theorem continuing_refusal :
    let c := site false refused
    let i := c.issued
    let s := continuation i
    shared_bounds_client.issue 3#u32 6#u32 1#u32 2#u32 2#u32 = ok (.Ok c.root.val) ∧
      SharedBounds.invoke c.current.val c.request = ok i.reply ∧
      i.reply.invocation.decision = .Refused .Unordered ∧
      i.reply.invocation.canonical = .Err ⟨3#u32⟩ ∧
      i.reply.owner = c.current.val ∧
      s.request = ⟨.Right, 0#u32, 4294967295#u32, 3#u32⟩ ∧
      SharedBounds.invoke i.reply.owner s.request = ok s.second ∧
      s.second.invocation.canonical = .Ok 1#u32 ∧
      s.second.owner.allowance.remaining = 1#u32 ∧ s.second.owner ≠ i.reply.owner ∧
      SharedBounds.invoke_with_followup c.current.val c.request = ok (erase ⟨i,s⟩) ∧
      observe id (site false) refused 0 = {⟨i,s⟩} := by
  let c := site false refused
  let i := c.issued
  obtain ⟨_, observation, first, second, returned⟩ := at_call id (site false) refused 0
  refine ⟨(entry false).returned, first, rfl, rfl, rfl, rfl, second, rfl, rfl, ?_, returned, observation⟩
  intro same
  have debit := congrArg (fun owner : SharedBounds => owner.allowance.remaining.val) same
  exact (by decide : (1 : Nat) ≠ 2) debit

/-- The unequal lexical points coalesce under the actual signed context map.
Changing the retained first request changes the entered second request. -/
theorem contraction_threads_owner :
    let f : Request × Bool → Request := Prod.fst
    let c := site false refused
    let i := c.issued
    let a := (refused, false)
    let b := (refused, true)
    point 0 i a ≠ point 0 i b ∧
      (CategoryOfElements.map (totalNatTrans (reindex f).interpret.map)).obj (point 0 i a) =
        (CategoryOfElements.map (totalNatTrans (reindex f).interpret.map)).obj (point 0 i b) ∧
      observe f (site false) a 0 = {⟨i, continuation i⟩} ∧
      observe f (site false) b 0 = {⟨i, continuation i⟩} ∧
      SharedBounds.invoke i.reply.owner (continuation i).request = ok (continuation i).second ∧
      SharedBounds.invoke_with_followup c.current.val c.request = ok (erase ⟨i, continuation i⟩) ∧
      observe f (site false) (accepted, false) 0 =
        {⟨(site false accepted).issued, continuation (site false accepted).issued⟩} ∧
      (continuation (site false accepted).issued).request ≠ (continuation i).request := by
  let f : Request × Bool → Request := Prod.fst
  obtain ⟨_, left, _, middle, returned⟩ := at_call f (site false) (refused, false) 0
  obtain ⟨_, right, _⟩ := at_call f (site false) (refused, true) 0
  obtain ⟨_, changed, _⟩ := at_call f (site false) (accepted, false) 0
  refine ⟨?_, rfl, left, right, middle, returned, changed, ?_⟩
  · intro same
    exact Bool.false_ne_true (congrArg (fun p => p.2.2.2) same)
  · intro same
    have side := congrArg Request.side same
    change Side.Left = .Right at side
    cases side

/-- The first call widens the left bounds. At the exact selected request
the returned middle refuses, while the stale entry state would accept. -/
theorem stale_owner_changes_second :
    let c := site false accepted
    let i := c.issued
    let s := continuation i
    SharedBounds.invoke c.current.val c.request = ok i.reply ∧
      i.reply.invocation.canonical = .Ok 3#u32 ∧
      s.request = ⟨.Left, 3#u32, 4294967295#u32, 107#u32⟩ ∧
      SharedBounds.invoke i.reply.owner s.request = ok s.second ∧
      s.second.invocation.decision = .Refused .NonContaining ∧
      (∃ stale : Reply, SharedBounds.invoke c.current.val s.request = ok stale ∧
        stale.invocation.decision = .Accepted ∧ stale ≠ s.second) ∧
      SharedBounds.invoke_with_followup c.current.val c.request = ok (erase ⟨i,s⟩) := by
  let c := site false accepted
  let i := c.issued
  let s := continuation i
  let stale := SharedBoundsGenerated.complete c.current.val s.request
  refine ⟨i.actual, rfl, rfl, s.entered, rfl,
    ⟨stale, SharedBoundsGenerated.invoke_complete _ _, rfl, ?_⟩, (caller_exact c).2⟩
  intro same
  have decision := congrArg (fun r : Reply => r.invocation.decision) same
  change Decision.Accepted = .Refused .NonContaining at decision
  cases decision

/-- Both issuing positions produce the same unordered reason and the same
second canonical success. Their saved lower bounds select unequal payloads. -/
theorem refusal_bounds_select_distinct_requests :
    let a := site false refused
    let b := site true refused
    let i := a.issued
    let j := b.issued
    let s := continuation i
    let t := continuation j
    (shared_bounds_client.issue 3#u32 6#u32 1#u32 2#u32 2#u32 = ok (.Ok a.root.val) ∧
      shared_bounds_client.issue 4#u32 6#u32 1#u32 2#u32 2#u32 = ok (.Ok b.root.val)) ∧
      i.site.position ≠ j.site.position ∧
      i.reply.invocation.decision = .Refused .Unordered ∧ i.reply.invocation.decision = j.reply.invocation.decision ∧
      i.reply.invocation.canonical = .Err ⟨3#u32⟩ ∧ j.reply.invocation.canonical = .Err ⟨4#u32⟩ ∧
      s.second.invocation.canonical = .Ok 1#u32 ∧ s.second.invocation.canonical = t.second.invocation.canonical ∧
      s.second.invocation.request.payload = 3#u32 ∧ t.second.invocation.request.payload = 4#u32 ∧
      SharedBounds.invoke_with_followup a.current.val a.request = ok (erase ⟨i,s⟩) ∧
      SharedBounds.invoke_with_followup b.current.val b.request = ok (erase ⟨j,t⟩) := by
  exact ⟨⟨(entry false).returned, (entry true).returned⟩, by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    (caller_exact _).2, (caller_exact _).2⟩

private noncomputable def alternatives : MinervaOrder.FutureEvidence.Behavior (Receipts frame) 0 where
  app _ := {(site false refused).issued, (site true refused).issued}
  transport := by
    intro _ _ _ _ _ member
    exact member

private noncomputable def alternativesPoint : (totalFunctor (Lexical frame Bool).context).Elements :=
  ⟨0, ⟨alternatives, true⟩⟩

/-- On a profile with both actual first returns, the signed binder links
each issuing position only to its own second request payload. -/
theorem two_receipts_keep_their_followups :
    let observed := (observeFuture (𝟙 alternativesPoint)).image
      (fun answer => (answer.1.site.position.val, answer.2.second.invocation.request.payload.val))
    observed = {(0,3), (1,4)} ∧ (0,4) ∉ observed ∧ (1,3) ∉ observed := by
  let observed := (observeFuture (𝟙 alternativesPoint)).image
    (fun answer => (answer.1.site.position.val, answer.2.second.invocation.request.payload.val))
  have exactRows : observed = {(0,3), (1,4)} := by
    unfold observed
    rw [signed_future, Finset.image_image]
    change ({(site false refused).issued, (site true refused).issued} : Finset _).image _ = _
    simp only [Finset.image_insert, Finset.image_singleton]
    rfl
  change observed = _ ∧ (0,4) ∉ observed ∧ (1,3) ∉ observed
  rw [exactRows]
  decide

end Minerva.Verification.Issy.SignedReceiptLet.Examples

/-- info: 'Minerva.Verification.Issy.SignedReceiptLet.Examples.continuing_refusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SignedReceiptLet.Examples.continuing_refusal

/-- info: 'Minerva.Verification.Issy.SignedReceiptLet.Examples.contraction_threads_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SignedReceiptLet.Examples.contraction_threads_owner

/-- info: 'Minerva.Verification.Issy.SignedReceiptLet.Examples.stale_owner_changes_second' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SignedReceiptLet.Examples.stale_owner_changes_second

/-- info: 'Minerva.Verification.Issy.SignedReceiptLet.Examples.refusal_bounds_select_distinct_requests' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SignedReceiptLet.Examples.refusal_bounds_select_distinct_requests

/-- info: 'Minerva.Verification.Issy.SignedReceiptLet.Examples.two_receipts_keep_their_followups' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SignedReceiptLet.Examples.two_receipts_keep_their_followups
