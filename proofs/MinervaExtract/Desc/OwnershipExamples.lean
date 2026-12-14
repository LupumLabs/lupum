import Desc.OwnershipEvaluation

open Aeneas Aeneas.Std Result
open affectio

namespace Desc.OwnershipExamples

theorem allocation_adds_distinct_claim {store : desc.Store} {frame : List Claim}
    (h : Owns store frame) (allowance : Std.U64) (hroom : store.resources.val.length < Usize.max) :
    ∃ claim store', desc.Store.allocate store allowance = ok (claim.handle, store') ∧
      Owns store' (claim :: frame) ∧ (footprint (claim :: frame)).card = (footprint frame).card + 1 ∧
      ¬ Owns store' [claim, claim] := by
  obtain ⟨handle, store', ha, ho, _, _⟩ := h.allocate allowance hroom
  exact ⟨{ handle, state := freshState (alloc.vec.Vec.len store.resources) allowance }, store',
    ha, ho, by rw [ho.card, h.card]; rfl, Owns.no_duplicate⟩

/-- Distinct generation numbers cannot turn aliases into disjoint resources. -/
theorem generations_do_not_split_ownership (store : desc.Store) (identity : Std.U32)
    (key : Std.Usize) (first second : Std.U64) (before after : desc.State) :
    ¬ Owns store [
      { handle := { store := identity, key, lease := first }, state := before },
      { handle := { store := identity, key, lease := second }, state := after }] := by
  intro h
  have hd := h.distinct
  simp [resourceId] at hd

theorem fault_preserves_other_claims {store after : desc.Store} {claim : Claim} {frame : List Claim}
    (h : Owns store (claim :: frame)) (program : desc.Program) (env : Slice Bool)
    (hs : Scoped program) (hroom : StoreRunRoom store program claim.state)
    {outcome : desc.Outcome} {renewed : Option desc.Handle}
    (hr : desc.Store.run store program claim.handle env = ok (.Ok (outcome, renewed), after))
    (hfault : outcome.tag = .Fault) :
    renewed = none ∧ Owns after frame ∧ desc.Store.view after claim.handle = ok (.Err .Stale) := by
  obtain ⟨result, store', hc, hp⟩ := h.run program env hs hroom
  rw [hr] at hc
  cases hc
  have hn : outcome.resource = none := by simpa [OutcomeShape, hfault] using hp.2.1
  cases renewed with
  | none => exact ⟨rfl, by simpa [RunOwns, hn] using hp.1, hp.2.2.2.1⟩
  | some handle =>
    have impossible : False := by simpa [RunOwns, hn] using hp.1
    exact impossible.elim

theorem refusal_renews_same_resource {store after : desc.Store} {claim : Claim} {frame : List Claim}
    (h : Owns store (claim :: frame)) (program : desc.Program) (env : Slice Bool)
    (hs : Scoped program) (hroom : StoreRunRoom store program claim.state)
    {outcome : desc.Outcome} {renewed : Option desc.Handle}
    (hr : desc.Store.run store program claim.handle env = ok (.Ok (outcome, renewed), after))
    (hrefusal : outcome.tag = .Refusal) :
    ∃ state handle, outcome.resource = some state ∧ renewed = some handle ∧
      Owns after ({ handle, state } :: frame) ∧ resourceId handle = resourceId claim.handle := by
  obtain ⟨result, store', hc, hp⟩ := h.run program env hs hroom
  rw [hr] at hc
  cases hc
  cases ho : outcome.resource with
  | none =>
    have impossible : False := by simpa [OutcomeShape, hrefusal, ho] using hp.2.1
    exact impossible.elim
  | some state =>
    cases renewed with
    | none =>
      have impossible : False := by simpa [RunOwns, ho] using hp.1
      exact impossible.elim
    | some handle => exact ⟨state, handle, rfl, rfl, by simpa [RunOwns, ho] using hp.1⟩

end Desc.OwnershipExamples

/-- info: 'Desc.OwnershipExamples.allocation_adds_distinct_claim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.OwnershipExamples.allocation_adds_distinct_claim

/-- info: 'Desc.OwnershipExamples.generations_do_not_split_ownership' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.OwnershipExamples.generations_do_not_split_ownership

/-- info: 'Desc.OwnershipExamples.fault_preserves_other_claims' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.OwnershipExamples.fault_preserves_other_claims

/-- info: 'Desc.OwnershipExamples.refusal_renews_same_resource' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.OwnershipExamples.refusal_renews_same_resource
