import Issy.Lifecycle.Funs
import Minerva.Verification.Issy.AeneasSpec

/-! Exact contracts for the extracted one-owner lifecycle candidate.
Rust borrows and release capabilities remain separate implementation obligations. -/

namespace Minerva.Verification.Issy.Lifecycle

open Aeneas Aeneas.Std issy_lifecycle.protocol

theorem ready_iff (slot : Slot) (notification : U32) (owner : Option U32) :
    dispatch slot notification owner = .ok .Ready ↔
      slot = .Active notification ∧ owner = some notification := by
  cases slot with
  | Free _ => simp [dispatch]
  | Retiring _ => simp [dispatch]
  | Exhausted => simp [dispatch]
  | Active current =>
      by_cases same : current = notification
      · subst current
        cases owner with
        | none => simp [dispatch]
        | some present =>
            by_cases equal : present = notification
            · subst present; simp [dispatch]
            · simp only [dispatch, if_neg equal]
              simp [equal]
      · simp [dispatch, same]

theorem dispatch_live (incarnation : U32) (owner : Option U32) :
    dispatch (.Active incarnation) incarnation owner =
      .ok (if owner = some incarnation then .Ready else .NeedsOwner) := by
  cases owner with
  | none => simp [dispatch]
  | some present =>
      by_cases same : present = incarnation
      · subst present; simp [dispatch]
      · simp [dispatch, same]

theorem dispatch_stale (slot : Slot) (notification : U32) (owner : Option U32)
    (stale : slot ≠ .Active notification) :
    dispatch slot notification owner = .ok .Stale := by
  cases slot <;> simp_all [dispatch]

theorem retired_stale (incarnation notification : U32) (owner : Option U32) :
    dispatch (.Retiring incarnation) notification owner = .ok .Stale := rfl

theorem missing_owner (incarnation : U32) :
    dispatch (.Active incarnation) incarnation none = .ok .NeedsOwner := by
  simp [dispatch]

theorem retire_exact (incarnation : U32) :
    retire (.Active incarnation) incarnation = .ok (true, .Retiring incarnation) := by
  simp [retire]

theorem retire_refusal (slot : Slot) (owner : U32) (different : slot ≠ .Active owner) :
    retire slot owner = .ok (false, slot) := by
  cases slot <;> simp_all [retire]

theorem reclaim_exact (incarnation : U32) :
    reclaim (.Retiring incarnation) incarnation =
      .ok (true, match U32.checked_add incarnation 1#u32 with
        | none => .Exhausted
        | some next => .Free next) := by
  simp [reclaim, lift]
  cases U32.checked_add incarnation 1#u32 <;> rfl

theorem reclaim_refusal (slot : Slot) (owner : U32) (different : slot ≠ .Retiring owner) :
    reclaim slot owner = .ok (false, slot) := by
  cases slot <;> simp_all [reclaim]

theorem successor_strict (incarnation next : U32)
    (advanced : U32.checked_add incarnation 1#u32 = some next) :
    incarnation.val < next.val := by
  have spec := U32.checked_add_bv_spec incarnation 1#u32
  simp only [advanced] at spec
  have : (1#u32).val = 1 := rfl
  omega

theorem reclaim_post (incarnation : U32) :
    WP.spec (reclaim (.Retiring incarnation) incarnation) (fun result =>
      result.1 = true ∧ match result.2 with
      | .Free next => incarnation.val < next.val
      | .Exhausted => U32.checked_add incarnation 1#u32 = none
      | _ => False) := by
  rw [reclaim_exact]
  cases step : U32.checked_add incarnation 1#u32 with
  | none => exact ⟨rfl, rfl⟩
  | some next => exact ⟨rfl, successor_strict incarnation next step⟩

theorem replacement_rejects_old (incarnation next : U32)
    (advanced : U32.checked_add incarnation 1#u32 = some next) :
    dispatch (.Active next) incarnation (some next) = .ok .Stale := by
  have strictly := successor_strict incarnation next advanced
  have different : next ≠ incarnation := by intro equality; subst next; omega
  simp [dispatch, different]

theorem exhausted_permanent (owner notification : U32) :
    retire .Exhausted owner = .ok (false, .Exhausted) ∧
    reclaim .Exhausted owner = .ok (false, .Exhausted) ∧
    dispatch .Exhausted notification (some owner) = .ok .Stale := by
  exact ⟨rfl, rfl, rfl⟩

attribute [local irreducible] retire dispatch

theorem closed_then_dispatch (incarnation notification : U32) :
    WP.spec (Aeneas.Std.bind (retire (.Active incarnation) incarnation)
      (fun result => dispatch result.2 notification (some incarnation)))
      (fun result => result = .Stale) := by
  have contract : WP.spec (retire (.Active incarnation) incarnation)
      (fun result => result = (true, Slot.Retiring incarnation)) := by
    rw [retire_exact]
    rfl
  apply WP.spec_bind contract
  intro (accepted, after) exactResult
  have state : after = Slot.Retiring incarnation := congrArg Prod.snd exactResult
  rw [state]
  rw [retired_stale]
  rfl

end Minerva.Verification.Issy.Lifecycle

/-- info: 'Minerva.Verification.Issy.Lifecycle.ready_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Lifecycle.ready_iff
/-- info: 'Minerva.Verification.Issy.Lifecycle.retired_stale' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Lifecycle.retired_stale
/-- info: 'Minerva.Verification.Issy.Lifecycle.missing_owner' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Lifecycle.missing_owner
/-- info: 'Minerva.Verification.Issy.Lifecycle.retire_exact' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Lifecycle.retire_exact
/-- info: 'Minerva.Verification.Issy.Lifecycle.retire_refusal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Lifecycle.retire_refusal
/-- info: 'Minerva.Verification.Issy.Lifecycle.reclaim_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Lifecycle.reclaim_exact
/-- info: 'Minerva.Verification.Issy.Lifecycle.reclaim_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Lifecycle.reclaim_refusal
/-- info: 'Minerva.Verification.Issy.Lifecycle.successor_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Lifecycle.successor_strict
/-- info: 'Minerva.Verification.Issy.Lifecycle.reclaim_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Lifecycle.reclaim_post
/-- info: 'Minerva.Verification.Issy.Lifecycle.replacement_rejects_old' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Lifecycle.replacement_rejects_old
/-- info: 'Minerva.Verification.Issy.Lifecycle.exhausted_permanent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Lifecycle.exhausted_permanent
/-- info: 'Minerva.Verification.Issy.Lifecycle.closed_then_dispatch' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Lifecycle.closed_then_dispatch

/-- info: 'Minerva.Verification.Issy.Lifecycle.dispatch_live' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Lifecycle.dispatch_live
/-- info: 'Minerva.Verification.Issy.Lifecycle.dispatch_stale' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Lifecycle.dispatch_stale
