import Issy.Lifecycle.Funs

/-! Concrete borrowed-cell contracts preserve the generated backward functions. -/

namespace Minerva.Verification.Issy.LifecycleLease

open Aeneas Aeneas.Std issy_lifecycle lease release

theorem new_exact (target : U32) (ready : Bool) :
    CellLease.new target ready = .ok ({ target, ready }, CellLease.target) := rfl

theorem released_exact (target : U32) :
    CellLease.Insts.Issy_lifecycleReleaseRelease.try_release { target, ready := true } =
      .ok (.Released, fun _ => { target := 0#u32, ready := true }) := rfl

theorem retry_exact (target : U32) :
    CellLease.Insts.Issy_lifecycleReleaseRelease.try_release { target, ready := false } =
      .ok (.Retryable { target, ready := true }, fun outcome =>
        { target := match outcome with
            | .Retryable remaining => remaining.target
            | _ => target
          ready := false }) := by
  simp only [CellLease.Insts.Issy_lifecycleReleaseRelease.try_release,
    Bool.false_eq_true, ↓reduceIte]
  congr 2
  funext outcome
  rcases outcome with _ | ⟨value, ready⟩ | remaining <;> rfl

attribute [local irreducible] CellLease.new CellLease.Insts.Issy_lifecycleReleaseRelease.try_release

theorem release_once_exact (target : U32) (ready : Bool) :
    release_once target ready = .ok (ready, if ready then 0#u32 else target) := by
  cases ready <;> simp [release_once, new_exact, released_exact, retry_exact]

theorem release_with_retry_exact (target : U32) (ready : Bool) :
    release_with_retry target ready = .ok (true, 0#u32) := by
  cases ready <;> simp [release_with_retry, new_exact, released_exact, retry_exact]

theorem write_after_refusal_exact (target replacement : U32) :
    write_after_refusal target replacement = .ok replacement := by
  simp [write_after_refusal, new_exact, retry_exact]

end Minerva.Verification.Issy.LifecycleLease

/-- info: 'Minerva.Verification.Issy.LifecycleLease.new_exact' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleLease.new_exact
/-- info: 'Minerva.Verification.Issy.LifecycleLease.released_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleLease.released_exact
/-- info: 'Minerva.Verification.Issy.LifecycleLease.retry_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleLease.retry_exact
/-- info: 'Minerva.Verification.Issy.LifecycleLease.release_once_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleLease.release_once_exact
/-- info: 'Minerva.Verification.Issy.LifecycleLease.release_with_retry_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleLease.release_with_retry_exact
/-- info: 'Minerva.Verification.Issy.LifecycleLease.write_after_refusal_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleLease.write_after_refusal_exact
