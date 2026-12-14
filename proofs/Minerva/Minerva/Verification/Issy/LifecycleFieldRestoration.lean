import Minerva.Verification.Issy.LifecycleRetirement

/-! Retained field borrows restore their latest value into the current sibling frame. -/

namespace Minerva.Verification.Issy.LifecycleFieldRestoration

open Aeneas Aeneas.Std issy_lifecycle protocol release borrowed field

theorem write_pending (before value : U32) :
    WriteOnce.Insts.Issy_lifecycleReleaseBorrowedReleaseResourceU32.try_release
      (.Pending value) before = .ok (.Retryable .Ready, value) := rfl

theorem write_ready (before : U32) :
    WriteOnce.Insts.Issy_lifecycleReleaseBorrowedReleaseResourceU32.try_release
      .Ready before = .ok (.Released, before) := rfl

attribute [local irreducible] Borrowed.new Borrowed.try_release borrowed.finish
  WriteOnce.Insts.Issy_lifecycleReleaseBorrowedReleaseResourceU32.try_release

theorem finish_left_reserved (pair : Pair) (owner first later sibling : U32) :
    finish_left pair (.Retiring owner) owner first later sibling =
      .ok (true, ⟨later, sibling⟩, match U32.checked_add owner 1#u32 with
        | none => .Exhausted | some next => .Free next) := by
  have deferred (value : U32) := LifecycleRetirement.retry
    WriteOnce.Insts.Issy_lifecycleReleaseBorrowedReleaseResourceU32
    owner () value first (.Pending first) .Ready (write_pending value first)
  have completed (value : U32) := LifecycleRetirement.released
    WriteOnce.Insts.Issy_lifecycleReleaseBorrowedReleaseResourceU32
    owner () value value .Ready (write_ready value)
  simp [finish_left, LifecycleResource.new_exact, deferred, completed]
  rfl

theorem finish_left_mismatch (pair : Pair) (slot : Slot) (owner first later sibling : U32)
    (different : slot ≠ .Retiring owner) :
    finish_left pair slot owner first later sibling = .ok (false, pair, slot) := by
  simp [finish_left, LifecycleResource.new_exact,
    LifecycleRetirement.mismatch
      WriteOnce.Insts.Issy_lifecycleReleaseBorrowedReleaseResourceU32
      slot owner () pair.left (.Pending first) different]

end Minerva.Verification.Issy.LifecycleFieldRestoration

/-- info: 'Minerva.Verification.Issy.LifecycleFieldRestoration.write_pending' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleFieldRestoration.write_pending

/-- info: 'Minerva.Verification.Issy.LifecycleFieldRestoration.write_ready' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleFieldRestoration.write_ready

/-- info: 'Minerva.Verification.Issy.LifecycleFieldRestoration.finish_left_reserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleFieldRestoration.finish_left_reserved

/-- info: 'Minerva.Verification.Issy.LifecycleFieldRestoration.finish_left_mismatch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleFieldRestoration.finish_left_mismatch
