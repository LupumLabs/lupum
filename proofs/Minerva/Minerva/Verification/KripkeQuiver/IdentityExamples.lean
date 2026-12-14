import Minerva.Verification.KripkeQuiver.CarrierGuard

/-! Named controls for the conditional carrier identity interface. Locations,
    validity, and targeting below are supplied model data, not native or extracted
    pointer semantics. Poisoned generated values test only the guard skeleton. -/

namespace Minerva.Verification.KripkeQuiver.IdentityExamples

open Aeneas Aeneas.Std Result
open minerva CarrierIdentity

private structure Locator where
  root : Nat
  projection : Nat
  epoch : Nat
deriving DecidableEq

private structure Reference where
  owner : Locator
  event : Nat

private abbrev Location := Nat × Nat

private def modelWorld (epoch : Nat) : World Locator Location where
  locate owner := if owner.epoch = epoch then some (owner.root, owner.projection) else none
  separated := by
    intro left right location leftLive rightLive
    split at leftLive
    next leftEpoch =>
      split at rightLive
      next rightEpoch =>
        have same := Option.some.inj (leftLive.trans rightLive.symm)
        have roots : left.root = right.root := congrArg Prod.fst same
        have projections : left.projection = right.projection := congrArg Prod.snd same
        cases left
        cases right
        simp_all
      next invalid => cases rightLive
    next invalid => cases leftLive

private def modelNative (epoch : Nat) : Native Reference Location where
  valid reference := reference.owner.epoch = epoch
  address reference := (reference.owner.root, reference.owner.projection)
  guard left right := decide
    ((left.owner.root, left.owner.projection) = (right.owner.root, right.owner.projection))
  guard_spec := by
    intro left right _ _
    simp

private theorem model_target (epoch : Nat) (reference : Reference)
    (live : reference.owner.epoch = epoch) :
    Targets (modelWorld epoch) (modelNative epoch) reference reference.owner :=
  ⟨live, by simp [modelWorld, modelNative, live]⟩

private abbrev leftOwner : Locator := ⟨0, 0, 0⟩
private abbrev rightOwner : Locator := ⟨0, 1, 0⟩
private abbrev nextOwner : Locator := ⟨0, 0, 1⟩
private abbrev framedOwner : Locator := ⟨1, 0, 0⟩
private abbrev original : Reference := ⟨leftOwner, 0⟩
private abbrev aliasedReference : Reference := ⟨leftOwner, 1⟩
private abbrev reborrow : Reference := ⟨leftOwner, 2⟩
private abbrev foreign : Reference := ⟨rightOwner, 3⟩
private abbrev renewed : Reference := ⟨nextOwner, 4⟩

theorem distinct_events_accept :
    original.event ≠ aliasedReference.event ∧ aliasedReference.event ≠ reborrow.event ∧
    (modelNative 0).guard original aliasedReference = true ∧
    (modelNative 0).guard aliasedReference reborrow = true := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · exact (guard_true_iff (modelWorld 0) (modelNative 0)
      (model_target 0 original rfl) (model_target 0 aliasedReference rfl)).mpr rfl
  · exact (guard_true_iff (modelWorld 0) (modelNative 0)
      (model_target 0 aliasedReference rfl) (model_target 0 reborrow rfl)).mpr rfl

private abbrev carrier : potentia.quiver.Quiv Unit 1#usize 1#usize :=
  ⟨Array.make 1#usize [()], Array.make 1#usize [⟨0#usize, 0#usize⟩], 0#u8⟩

theorem equal_payload_guard_impossible :
    ¬ ∃ factor : (potentia.quiver.Quiv Unit 1#usize 1#usize) ×
        (potentia.quiver.Quiv Unit 1#usize 1#usize) → Bool,
      ∀ pair : Reference × Reference,
        (modelNative 0).valid pair.1 → (modelNative 0).valid pair.2 →
        factor (carrier, carrier) = (modelNative 0).guard pair.1 pair.2 := by
  exact payload_guard_impossible (modelWorld 0) (modelNative 0) (fun _ => carrier)
    (model_target 0 original rfl) (model_target 0 aliasedReference rfl)
    (model_target 0 foreign rfl) (by decide) rfl

theorem projected_fields_remain_foreign :
    leftOwner.root = rightOwner.root ∧ leftOwner.epoch = rightOwner.epoch ∧
    leftOwner.projection ≠ rightOwner.projection ∧
    Targets (modelWorld 0) (modelNative 0) original leftOwner ∧
    Targets (modelWorld 0) (modelNative 0) foreign rightOwner ∧
    (modelNative 0).guard original foreign = false := by
  refine ⟨rfl, rfl, by decide, model_target 0 original rfl,
    model_target 0 foreign rfl, ?_⟩
  exact (guard_false_iff (modelWorld 0) (modelNative 0)
    (model_target 0 original rfl) (model_target 0 foreign rfl)).mpr (by decide)

private def focusedWorld : World Locator Location where
  locate owner := if owner.root = 0 then (modelWorld 0).locate owner else none
  separated := by
    intro left right location leftLive rightLive
    split at leftLive
    next leftIncluded =>
      split at rightLive
      next rightIncluded => exact (modelWorld 0).separated leftLive rightLive
      next excluded => cases rightLive
    next excluded => cases leftLive

private theorem frame : Extends focusedWorld (modelWorld 0) := by
  intro owner location live
  dsimp only [focusedWorld] at live
  split at live
  next included => exact live
  next excluded => cases live

theorem frame_preserves_targets :
    Targets (modelWorld 0) (modelNative 0) original leftOwner ∧
    Targets (modelWorld 0) (modelNative 0) aliasedReference leftOwner ∧
    focusedWorld.locate framedOwner = none ∧
    (modelWorld 0).locate framedOwner = some (1, 0) ∧
    (modelNative 0).guard original aliasedReference = true := by
  have oldOriginal : Targets focusedWorld (modelNative 0) original leftOwner := ⟨rfl, rfl⟩
  have oldAlias : Targets focusedWorld (modelNative 0) aliasedReference leftOwner := ⟨rfl, rfl⟩
  have newOriginal := oldOriginal.extend frame
  have newAlias := oldAlias.extend frame
  exact ⟨newOriginal, newAlias, rfl, rfl,
    (guard_true_iff (modelWorld 0) (modelNative 0) newOriginal newAlias).mpr rfl⟩

private def renamedWorld : World (Option Locator) Location where
  locate owner := owner.bind (modelWorld 0).locate
  separated := by
    intro left right location leftLive rightLive
    cases left with
    | none => cases leftLive
    | some left =>
      cases right with
      | none => cases rightLive
      | some right =>
        have same := (modelWorld 0).separated leftLive rightLive
        exact congrArg some same

private theorem nameChange : Renames (modelWorld 0) renamedWorld some :=
  ⟨fun _ _ same => Option.some.inj same, fun _ _ live => live⟩

theorem renaming_preserves_targets_and_membership :
    Targets renamedWorld (modelNative 0) original (some leftOwner) ∧
    Targets renamedWorld (modelNative 0) foreign (some rightOwner) ∧
    decide (some leftOwner = some rightOwner) = decide (leftOwner = rightOwner) ∧
    (modelNative 0).guard original aliasedReference = true ∧
    (modelNative 0).guard original foreign = false := by
  refine ⟨(model_target 0 original rfl).rename nameChange,
    (model_target 0 foreign rfl).rename nameChange, ?_, ?_, ?_⟩
  · exact rename_membership nameChange.1 leftOwner rightOwner
  · exact (guard_true_iff renamedWorld (modelNative 0)
      ((model_target 0 original rfl).rename nameChange)
      ((model_target 0 aliasedReference rfl).rename nameChange)).mpr rfl
  · exact (guard_false_iff renamedWorld (modelNative 0)
      ((model_target 0 original rfl).rename nameChange)
      ((model_target 0 foreign rfl).rename nameChange)).mpr (by decide)

theorem reused_location_does_not_validate_stale_reference :
    (modelWorld 0).locate leftOwner = some (0, 0) ∧
    (modelWorld 1).locate nextOwner = some (0, 0) ∧
    (modelNative 0).address original = (modelNative 1).address renewed ∧
    Targets (modelWorld 0) (modelNative 0) original leftOwner ∧
    Targets (modelWorld 1) (modelNative 1) renewed nextOwner ∧
    ¬ (modelNative 1).valid original ∧
    ¬ Targets (modelWorld 1) (modelNative 1) original leftOwner := by
  have invalid : ¬ (modelNative 1).valid original := by
    change (0 : Nat) ≠ 1
    decide
  exact ⟨rfl, rfl, rfl, model_target 0 original rfl,
    model_target 1 renewed rfl, invalid, fun target => invalid target.valid⟩

private def unitEq : core.cmp.Eq Unit :=
  { partialEqInst := { eq := fun _ _ => ok true } }

private def callbackModel
    (reply : Result (core.result.Result (kripke.Successor Unit Unit) Unit)) :
    kripke.Model Unit Unit Unit Unit where
  corecmpEqInst := unitEq
  initial _ _ := fail .panic
  successor _ _ _ := reply

private abbrev view : View Unit Unit Unit Unit 1#usize 1#usize :=
  ⟨(), carrier, Array.make 1#usize [0#usize], ⟨[()], by simp; scalar_tac⟩⟩

private abbrev word : Slice Std.Usize := ⟨[0#usize], by simp; scalar_tac⟩

private abbrev path : potentia.path.Path Unit 1#usize 1#usize 1#usize :=
  ⟨carrier, 0#usize, 0#usize, Array.make 1#usize [0#usize], 1#usize⟩

-- This forged logical path cannot pass the generated prefix read. No native
-- admission claim is made for it; foreign refusal must still dominate the read.
private abbrev poisonedPath : potentia.path.Path Unit 1#usize 1#usize 1#usize :=
  ⟨carrier, 0#usize, 0#usize, Array.make 1#usize [0#usize], 2#usize⟩

private theorem path_indices : potentia.path.Path.arrow_indices path = ok word := by
  unfold potentia.path.Path.arrow_indices
  rw [Array.index_SliceIndexRangeToUsizeSlice]
  simp [core.slice.index.SliceIndexRangeToUsizeSlice.index, Array.to_slice,
    word, Array.make]

private theorem poisoned_indices :
    potentia.path.Path.arrow_indices poisonedPath = fail .panic := by
  unfold potentia.path.Path.arrow_indices
  rw [Array.index_SliceIndexRangeToUsizeSlice]
  simp [core.slice.index.SliceIndexRangeToUsizeSlice.index, Array.to_slice,
    Array.make]

private theorem callback_failure :
    recheck_path (callbackModel (fail .panic)) unitEq view path = fail .panic := by
  unfold recheck_path
  rw [path_indices]
  simp only [bind_tc_ok]
  unfold kripke_quiver.ClosedView.recheck_actions
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_tc_ok]
  unfold kripke_quiver.ClosedView.recheck_actions_loop
  rw [loop.eq_1]
  simp [kripke_quiver.ClosedView.recheck_actions_loop.body,
    core.slice.iter.IteratorSliceIter.next, potentia.quiver.Quiv.incidences,
    potentia.quiver.Quiv.labels, potentia.quiver.Incidence.impl.source,
    Array.index_usize, callbackModel, word, Array.make]
  rfl

private theorem callback_divergence :
    recheck_path (callbackModel div) unitEq view path = div := by
  unfold recheck_path
  rw [path_indices]
  simp only [bind_tc_ok]
  unfold kripke_quiver.ClosedView.recheck_actions
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_tc_ok]
  unfold kripke_quiver.ClosedView.recheck_actions_loop
  rw [loop.eq_1]
  simp [kripke_quiver.ClosedView.recheck_actions_loop.body,
    core.slice.iter.IteratorSliceIter.next, potentia.quiver.Quiv.incidences,
    potentia.quiver.Quiv.labels, potentia.quiver.Incidence.impl.source,
    Array.index_usize, callbackModel, word, Array.make]
  rfl

theorem foreign_guard_precedes_poisoned_read :
    potentia.path.Path.arrow_indices poisonedPath = fail .panic ∧
    interpret_with_guard ((modelNative 0).guard foreign original)
      (callbackModel (fail .panic)) unitEq view poisonedPath = ok (.Err .wrongQuiver) := by
  refine ⟨poisoned_indices, ?_⟩
  exact interpret_foreign (modelWorld 0) (modelNative 0)
    (model_target 0 foreign rfl) (model_target 0 original rfl) (by decide)
    (callbackModel (fail .panic)) unitEq view poisonedPath

theorem foreign_guard_precedes_callback_failure :
    recheck_path (callbackModel (fail .panic)) unitEq view path = fail .panic ∧
    interpret_with_guard ((modelNative 0).guard foreign original)
      (callbackModel (fail .panic)) unitEq view path = ok (.Err .wrongQuiver) := by
  refine ⟨callback_failure, ?_⟩
  exact interpret_foreign (modelWorld 0) (modelNative 0)
    (model_target 0 foreign rfl) (model_target 0 original rfl) (by decide)
    (callbackModel (fail .panic)) unitEq view path

theorem same_owner_retains_outer_failure :
    interpret_with_guard ((modelNative 0).guard original aliasedReference)
      (callbackModel (fail .panic)) unitEq view path = fail .panic := by
  rw [(guard_true_iff (modelWorld 0) (modelNative 0)
    (model_target 0 original rfl) (model_target 0 aliasedReference rfl)).mpr rfl]
  exact callback_failure

theorem same_owner_retains_divergence :
    interpret_with_guard ((modelNative 0).guard original aliasedReference)
      (callbackModel div) unitEq view path = div := by
  rw [(guard_true_iff (modelWorld 0) (modelNative 0)
    (model_target 0 original rfl) (model_target 0 aliasedReference rfl)).mpr rfl]
  exact callback_divergence

end Minerva.Verification.KripkeQuiver.IdentityExamples

/-- info: 'Minerva.Verification.KripkeQuiver.IdentityExamples.distinct_events_accept' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.IdentityExamples.distinct_events_accept
/-- info: 'Minerva.Verification.KripkeQuiver.IdentityExamples.equal_payload_guard_impossible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.IdentityExamples.equal_payload_guard_impossible
/-- info: 'Minerva.Verification.KripkeQuiver.IdentityExamples.projected_fields_remain_foreign' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.IdentityExamples.projected_fields_remain_foreign
/-- info: 'Minerva.Verification.KripkeQuiver.IdentityExamples.frame_preserves_targets' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.IdentityExamples.frame_preserves_targets
/-- info: 'Minerva.Verification.KripkeQuiver.IdentityExamples.renaming_preserves_targets_and_membership' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.IdentityExamples.renaming_preserves_targets_and_membership
/-- info: 'Minerva.Verification.KripkeQuiver.IdentityExamples.reused_location_does_not_validate_stale_reference' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.IdentityExamples.reused_location_does_not_validate_stale_reference
/-- info: 'Minerva.Verification.KripkeQuiver.IdentityExamples.foreign_guard_precedes_poisoned_read' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.IdentityExamples.foreign_guard_precedes_poisoned_read
/-- info: 'Minerva.Verification.KripkeQuiver.IdentityExamples.foreign_guard_precedes_callback_failure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.IdentityExamples.foreign_guard_precedes_callback_failure
/-- info: 'Minerva.Verification.KripkeQuiver.IdentityExamples.same_owner_retains_outer_failure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.IdentityExamples.same_owner_retains_outer_failure
/-- info: 'Minerva.Verification.KripkeQuiver.IdentityExamples.same_owner_retains_divergence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.IdentityExamples.same_owner_retains_divergence
