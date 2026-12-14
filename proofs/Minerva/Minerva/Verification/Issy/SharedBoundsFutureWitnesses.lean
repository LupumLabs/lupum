import Minerva.Verification.Issy.SharedBoundsFutureCore

/-! Constructive paths of actual generated returns over the existing valid-carrier
LTS. Issuance and native authority remain outside this closed future policy. -/

namespace Minerva.Verification.Issy.SharedBoundsFutureWitnesses

open Aeneas Aeneas.Std issy_lifecycle bounds shared_bounds
open SharedBoundsFutureCore
open SharedBoundsGenerated (complete refusalReason selected acceptedOwner debit)

def actualEvent (source : State) (request : Request) : Event :=
  (request, complete source.val request)

def identityRequest (source : State) : Request :=
  ⟨.Left, source.val.left.pair.left, source.val.left.pair.right, 0#u32⟩

def fullRangeRequest (side : Side) : Request :=
  ⟨side, 0#u32, 4294967295#u32, 0#u32⟩

def AcceptedEvents (events : List Event) : Prop :=
  ∀ event ∈ events, event.2.invocation.decision = .Accepted

def FullRangeEvents (events : List Event) : Prop :=
  ∀ event ∈ events, event.1 = fullRangeRequest event.1.side ∧
    event.2.invocation.decision = .Accepted

def leftAdded (source : State) (desired : Bool) : Nat :=
  if left source = false ∧ desired = true then 1 else 0

def rightAdded (source : State) (desired : Bool) : Nat :=
  if right source = false ∧ desired = true then 1 else 0

def maskAdded (source : State) (p q : Bool) : Nat :=
  leftAdded source p + rightAdded source q

private theorem positive_credit (source : State) (positive : 0 < credits source) :
    source.val.allowance.remaining ≠ 0#u32 := by
  intro zero
  have h : credits source = 0 := by simp [credits, zero]
  omega

private theorem identity_admitted (source : State) (positive : 0 < credits source) :
    refusalReason source.val (identityRequest source) = none := by
  apply (SharedBoundsGenerated.reason_none_iff _ _).mpr
  simpa [identityRequest, selected, BoundsObservation.Valid] using
    And.intro source.property.1
      (And.intro (le_refl source.val.left.pair.left)
        (And.intro (le_refl source.val.left.pair.right) (positive_credit source positive)))

/-- Charged identity retains both exact interval carriers in the full actual return. -/
theorem identity_return (source : State) (positive : 0 < credits source) :
    SharedBounds.invoke source.val (identityRequest source) = .ok
      (⟨⟨identityRequest source, .Accepted, .Ok source.val.left.pair.left⟩,
        ⟨source.val.left, source.val.right, ⟨debit source.val.allowance.remaining⟩⟩⟩ : Reply) := by
  rw [SharedBoundsGenerated.accepted_complete _ _ (identity_admitted source positive)]
  rfl

theorem identity_call (source : State) (positive : 0 < credits source) :
    calls.step source (actualEvent source (identityRequest source))
      (afterCall source (identityRequest source)) ∧
    (afterCall source (identityRequest source)).val.left = source.val.left ∧
    (afterCall source (identityRequest source)).val.right = source.val.right ∧
    credits (afterCall source (identityRequest source)) = credits source - 1 ∧
    (actualEvent source (identityRequest source)).2.invocation.decision = .Accepted ∧
    (actualEvent source (identityRequest source)).2.invocation.canonical =
      .Ok source.val.left.pair.left := by
  refine ⟨actual_step source (identityRequest source), ?_⟩
  simp only [afterCall, actualEvent, complete, identity_admitted source positive]
  simp [acceptedOwner, identityRequest, selected, credits, SharedBoundsGenerated.debit_val]

/-- Every event in this labelled drain is an actual accepted identity call. -/
theorem drain_steps (count : Nat) (source : State) (enough : count ≤ credits source) :
    ∃ target events,
      calls.Path events source target ∧ events.length = count ∧
      target.val.left = source.val.left ∧ target.val.right = source.val.right ∧
      credits target = credits source - count ∧ AcceptedEvents events := by
  induction count generalizing source with
  | zero =>
    refine ⟨source, [], MinervaOrder.Spine.LTS.Path.nil source, ?_⟩
    simp [AcceptedEvents]
  | succ count ih =>
    have positive : 0 < credits source := by omega
    let next := afterCall source (identityRequest source)
    obtain ⟨actual, sameLeft, sameRight, balance, receipt, _⟩ := identity_call source positive
    have remaining : count ≤ credits next := by dsimp [next]; omega
    obtain ⟨target, events, path, length, finalLeft, finalRight, finalBalance, accepted⟩ :=
      ih next remaining
    refine ⟨target, actualEvent source (identityRequest source) :: events,
      MinervaOrder.Spine.LTS.Path.cons actual path, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using congrArg Nat.succ length
    · exact finalLeft.trans sameLeft
    · exact finalRight.trans sameRight
    · dsimp [next] at finalBalance
      omega
    · intro event member
      rcases List.mem_cons.mp member with head | tail
      · simpa [head] using receipt
      · exact accepted event tail

theorem drain_to (source : State) (goal : Nat) (bound : goal ≤ credits source) :
    ∃ target events,
      calls.Path events source target ∧ events.length = credits source - goal ∧
      target.val.left = source.val.left ∧ target.val.right = source.val.right ∧
      credits target = goal ∧ AcceptedEvents events := by
  obtain ⟨target, events, path, length, sameLeft, sameRight, balance, accepted⟩ :=
    drain_steps (credits source - goal) source (Nat.sub_le _ _)
  exact ⟨target, events, path, length, sameLeft, sameRight, by omega, accepted⟩

private theorem full_range_admitted (source : State) (side : Side)
    (positive : 0 < credits source) :
    refusalReason source.val (fullRangeRequest side) = none := by
  apply (SharedBoundsGenerated.reason_none_iff _ _).mpr
  refine ⟨?_, ?_, ?_, positive_credit source positive⟩
  · change (0#u32) ≤ 4294967295#u32
    decide
  · change (0 : Nat) ≤ (selected source.val (fullRangeRequest side)).pair.left.val
    exact Nat.zero_le _
  · change (selected source.val (fullRangeRequest side)).pair.right.val ≤ 4294967295
    have bounded : (selected source.val (fullRangeRequest side)).pair.right.val < 4294967296 :=
      (selected source.val (fullRangeRequest side)).pair.right.hBounds
    omega

theorem full_range_return (source : State) (side : Side) (positive : 0 < credits source) :
    SharedBounds.invoke source.val (fullRangeRequest side) = .ok
      (⟨⟨fullRangeRequest side, .Accepted,
          .Ok (selected source.val (fullRangeRequest side)).pair.left⟩,
        acceptedOwner source.val (fullRangeRequest side)⟩ : Reply) :=
  SharedBoundsGenerated.accepted_complete _ _ (full_range_admitted source side positive)

theorem full_range_call (source : State) (side : Side) (positive : 0 < credits source) :
    calls.step source (actualEvent source (fullRangeRequest side))
      (afterCall source (fullRangeRequest side)) ∧
    credits (afterCall source (fullRangeRequest side)) = credits source - 1 ∧
    (actualEvent source (fullRangeRequest side)).2.invocation.decision = .Accepted ∧
    (actualEvent source (fullRangeRequest side)).2.invocation.canonical =
      .Ok (selected source.val (fullRangeRequest side)).pair.left ∧
    match side with
    | .Left => left (afterCall source (fullRangeRequest side)) = true ∧
        (afterCall source (fullRangeRequest side)).val.right = source.val.right ∧
        right (afterCall source (fullRangeRequest side)) = right source
    | .Right => right (afterCall source (fullRangeRequest side)) = true ∧
        (afterCall source (fullRangeRequest side)).val.left = source.val.left ∧
        left (afterCall source (fullRangeRequest side)) = left source := by
  refine ⟨actual_step source (fullRangeRequest side), ?_⟩
  simp only [afterCall, actualEvent, complete, full_range_admitted source side positive]
  cases side <;>
    simp [acceptedOwner, fullRangeRequest, credits, SharedBoundsGenerated.debit_val,
      left, right, SharedBoundsGenerated.leftMembership,
      SharedBoundsGenerated.rightMembership, BoundsExpansion.Member]

theorem acquire_left (source : State) (desired : Bool)
    (extendsBit : left source = true → desired = true)
    (enough : leftAdded source desired ≤ credits source) :
    ∃ target events,
      calls.Path events source target ∧ events.length = leftAdded source desired ∧
      left target = desired ∧ target.val.right = source.val.right ∧
      right target = right source ∧
      credits target = credits source - leftAdded source desired ∧ FullRangeEvents events := by
  cases present : left source <;> cases desired
  · refine ⟨source, [], MinervaOrder.Spine.LTS.Path.nil source, ?_⟩
    simp [leftAdded, present, FullRangeEvents]
  · have positive : 0 < credits source := by
      have bound : 1 ≤ credits source := by simpa [leftAdded, present] using enough
      omega
    obtain ⟨actual, balance, receipt, _, gained, other, otherBit⟩ :=
      full_range_call source .Left positive
    refine ⟨afterCall source (fullRangeRequest .Left),
      [actualEvent source (fullRangeRequest .Left)],
      MinervaOrder.Spine.LTS.Path.cons actual (MinervaOrder.Spine.LTS.Path.nil _),
      ?_, gained, other, otherBit, ?_, ?_⟩
    · simp [leftAdded, present]
    · simpa [leftAdded, present] using balance
    · intro event member
      rcases List.mem_singleton.mp member with rfl
      exact ⟨rfl, receipt⟩
  · cases extendsBit present
  · refine ⟨source, [], MinervaOrder.Spine.LTS.Path.nil source, ?_⟩
    simp [leftAdded, present, FullRangeEvents]

theorem acquire_right (source : State) (desired : Bool)
    (extendsBit : right source = true → desired = true)
    (enough : rightAdded source desired ≤ credits source) :
    ∃ target events,
      calls.Path events source target ∧ events.length = rightAdded source desired ∧
      right target = desired ∧ target.val.left = source.val.left ∧
      left target = left source ∧
      credits target = credits source - rightAdded source desired ∧ FullRangeEvents events := by
  cases present : right source <;> cases desired
  · refine ⟨source, [], MinervaOrder.Spine.LTS.Path.nil source, ?_⟩
    simp [rightAdded, present, FullRangeEvents]
  · have positive : 0 < credits source := by
      have bound : 1 ≤ credits source := by simpa [rightAdded, present] using enough
      omega
    obtain ⟨actual, balance, receipt, _, gained, other, otherBit⟩ :=
      full_range_call source .Right positive
    refine ⟨afterCall source (fullRangeRequest .Right),
      [actualEvent source (fullRangeRequest .Right)],
      MinervaOrder.Spine.LTS.Path.cons actual (MinervaOrder.Spine.LTS.Path.nil _),
      ?_, gained, other, otherBit, ?_, ?_⟩
    · simp [rightAdded, present]
    · simpa [rightAdded, present] using balance
    · intro event member
      rcases List.mem_singleton.mp member with rfl
      exact ⟨rfl, receipt⟩
  · cases extendsBit present
  · refine ⟨source, [], MinervaOrder.Spine.LTS.Path.nil source, ?_⟩
    simp [rightAdded, present, FullRangeEvents]

theorem mask_added_le_two (source : State) (p q : Bool) : maskAdded source p q ≤ 2 := by
  unfold maskAdded leftAdded rightAdded
  split <;> split <;> decide

/-- At most two actual accepted full-range calls, threading the first returned owner. -/
theorem acquire_mask (source : State) (p q : Bool)
    (leftExtends : left source = true → p = true)
    (rightExtends : right source = true → q = true)
    (enough : maskAdded source p q ≤ credits source) :
    ∃ target events,
      calls.Path events source target ∧ events.length = maskAdded source p q ∧
      events.length ≤ 2 ∧ left target = p ∧ right target = q ∧
      credits target = credits source - maskAdded source p q ∧ FullRangeEvents events := by
  have firstEnough : leftAdded source p ≤ credits source := by
    unfold maskAdded at enough
    omega
  obtain ⟨middle, firstEvents, firstPath, firstLength, firstBit, _, unchangedRight,
    firstBalance, firstReceipts⟩ := acquire_left source p leftExtends firstEnough
  have rightCost : rightAdded middle q = rightAdded source q := by
    simp [rightAdded, unchangedRight]
  have secondExtends : right middle = true → q = true := by
    intro present
    exact rightExtends (unchangedRight.symm.trans present)
  have secondEnough : rightAdded middle q ≤ credits middle := by
    rw [rightCost, firstBalance]
    unfold maskAdded at enough
    omega
  obtain ⟨target, secondEvents, secondPath, secondLength, finalBit, _, unchangedLeft,
    secondBalance, secondReceipts⟩ := acquire_right middle q secondExtends secondEnough
  have totalLength : (firstEvents ++ secondEvents).length = maskAdded source p q := by
    simp [List.length_append, firstLength, secondLength, rightCost, maskAdded]
  refine ⟨target, firstEvents ++ secondEvents, firstPath.append secondPath, totalLength,
    ?_, unchangedLeft.trans firstBit, finalBit, ?_, ?_⟩
  · rw [totalLength]
    exact mask_added_le_two source p q
  · rw [secondBalance, rightCost, firstBalance]
    unfold maskAdded
    omega
  · intro event member
    rcases List.mem_append.mp member with first | second
    · exact firstReceipts event first
    · exact secondReceipts event second

end Minerva.Verification.Issy.SharedBoundsFutureWitnesses
/-- info: 'Minerva.Verification.Issy.SharedBoundsFutureWitnesses.identity_return' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFutureWitnesses.identity_return

/-- info: 'Minerva.Verification.Issy.SharedBoundsFutureWitnesses.identity_call' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFutureWitnesses.identity_call

/-- info: 'Minerva.Verification.Issy.SharedBoundsFutureWitnesses.drain_steps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFutureWitnesses.drain_steps

/-- info: 'Minerva.Verification.Issy.SharedBoundsFutureWitnesses.drain_to' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFutureWitnesses.drain_to

/-- info: 'Minerva.Verification.Issy.SharedBoundsFutureWitnesses.full_range_return' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFutureWitnesses.full_range_return

/-- info: 'Minerva.Verification.Issy.SharedBoundsFutureWitnesses.full_range_call' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFutureWitnesses.full_range_call

/-- info: 'Minerva.Verification.Issy.SharedBoundsFutureWitnesses.acquire_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFutureWitnesses.acquire_left

/-- info: 'Minerva.Verification.Issy.SharedBoundsFutureWitnesses.acquire_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFutureWitnesses.acquire_right

/-- info: 'Minerva.Verification.Issy.SharedBoundsFutureWitnesses.mask_added_le_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFutureWitnesses.mask_added_le_two

/-- info: 'Minerva.Verification.Issy.SharedBoundsFutureWitnesses.acquire_mask' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFutureWitnesses.acquire_mask
