import Minerva.Verification.Issy.SharedBoundsGenerated
import Minerva.Verification.Issy.SharedBoundsFrameInterface
import MinervaOrder.IntuitionisticSpine
import MinervaOrder.IntuitionisticTransport

/-! Valid generated carriers and futures of actual complete invocation returns.
Issuance is excluded from the transition policy. Native authority is not a Lean value. -/

namespace Minerva.Verification.Issy.SharedBoundsFutureCore

open Aeneas Aeneas.Std issy_lifecycle bounds shared_bounds

abbrev State := { owner : SharedBounds // SharedBoundsGenerated.Valid owner }
abbrev Event := Request × Reply

def calls : MinervaOrder.Spine.LTS State Event where
  step source event target :=
    SharedBounds.invoke source.val event.1 = .ok event.2 ∧ target.val = event.2.owner

def afterCall (source : State) (request : Request) : State :=
  ⟨(SharedBoundsGenerated.complete source.val request).owner, SharedBoundsGenerated.complete_valid _ source.property request⟩

theorem actual_step (source : State) (request : Request) :
    calls.step source (request, SharedBoundsGenerated.complete source.val request) (afterCall source request) :=
  ⟨SharedBoundsGenerated.invoke_complete _ _, rfl⟩

theorem actual_reach (source : State) (request : Request) :
    calls.Reach source (afterCall source request) :=
  MinervaOrder.Spine.LTS.Reach.single (actual_step source request)

def credits (source : State) : Nat := source.val.allowance.remaining.val
def left (source : State) : Bool := SharedBoundsGenerated.leftMembership source.val
def right (source : State) : Bool := SharedBoundsGenerated.rightMembership source.val
def missing (source : State) : Nat :=
  (if left source = false then 1 else 0) + (if right source = false then 1 else 0)

def classWorld : HistoricalClass → SharedBoundsFrame.World
  | .Z0 => SharedBoundsFrame.Z0 | .Z1 => SharedBoundsFrame.Z1 | .Z2 => SharedBoundsFrame.Z2
  | .L0 => SharedBoundsFrame.L0 | .L1 => SharedBoundsFrame.L1 | .R0 => SharedBoundsFrame.R0 | .R1 => SharedBoundsFrame.R1 | .B => SharedBoundsFrame.B

def classify (source : State) : SharedBoundsFrame.World := classWorld (SharedBoundsGenerated.historicalClass source.val)

theorem classify_profile (source : State) :
    SharedBoundsFrame.d5P (classify source) = left source ∧
    SharedBoundsFrame.d5Q (classify source) = right source ∧
    SharedBoundsFrame.d5Residual (classify source) = min (credits source) (missing source) := by
  have zero : source.val.allowance.remaining = 0#u32 ↔ credits source = 0 := by
    constructor
    · intro h; simp [credits, h]
    · intro h; apply UScalar.eq_of_val_eq; simpa [credits] using h
  have one : source.val.allowance.remaining = 1#u32 ↔ credits source = 1 := by
    constructor
    · intro h; simp [credits, h]
    · intro h; apply UScalar.eq_of_val_eq; simpa [credits] using h
  cases hp : left source <;> cases hq : right source <;>
    by_cases hz : credits source = 0 <;> by_cases ho : credits source = 1
  all_goals simp only [left, right] at hp hq
  all_goals
    simp [classify, SharedBoundsGenerated.historicalClass, SharedBoundsGenerated.classify, left, right, hp, hq,
      zero, one, hz, ho, classWorld, SharedBoundsFrame.Z0, SharedBoundsFrame.Z1, SharedBoundsFrame.Z2, SharedBoundsFrame.L0, SharedBoundsFrame.L1, SharedBoundsFrame.R0, SharedBoundsFrame.R1, SharedBoundsFrame.B,
      SharedBoundsFrame.d5P, SharedBoundsFrame.d5Q, SharedBoundsFrame.d5Residual, Intuit.Model.value, SharedBoundsFrame.observerModel,
      SharedBoundsFrame.observerFrame, missing]
  all_goals omega

theorem complete_membership (owner : SharedBounds) (request : Request) :
    (BoundsExpansion.Member owner.left (5#u32) →
      BoundsExpansion.Member (SharedBoundsGenerated.complete owner request).owner.left (5#u32)) ∧
    (BoundsExpansion.Member owner.right (9#u32) →
      BoundsExpansion.Member (SharedBoundsGenerated.complete owner request).owner.right (9#u32)) := by
  cases reason : SharedBoundsGenerated.refusalReason owner request with
  | some refusal => simp [SharedBoundsGenerated.complete, reason]
  | none =>
    obtain ⟨_, lo, hi, _⟩ := (SharedBoundsGenerated.reason_none_iff owner request).mp reason
    cases hs : request.side
    · simp only [SharedBoundsGenerated.selected, hs] at lo hi
      constructor
      · intro member
        simpa [SharedBoundsGenerated.complete, reason, SharedBoundsGenerated.acceptedOwner, hs, BoundsExpansion.Member] using
          And.intro (le_trans lo member.1) (le_trans member.2 hi)
      · simp [SharedBoundsGenerated.complete, reason, SharedBoundsGenerated.acceptedOwner, hs]
    · simp only [SharedBoundsGenerated.selected, hs] at lo hi
      constructor
      · simp [SharedBoundsGenerated.complete, reason, SharedBoundsGenerated.acceptedOwner, hs]
      · intro member
        simpa [SharedBoundsGenerated.complete, reason, SharedBoundsGenerated.acceptedOwner, hs, BoundsExpansion.Member] using
          And.intro (le_trans lo member.1) (le_trans member.2 hi)

theorem step_membership (source target : State) (event : Event)
    (actual : calls.step source event target) :
    (left source = true → left target = true) ∧
    (right source = true → right target = true) := by
  have endpoint := actual.2.trans (congrArg Reply.owner
    (SharedBoundsGenerated.returned_exact _ _ _ actual.1))
  have preserved := complete_membership source.val event.1
  simpa [left, right, SharedBoundsGenerated.leftMembership, SharedBoundsGenerated.rightMembership, endpoint] using preserved

theorem reach_membership (source target : State) (reachable : calls.Reach source target) :
    (left source = true → left target = true) ∧
    (right source = true → right target = true) := by
  induction reachable using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨id, id⟩
  | head move _ ih =>
    obtain ⟨event, actual⟩ := move
    have step := step_membership _ _ event actual
    exact ⟨fun h => ih.1 (step.1 h), fun h => ih.2 (step.2 h)⟩

abbrev World := MinervaOrder.Intuitionistic.SpineFrame.World calls

def atoms (atom : Fin 2) (source : State) : Prop :=
  if atom = 0 then left source = true else right source = true

theorem atoms_persistent (atom : Fin 2) : calls.Persistent (atoms atom) := by
  intro source target reachable
  have preserved := reach_membership source target reachable
  by_cases hp : atom = 0
  · simpa [atoms, hp] using preserved.1
  · simpa [atoms, hp] using preserved.2

def actualModel := MinervaOrder.Intuitionistic.SpineFrame.model calls atoms atoms_persistent

end Minerva.Verification.Issy.SharedBoundsFutureCore

/-- info: 'Minerva.Verification.Issy.SharedBoundsFutureCore.actual_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFutureCore.actual_step

/-- info: 'Minerva.Verification.Issy.SharedBoundsFutureCore.actual_reach' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFutureCore.actual_reach

/-- info: 'Minerva.Verification.Issy.SharedBoundsFutureCore.classify_profile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFutureCore.classify_profile

/-- info: 'Minerva.Verification.Issy.SharedBoundsFutureCore.complete_membership' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFutureCore.complete_membership

/-- info: 'Minerva.Verification.Issy.SharedBoundsFutureCore.step_membership' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFutureCore.step_membership

/-- info: 'Minerva.Verification.Issy.SharedBoundsFutureCore.reach_membership' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFutureCore.reach_membership

/-- info: 'Minerva.Verification.Issy.SharedBoundsFutureCore.atoms_persistent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFutureCore.atoms_persistent
