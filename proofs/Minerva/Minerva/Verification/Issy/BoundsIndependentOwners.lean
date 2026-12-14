import Minerva.Verification.Issy.BoundsExpansionIntuit

/-!
Interchange for two coordinates updated by the actual generated expansion caller.
Native independence requires distinct retained mutable borrows, fixed requests and
policies, and no shared mutable observer storage. Equal resource values are allowed.
The product models expansion calls while both endpoints remain live; raw replacement,
retirement, external authority and native-to-generated adequacy are not established.
-/

namespace Minerva.Verification.Issy.BoundsIndependentOwners

open Aeneas Aeneas.Std issy_lifecycle bounds release.borrowed

abbrev Owners := Borrowed Bounds Unit × Borrowed Bounds Unit
abbrev Request := U32 × U32 × Bool
abbrev ReturnedPair := BoundsObservation.Returned Unit × BoundsObservation.Returned Unit
abbrev Event := Sum BoundsExpansionIntuit.Label BoundsExpansionIntuit.Label
abbrev Atom := Sum U32 U32

/-- Both computations retain complete actual returns in owner order. -/
def leftFirst (owners : Owners) (left right : Request) : Result ReturnedPair := do
  let a ← expand_observe owners.1 left.1 left.2.1 left.2.2
  let b ← expand_observe owners.2 right.1 right.2.1 right.2.2
  .ok (a, b)

def rightFirst (owners : Owners) (left right : Request) : Result ReturnedPair := do
  let b ← expand_observe owners.2 right.1 right.2.1 right.2.2
  let a ← expand_observe owners.1 left.1 left.2.1 left.2.2
  .ok (a, b)

/-- Inner acceptance and refusal records, returned owners and back functions all agree. -/
theorem interchange (owners : Owners) (left right : Request) :
    leftFirst owners left right = rightFirst owners left right := by
  obtain ⟨a, actualA⟩ := BoundsExpansion.normal_total owners.1 left.1 left.2.1 left.2.2
  obtain ⟨b, actualB⟩ := BoundsExpansion.normal_total owners.2 right.1 right.2.1 right.2.2
  simp only [leftFirst, rightFirst, actualA, actualB, bind_tc_ok]

def returnedOwners (returned : ReturnedPair) : Owners :=
  (returned.1.2.1, returned.2.2.1)

/-- Labels keep the request and complete return; the other coordinate is unchanged. -/
def calls : MinervaOrder.Spine.LTS Owners Event :=
  ⟨fun source event target => match event with
    | .inl occurrence => BoundsExpansionIntuit.calls.step source.1 occurrence target.1 ∧
        target.2 = source.2
    | .inr occurrence => BoundsExpansionIntuit.calls.step source.2 occurrence target.2 ∧
        target.1 = source.1⟩

theorem left_step_iff (source target : Owners) (event : BoundsExpansionIntuit.Label) :
    calls.step source (.inl event) target ↔
      BoundsExpansionIntuit.calls.step source.1 event target.1 ∧ target.2 = source.2 := Iff.rfl

theorem right_step_iff (source target : Owners) (event : BoundsExpansionIntuit.Label) :
    calls.step source (.inr event) target ↔
      BoundsExpansionIntuit.calls.step source.2 event target.2 ∧ target.1 = source.1 := Iff.rfl

/-- Chronological words differ by one tagged exchange, without losing either return. -/
theorem independent_paths (owners : Owners) (left right : Request)
    (a b : BoundsObservation.Returned Unit)
    (actualA : expand_observe owners.1 left.1 left.2.1 left.2.2 = .ok a)
    (actualB : expand_observe owners.2 right.1 right.2.1 right.2.2 = .ok b) :
    calls.Path [.inl (left, a), .inr (right, b)] owners (returnedOwners (a, b)) ∧
      calls.Path [.inr (right, b), .inl (left, a)] owners (returnedOwners (a, b)) := by
  have stepA := BoundsExpansionIntuit.step_of_return _ _ _ _ _ actualA
  have stepB := BoundsExpansionIntuit.step_of_return _ _ _ _ _ actualB
  exact ⟨.cons (show calls.step owners (.inl (left, a)) (a.2.1, owners.2) from
      ⟨stepA, rfl⟩)
      (.cons (show calls.step (a.2.1, owners.2) (.inr (right, b)) (a.2.1, b.2.1) from
        ⟨stepB, rfl⟩) (.nil _)),
    .cons (show calls.step owners (.inr (right, b)) (owners.1, b.2.1) from
      ⟨stepB, rfl⟩)
      (.cons (show calls.step (owners.1, b.2.1) (.inl (left, a)) (a.2.1, b.2.1) from
        ⟨stepA, rfl⟩) (.nil _))⟩

/-- Projection preserves every tagged occurrence, including semantic refusal stutters. -/
theorem path_components {events : List Event} {source target : Owners}
    (path : calls.Path events source target) :
    BoundsExpansionIntuit.calls.Path
      (events.filterMap fun | .inl event => some event | .inr _ => none) source.1 target.1 ∧
    BoundsExpansionIntuit.calls.Path
      (events.filterMap fun | .inl _ => none | .inr event => some event) source.2 target.2 := by
  induction path with
  | nil _ => exact ⟨.nil _, .nil _⟩
  | @cons event start middle finish rest step _ retained =>
    cases event with
    | inl event =>
      change BoundsExpansionIntuit.calls.step start.1 event middle.1 ∧ middle.2 = start.2 at step
      exact ⟨.cons step.1 retained.1, by simpa only [List.filterMap_cons, step.2] using retained.2⟩
    | inr event =>
      change BoundsExpansionIntuit.calls.step start.2 event middle.2 ∧ middle.1 = start.1 at step
      exact ⟨by simpa only [List.filterMap_cons, step.2] using retained.1, .cons step.1 retained.2⟩

private theorem lift_left {source target : Borrowed Bounds Unit}
    (reachable : BoundsExpansionIntuit.calls.Reach source target) (other : Borrowed Bounds Unit) :
    calls.Reach (source, other) (target, other) := by
  induction reachable with
  | refl => exact .refl calls _
  | tail _ move retained =>
    obtain ⟨event, step⟩ := move
    exact MinervaOrder.Spine.LTS.Reach.tail retained
      (show calls.step _ (.inl event) _ from ⟨step, rfl⟩)

private theorem lift_right {source target : Borrowed Bounds Unit}
    (reachable : BoundsExpansionIntuit.calls.Reach source target) (other : Borrowed Bounds Unit) :
    calls.Reach (other, source) (other, target) := by
  induction reachable with
  | refl => exact .refl calls _
  | tail _ move retained =>
    obtain ⟨event, step⟩ := move
    exact MinervaOrder.Spine.LTS.Reach.tail retained
      (show calls.step _ (.inr event) _ from ⟨step, rfl⟩)

/-- Every pair of component futures is realizable; no synchronization premise is added. -/
theorem reach_iff_components (source target : Owners) :
    calls.Reach source target ↔ BoundsExpansionIntuit.calls.Reach source.1 target.1 ∧
      BoundsExpansionIntuit.calls.Reach source.2 target.2 := by
  constructor
  · intro reachable
    obtain ⟨events, path⟩ := (MinervaOrder.Spine.LTS.reach_iff_path calls).mp reachable
    have projected := path_components path
    exact ⟨projected.1.reach, projected.2.reach⟩
  · rintro ⟨left, right⟩
    exact (lift_left left source.2).trans (lift_right right target.1)

def Member (atom : Atom) (owners : Owners) : Prop := match atom with
  | .inl index => BoundsExpansion.Member owners.1.resource index
  | .inr index => BoundsExpansion.Member owners.2.resource index

theorem member_persistent (atom : Atom) : calls.Persistent (Member atom) := by
  intro source target reachable issued
  have components := (reach_iff_components source target).mp reachable
  cases atom with
  | inl index => exact BoundsExpansionIntuit.member_persistent index components.1 issued
  | inr index => exact BoundsExpansionIntuit.member_persistent index components.2 issued

def model : MinervaOrder.Intuitionistic.Model
    (MinervaOrder.Intuitionistic.SpineFrame.World calls) Atom :=
  MinervaOrder.Intuitionistic.SpineFrame.model calls Member member_persistent

theorem atom_iff (owners : Owners) (atom : Atom) :
    model.Forces ⟨owners⟩ (.atom atom) ↔ Member atom owners :=
  MinervaOrder.Intuitionistic.SpineFrame.atom_iff calls Member member_persistent owners atom

/-- Evidence equality is attached to both actual executions, including all back functions. -/
theorem returned_equal (owners : Owners) (left right : Request) (first second : ReturnedPair)
    (actualFirst : leftFirst owners left right = .ok first)
    (actualSecond : rightFirst owners left right = .ok second) : first = second :=
  Result.ok.inj (actualFirst.symm.trans ((interchange owners left right).trans actualSecond))

/-- Compare actual final states and all future formula forcing, not a selected bitmap. -/
theorem observable_futures (owners : Owners) (left right : Request)
    (first second : ReturnedPair)
    (actualFirst : leftFirst owners left right = .ok first)
    (actualSecond : rightFirst owners left right = .ok second) :
    returnedOwners first = returnedOwners second ∧
      (∀ future, calls.Reach (returnedOwners first) future ↔
        calls.Reach (returnedOwners second) future) ∧
      (∀ formula : MinervaOrder.Intuitionistic.Formula Atom,
        model.Forces ⟨returnedOwners first⟩ formula ↔
          model.Forces ⟨returnedOwners second⟩ formula) := by
  have same := returned_equal owners left right first second actualFirst actualSecond
  subst second
  exact ⟨rfl, fun _ => Iff.rfl, fun _ => Iff.rfl⟩

end Minerva.Verification.Issy.BoundsIndependentOwners

/-- info: 'Minerva.Verification.Issy.BoundsIndependentOwners.Owners' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsIndependentOwners.Owners

/-- info: 'Minerva.Verification.Issy.BoundsIndependentOwners.Request' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsIndependentOwners.Request

/-- info: 'Minerva.Verification.Issy.BoundsIndependentOwners.ReturnedPair' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsIndependentOwners.ReturnedPair

/-- info: 'Minerva.Verification.Issy.BoundsIndependentOwners.Event' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsIndependentOwners.Event

/-- info: 'Minerva.Verification.Issy.BoundsIndependentOwners.Atom' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsIndependentOwners.Atom

/-- info: 'Minerva.Verification.Issy.BoundsIndependentOwners.leftFirst' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsIndependentOwners.leftFirst

/-- info: 'Minerva.Verification.Issy.BoundsIndependentOwners.rightFirst' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsIndependentOwners.rightFirst

/-- info: 'Minerva.Verification.Issy.BoundsIndependentOwners.interchange' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsIndependentOwners.interchange

/-- info: 'Minerva.Verification.Issy.BoundsIndependentOwners.returnedOwners' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsIndependentOwners.returnedOwners

/-- info: 'Minerva.Verification.Issy.BoundsIndependentOwners.calls' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsIndependentOwners.calls

/-- info: 'Minerva.Verification.Issy.BoundsIndependentOwners.left_step_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsIndependentOwners.left_step_iff

/-- info: 'Minerva.Verification.Issy.BoundsIndependentOwners.right_step_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsIndependentOwners.right_step_iff

/-- info: 'Minerva.Verification.Issy.BoundsIndependentOwners.independent_paths' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsIndependentOwners.independent_paths

/-- info: 'Minerva.Verification.Issy.BoundsIndependentOwners.path_components' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsIndependentOwners.path_components

/-- info: 'Minerva.Verification.Issy.BoundsIndependentOwners.reach_iff_components' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsIndependentOwners.reach_iff_components

/-- info: 'Minerva.Verification.Issy.BoundsIndependentOwners.Member' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsIndependentOwners.Member

/-- info: 'Minerva.Verification.Issy.BoundsIndependentOwners.member_persistent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsIndependentOwners.member_persistent

/-- info: 'Minerva.Verification.Issy.BoundsIndependentOwners.model' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsIndependentOwners.model

/-- info: 'Minerva.Verification.Issy.BoundsIndependentOwners.atom_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsIndependentOwners.atom_iff

/-- info: 'Minerva.Verification.Issy.BoundsIndependentOwners.returned_equal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsIndependentOwners.returned_equal

/-- info: 'Minerva.Verification.Issy.BoundsIndependentOwners.observable_futures' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsIndependentOwners.observable_futures
