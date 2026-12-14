import Minerva.Integration.PetriAtomicGather

/-!
# Participant identity regressions

The first example isolates the shared-channel defect in Definition 6.1 of
Gorrieri and Versari's 2010 version. Gorrieri's amended representability paper
uses place/transition channels. These are kernel examples, not a formalization
of either paper's full operational semantics or representability theorem.
-/

namespace Minerva.Integration.PetriAtomicGather.Examples

open Minerva.Process.Atomic MinervaOrder.PetriNet

inductive Place | p | q | r deriving DecidableEq
open Place

def marking : Place → ℕ
  | q => 2
  | _ => 1

def loop : Net Place Unit := ⟨fun _ _ => 1, fun _ _ => 1, marking⟩

def plan : Plan loop () where
  leader := p
  followers := [q, r]
  demand place := by cases place <;> decide

theorem shared_channel_accepts_wrong_place :
    Gather (fun _ : Place => ()) [(), ()] [q, q] :=
  .take q (.take q .done)

theorem place_channels_reject_wrong_place :
    ¬Gather (channel ()) (plan.followers.map (channel ())) [q, q] := by
  intro gathered
  have counts := ((plan.matches [q, q]).mp gathered).count_eq r
  simp [plan] at counts

theorem follower_order_irrelevant :
    Gather (channel ()) (plan.followers.map (channel ())) [r, q] :=
  (plan.matches [r, q]).mpr (List.Perm.swap _ _ [])

theorem wrong_participants_available :
    ∀ place, [p, q, q].count place ≤ marking place := by
  intro place
  cases place <;> decide

theorem original_firing_unchanged (enabled : Enabled loop marking ()) :
    fire loop marking () enabled = marking := by
  funext place
  cases place <;> rfl

theorem wrong_participants_change_marking :
    (fun place => marking place - [p, q, q].count place + loop.post place ()) ≠ marking := by
  intro equal
  have atQ := congrFun equal q
  exact (by decide : (1 : ℕ) ≠ 2) atQ

def weighted : Net Bool Unit := ⟨fun _ _ => 2, fun _ _ => 0, fun _ => 2⟩

def weightedPlan : Plan weighted () where
  leader := false
  followers := [false, true, true]
  demand place := by cases place <;> decide

theorem repeated_leader_place_required :
    ¬Gather (channel ()) (weightedPlan.followers.map (channel ())) [true, true] := by
  intro gathered
  have counts := ((weightedPlan.matches [true, true]).mp gathered).count_eq false
  simp [weightedPlan] at counts

/-- Returned self-loop tokens cannot fund their own reservation. -/
theorem outputs_do_not_supply_missing_input :
    ¬Nonempty (Selection plan (fun _ => 0)) := by
  rintro ⟨selection⟩
  have shortage := selection.enabled p
  exact Nat.not_succ_le_zero 0 shortage

end Minerva.Integration.PetriAtomicGather.Examples

/-- info: 'Minerva.Integration.PetriAtomicGather.Examples.shared_channel_accepts_wrong_place' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Integration.PetriAtomicGather.Examples.shared_channel_accepts_wrong_place

/-- info: 'Minerva.Integration.PetriAtomicGather.Examples.place_channels_reject_wrong_place' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriAtomicGather.Examples.place_channels_reject_wrong_place

/-- info: 'Minerva.Integration.PetriAtomicGather.Examples.follower_order_irrelevant' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriAtomicGather.Examples.follower_order_irrelevant

/-- info: 'Minerva.Integration.PetriAtomicGather.Examples.wrong_participants_available' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriAtomicGather.Examples.wrong_participants_available

/-- info: 'Minerva.Integration.PetriAtomicGather.Examples.original_firing_unchanged' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriAtomicGather.Examples.original_firing_unchanged

/-- info: 'Minerva.Integration.PetriAtomicGather.Examples.wrong_participants_change_marking' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriAtomicGather.Examples.wrong_participants_change_marking

/-- info: 'Minerva.Integration.PetriAtomicGather.Examples.repeated_leader_place_required' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriAtomicGather.Examples.repeated_leader_place_required

/-- info: 'Minerva.Integration.PetriAtomicGather.Examples.outputs_do_not_supply_missing_input' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriAtomicGather.Examples.outputs_do_not_supply_missing_input
