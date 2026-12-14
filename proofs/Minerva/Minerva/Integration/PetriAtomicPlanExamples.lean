import Minerva.Integration.PetriAtomicPlan

/-! Layout order, weighted leader copies and absent leaders. -/

namespace Minerva.Integration.PetriAtomicGather.PlanExamples

open MinervaOrder.PetriNet

private def weighted : Net (Fin 3) Unit where
  pre p _ := if p = 1 then 2 else if p = 2 then 1 else 0
  post _ _ := 0
  initial _ := 2

theorem skips_zero_and_keeps_leader_multiplicity :
    (Plan.compile (Equiv.refl (Fin 3)) weighted ()).map
      (fun plan => (plan.leader, plan.followers)) = some (1, [1, 2]) := by
  decide

theorem reordered_layout_changes_leader_not_demand :
    (Plan.compile (Equiv.swap (0 : Fin 3) 2) weighted ()).map
      (fun plan => (plan.leader, plan.followers)) = some (2, [1, 1]) ∧
    (participants (Equiv.refl (Fin 3)) weighted ()).Perm
      (participants (Equiv.swap (0 : Fin 3) 2) weighted ()) := by
  exact ⟨by decide, participants_perm _ _ _ _⟩

private def single : Net (Fin 1) Unit := ⟨fun _ _ => 1, fun _ _ => 1, fun _ => 1⟩

theorem single_input_has_no_followers :
    (Plan.compile (Equiv.refl (Fin 1)) single ()).map
      (fun plan => (plan.leader, plan.followers)) = some (0, []) := by
  decide

private def empty (width : ℕ) : Net (Fin width) Unit :=
  ⟨fun _ _ => 0, fun _ _ => 1, fun _ => 0⟩

theorem outputs_do_not_create_a_leader :
    Plan.compile (Equiv.refl (Fin 3)) (empty 3) () = none :=
  (Plan.compile_eq_none_iff _ _ _).mpr (fun _ => rfl)

theorem zero_width_has_no_plan :
    Plan.compile (Equiv.refl (Fin 0)) (empty 0) () = none :=
  (Plan.compile_eq_none_iff _ _ _).mpr (fun p => Fin.elim0 p)

end Minerva.Integration.PetriAtomicGather.PlanExamples

/-- info: 'Minerva.Integration.PetriAtomicGather.PlanExamples.skips_zero_and_keeps_leader_multiplicity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriAtomicGather.PlanExamples.skips_zero_and_keeps_leader_multiplicity

/-- info: 'Minerva.Integration.PetriAtomicGather.PlanExamples.reordered_layout_changes_leader_not_demand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriAtomicGather.PlanExamples.reordered_layout_changes_leader_not_demand

/-- info: 'Minerva.Integration.PetriAtomicGather.PlanExamples.single_input_has_no_followers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriAtomicGather.PlanExamples.single_input_has_no_followers

/-- info: 'Minerva.Integration.PetriAtomicGather.PlanExamples.outputs_do_not_create_a_leader' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriAtomicGather.PlanExamples.outputs_do_not_create_a_leader

/-- info: 'Minerva.Integration.PetriAtomicGather.PlanExamples.zero_width_has_no_plan' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriAtomicGather.PlanExamples.zero_width_has_no_plan
