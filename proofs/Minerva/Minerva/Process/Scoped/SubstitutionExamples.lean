import Minerva.Process.Scoped.SubstitutionOffers
import Minerva.Process.Scoped.Examples

namespace Minerva.Process.Scoped.SubstitutionExamples

open Examples

private def collapse : Fin 2 → Fin 1 := fun _ => 0

theorem restriction_avoids_capture :
    (Process.restrict fresh (.output ⟨0⟩ 1 0 .zero) : Process 2).substitute collapse =
      (.restrict fresh (.output ⟨0⟩ 1 0 .zero) : Process 1) := rfl

theorem input_avoids_capture :
    (Process.input ⟨0⟩ 0 (.output ⟨0⟩ 0 1 .zero) : Process 1).substitute Fin.succ =
      (.input ⟨0⟩ 1 (.output ⟨0⟩ 0 2 .zero) : Process 2) := rfl

private def pair : Process 2 :=
  .parallel (.output ⟨0⟩ 0 1 .zero) (.input ⟨0⟩ 1 .zero)

/-- Collapsing names changes behavior unless the original environment already agrees. -/
theorem aliasing_can_enable_communication :
    (expose pair outer).readiness = .blocked ∧
      (expose (pair.substitute collapse) listener).readiness = .enabled := by decide

theorem aliased_representation_bisimilar :
    MinervaOrder.Spine.Bisimilar system system
      (expose pair (listener ∘ collapse)) (expose (pair.substitute collapse) listener) :=
  expose_substitution_bisimilar pair collapse listener

private def captures : Environment 2 := Fin.cases channel (Fin.cases sent Fin.elim0)
private def receiverSlots : Fin 2 → Fin 2 := Fin.cases 1 (Fin.cases 0 Fin.elim0)

/-- The target capture table contains the extruded name in a different slot. -/
theorem extruded_receiver_bisimilar :
    MinervaOrder.Spine.Bisimilar system system
      (expose receiver (listener.extend sent))
      (expose (receiver.substitute receiverSlots) captures) := by
  have same : captures ∘ receiverSlots = listener.extend sent := by
    funext i
    fin_cases i <;> rfl
  simpa only [same] using expose_substitution_bisimilar receiver receiverSlots captures

theorem discharge_known_payload :
    MinervaOrder.Spine.Bisimilar system system
      (expose (Process.output ⟨0⟩ 0 1 .zero : Process 2) (listener.extend channel))
      (expose (Process.output ⟨0⟩ 0 0 .zero : Process 1) listener) :=
  instantiate_bisimilar (.output ⟨0⟩ 0 1 .zero) 0 listener

private def receiving : Process 2 :=
  .parallel (.output ⟨0⟩ 0 1 .zero) (.input ⟨0⟩ 0 (.output ⟨1⟩ 0 1 .zero))
private def sourceDelivered : State :=
  .pending (.output ⟨1⟩ (0 : Fin 3) 1 .zero (captures.extend sent))
private def targetDelivered : State :=
  .pending (.output ⟨1⟩ (0 : Fin 3) 2 .zero (outer.extend sent))

theorem reindexed_input_delivers_exact_payload :
    Step (expose receiving captures) (.communicate ⟨0⟩ ⟨0⟩) sourceDelivered ∧
    Step (expose (receiving.substitute receiverSlots) outer) (.communicate ⟨0⟩ ⟨0⟩)
      targetDelivered ∧
    State.Corresponds sourceDelivered targetDelivered ∧
    (captures.extend sent) (0 : Fin 3) = sent ∧
    (outer.extend sent) (0 : Fin 3) = sent ∧
    (captures.extend sent) (1 : Fin 3) = channel ∧
    (outer.extend sent) (2 : Fin 3) = channel := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert Step.communicate ⟨0⟩ ⟨0⟩ (0 : Fin 2) 1 0 .zero
      (.output ⟨1⟩ 0 1 .zero) captures captures ⟨0, 0⟩ rfl using 1
    all_goals simp [receiving, expose, sourceDelivered, State.merge, State.pending, captures]
    all_goals rfl
  · convert Step.communicate ⟨0⟩ ⟨0⟩ (1 : Fin 2) 0 1 .zero
      (.output ⟨1⟩ 0 2 .zero) outer outer ⟨0, 0⟩ rfl using 1
    all_goals simp [receiving, Process.substitute, liftSubstitution, receiverSlots, expose,
      targetDelivered, State.merge, State.pending, outer, Environment.extend]
    all_goals rfl
  · refine ⟨Multiset.Rel.cons ?_ .zero, rfl⟩
    apply Closure.Corresponds.output ⟨1⟩
    · rfl
    · rfl
    · exact .zero _ _
  · decide

end Minerva.Process.Scoped.SubstitutionExamples

/--
info: 'Minerva.Process.Scoped.SubstitutionExamples.restriction_avoids_capture' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SubstitutionExamples.restriction_avoids_capture
/--
info: 'Minerva.Process.Scoped.SubstitutionExamples.input_avoids_capture' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SubstitutionExamples.input_avoids_capture
/--
info: 'Minerva.Process.Scoped.SubstitutionExamples.aliasing_can_enable_communication' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SubstitutionExamples.aliasing_can_enable_communication
/--
info: 'Minerva.Process.Scoped.SubstitutionExamples.aliased_representation_bisimilar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SubstitutionExamples.aliased_representation_bisimilar
/--
info: 'Minerva.Process.Scoped.SubstitutionExamples.extruded_receiver_bisimilar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SubstitutionExamples.extruded_receiver_bisimilar
/--
info: 'Minerva.Process.Scoped.SubstitutionExamples.discharge_known_payload' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SubstitutionExamples.discharge_known_payload

/--
info: 'Minerva.Process.Scoped.SubstitutionExamples.reindexed_input_delivers_exact_payload' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SubstitutionExamples.reindexed_input_delivers_exact_payload
