import Minerva.Process.Scoped.Examples
import Minerva.Process.Scoped.Renaming

namespace Minerva.Process.Scoped.RenamingExamples

open Examples

private def names : Origin ≃ Origin := Equiv.swap channel sent

theorem swapped_extrusion :
    Step (extrusion.rename names).initial (.communicate ⟨0⟩ ⟨0⟩)
      (delivered.rename names) := by
  rw [Source.initial_rename]
  exact extrusion_step.rename names

theorem swapped_payload :
    let env := ((listener.extend sent).extend fresh).rename names
    env (1 : Fin 3) = channel ∧ env 0 = fresh ∧ env 1 ≠ env 0 := by decide

theorem swapped_allocation :
    (delivered.rename names).allocated = {fresh, sent, channel} := by
  change delivered.allocated.map names = _
  rw [extrusion_allocation_history]
  decide

end Minerva.Process.Scoped.RenamingExamples

/-- info: 'Minerva.Process.Scoped.RenamingExamples.swapped_extrusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.RenamingExamples.swapped_extrusion
/-- info: 'Minerva.Process.Scoped.RenamingExamples.swapped_payload' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.RenamingExamples.swapped_payload
/-- info: 'Minerva.Process.Scoped.RenamingExamples.swapped_allocation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.RenamingExamples.swapped_allocation
