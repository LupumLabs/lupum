import Desc.Store

open Aeneas Aeneas.Std Result ControlFlow WP
open affectio

namespace Desc.Prepared

theorem push_success {T : Type} (before after : alloc.vec.Vec T) (value : T)
    (call : alloc.vec.Vec.push before value = ok after) :
    after.val = before.val ++ [value] := by
  unfold alloc.vec.Vec.push at call
  dsimp only at call
  split at call
  · cases call
    simp
  · cases call

/-- Every active iteration has spare capacity and preserves the bound for the suffix. -/
theorem append_copy_step {T : Type} (source : Slice T) (values : alloc.vec.Vec T)
    (index : Usize) (capacity : Nat) (bounded : capacity ≤ Usize.max)
    (within : index.val < source.val.length)
    (room : values.val.length + (source.val.length - index.val) ≤ capacity) :
    ∃ after next, desc.prepared.append_copy_loop.body source values index = ok (.cont (after, next)) ∧
      after.val = values.val ++ [source.val[index.val]] ∧ next.val = index.val + 1 ∧
      values.val.length < capacity ∧
      after.val.length + (source.val.length - next.val) ≤ capacity := by
  have test : index < Slice.len source := by simpa using within
  obtain ⟨value, indexed, element⟩ := spec_imp_exists
    (Slice.index_usize_spec source index within)
  obtain ⟨after, pushed, appended⟩ := vec_push values value (by omega)
  obtain ⟨next, advanced, distance⟩ := spec_imp_exists
    (Usize.add_spec (x := index) (y := 1#usize) (by have := source.property; scalar_tac))
  have distance : next.val = index.val + 1 := by simpa using distance
  refine ⟨after, next, ?_, by simpa [element] using appended, distance, by omega, ?_⟩
  · simp [desc.prepared.append_copy_loop.body, test, indexed, pushed, advanced]
  · simp only [appended, List.length_append, List.length_singleton, distance]
    omega

theorem append_copy_loop_contents {T : Type} (source : Slice T) (values : alloc.vec.Vec T)
    (index : Usize) (position : index.val ≤ source.val.length)
    (room : values.val.length + (source.val.length - index.val) ≤ Usize.max) :
    ∃ after, desc.prepared.append_copy_loop values source index = ok after ∧
      after.val = values.val ++ source.val.drop index.val := by
  unfold desc.prepared.append_copy_loop
  apply spec_imp_exists
  apply loop.spec_decr_nat
    (inv := fun q => q.2.val ≤ source.val.length ∧
      q.1.val.length + (source.val.length - q.2.val) ≤ Usize.max ∧
      q.1.val ++ source.val.drop q.2.val = values.val ++ source.val.drop index.val)
    (measure := fun q => source.val.length - q.2.val)
  · rintro ⟨current, offset⟩ ⟨position, room, contents⟩
    dsimp only at position room contents ⊢
    by_cases within : offset.val < source.val.length
    · obtain ⟨filled, next, step, appended, distance, _, remaining⟩ :=
        append_copy_step source current offset Usize.max (by rfl) within room
      rw [step]
      simp only [spec_ok]
      refine ⟨⟨by omega, remaining, ?_⟩, by omega⟩
      rw [appended, distance, ← contents, List.drop_eq_getElem_cons within,
        List.append_assoc, List.singleton_append]
    · have test : ¬ offset < Slice.len source := by simpa using within
      simp only [desc.prepared.append_copy_loop.body, test, if_false, spec_ok]
      rw [← contents, List.drop_of_length_le (by omega), List.append_nil]
  · exact ⟨position, room, rfl⟩

/-- The generated fill terminates under the admitted logical length bound. -/
theorem append_copy_contents {T : Type} (copy : core.marker.Copy T)
    (values : alloc.vec.Vec T) (source : Slice T)
    (room : values.val.length + source.val.length ≤ Usize.max) :
    ∃ after, desc.prepared.append_copy copy values source = ok after ∧
      after.val = values.val ++ source.val := by
  simpa [desc.prepared.append_copy] using
    append_copy_loop_contents source values 0#usize (by simp) (by simpa using room)

theorem append_copy_loop_success {T : Type} (source : Slice T)
    (values after : alloc.vec.Vec T) (index : Usize)
    (call : desc.prepared.append_copy_loop values source index = ok after) :
    after.val = values.val ++ source.val.drop index.val := by
  unfold desc.prepared.append_copy_loop at call
  rw [loop.eq_1] at call
  simp only [desc.prepared.append_copy_loop.body] at call
  by_cases within : index.val < source.val.length
  · have test : index < Slice.len source := by simpa using within
    simp only [test, if_pos] at call
    obtain ⟨value, indexed, element⟩ := spec_imp_exists
      (Slice.index_usize_spec source index within)
    simp only [indexed, bind_tc_ok] at call
    cases pushed : alloc.vec.Vec.push values value with
    | fail error => simp [pushed] at call
    | div => simp [pushed] at call
    | ok filled =>
      have appended := push_success values filled value pushed
      obtain ⟨next, advanced, distance⟩ := spec_imp_exists
        (Usize.add_spec (x := index) (y := 1#usize) (by have := source.property; scalar_tac))
      simp only [pushed, advanced, bind_tc_ok] at call
      have distance : next.val = index.val + 1 := by simpa using distance
      have tail := append_copy_loop_success source filled after next call
      rw [tail, appended, distance, List.drop_eq_getElem_cons within, element,
        List.append_assoc, List.singleton_append]
  · have test : ¬ index < Slice.len source := by simpa using within
    simp only [test, if_false] at call
    cases call
    simp [List.drop_of_length_le (by omega : source.val.length ≤ index.val)]
termination_by source.val.length - index.val
decreasing_by omega

theorem append_copy_success {T : Type} (copy : core.marker.Copy T)
    (values after : alloc.vec.Vec T) (source : Slice T)
    (call : desc.prepared.append_copy copy values source = ok after) :
    after.val = values.val ++ source.val := by
  simpa using append_copy_loop_success source values after 0#usize call

end Desc.Prepared

/-- info: 'Desc.Prepared.append_copy_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.append_copy_step

/-- info: 'Desc.Prepared.append_copy_loop_contents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.append_copy_loop_contents

/-- info: 'Desc.Prepared.append_copy_contents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.append_copy_contents

/-- info: 'Desc.Prepared.append_copy_loop_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.append_copy_loop_success

/-- info: 'Desc.Prepared.append_copy_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.append_copy_success

/-- info: 'affectio.desc.prepared.append_copy_loop.body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms affectio.desc.prepared.append_copy_loop.body

/-- info: 'affectio.desc.prepared.append_copy_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms affectio.desc.prepared.append_copy_loop

/-- info: 'affectio.desc.prepared.append_copy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms affectio.desc.prepared.append_copy

/-- info: 'Desc.Prepared.push_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.push_success
