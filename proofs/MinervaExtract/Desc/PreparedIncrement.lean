import Desc.PreparedIncrementProgram
import Desc.PreparedObservedFill

/-! All-path completion of the source-derived increment program. The theorem
discharges local arithmetic, movement, cleanup, and control in this model.
Native projection and primitive realization remain outside the model. -/

open Aeneas Aeneas.Std Result WP
open affectio

namespace Desc.Prepared.Increment

theorem next {Reference Frame : Type} {before after : Configuration Reference Frame}
    {post : Configuration Reference Frame → Prop} {budget : Nat}
    (step : Step before after) (tail : NativeFill.MustReturn Step post budget after) :
    NativeFill.MustReturn Step post (budget + 1) before := by
  exact .next ⟨after, step⟩ (fun successor actual => step_deterministic actual step ▸ tail)

theorem completes {Reference Frame : Type} (index offset : Usize) (frame : Frame)
    (addition : index + 1#usize = ok offset) :
    NativeFill.MustReturn Step (fun last => last = .guard (finished offset frame : State Reference Frame))
      8 (.running program (entry index frame)) := by
  unfold program
  apply next (by rfl)
  apply next (by rfl)
  apply next (by rfl)
  apply next (by rfl)
  apply next (after := .running [.moveIndex, .retire .condition, .continueLoop]
    { cleaned index frame with temporary := .live offset })
  · change advance (.running [.addOne, .moveIndex, .retire .condition, .continueLoop]
      (cleaned index frame)) = _
    simp [advance, cleaned, addition]
  apply next (by rfl)
  apply next (by rfl)
  apply next (by rfl)
  exact .done rfl (guard_stops _)

theorem overflows {Reference Frame : Type} (index : Usize) (frame : Frame) (error : Error)
    (addition : index + 1#usize = fail error) :
    NativeFill.MustReturn Step
      (fun last => last = .failed (.arithmetic error) (cleaned index frame : State Reference Frame))
      5 (.running program (entry index frame)) := by
  unfold program
  apply next (by rfl)
  apply next (by rfl)
  apply next (by rfl)
  apply next (by rfl)
  apply next (after := .failed (.arithmetic error) (cleaned index frame))
  · change advance (.running [.addOne, .moveIndex, .retire .condition, .continueLoop]
      (cleaned index frame)) = _
    simp [advance, cleaned, addition]
  exact .done rfl (failure_stops _ _)

def State.observe {Reference : Type} (s : State Reference Observed.Snapshot) : Observed.ScalarSnapshot :=
  ⟨s.frame, s.index⟩

theorem completed_effect {Reference : Type} (index offset : Usize) (frame : Observed.Snapshot)
    (distance : offset.val = index.val + 1) :
    Observed.IncrementEffect (entry index frame : State Reference Observed.Snapshot).observe
      (finished offset frame : State Reference Observed.Snapshot).observe :=
  ⟨rfl, rfl, distance⟩

/-- The logical index already contains the pushed element at this cut. -/
theorem running_addition {platform : Backing.Platform} {H : Type}
    {c : ObservedFill.Context platform} {b : ObservedFill.Boundary H} {h : H}
    {values : alloc.vec.Vec desc.Event} {index : Usize} {admin : Nat}
    (running : ObservedFill.Running c b h values index admin) (phase : b.phase h = .increment) :
    (b.observe h).index + 1#usize = ok index := by
  obtain ⟨distance, _⟩ : index.val = (b.observe h).index.val + 1 ∧ admin = 3 := by
    simpa [ObservedFill.Position, phase] using running.2.2.2.2
  obtain ⟨offset, addition, exact⟩ := spec_imp_exists
    (Usize.add_spec (x := (b.observe h).index) (y := 1#usize)
      (by have := index.hBounds; scalar_tac))
  have same : offset = index := UScalar.eq_of_val_eq (by simpa using exact.trans distance.symm)
  simpa [same] using addition

theorem from_running {platform : Backing.Platform} {H Reference : Type}
    {c : ObservedFill.Context platform} {b : ObservedFill.Boundary H} {h : H}
    {values : alloc.vec.Vec desc.Event} {index : Usize} {admin : Nat}
    (running : ObservedFill.Running c b h values index admin) (phase : b.phase h = .increment) :
    NativeFill.MustReturn Step
      (fun last => ∃ after : State Reference Observed.Snapshot, last = .guard after ∧
        Observed.IncrementEffect (b.observe h) after.observe)
      8 (.running program (entry (b.observe h).index (b.observe h).data)) := by
  have addition := running_addition running phase
  apply (completes (Reference := Reference) (b.observe h).index index (b.observe h).data addition).map
  rintro last rfl
  refine ⟨_, rfl, ?_⟩
  apply completed_effect
  exact (show index.val = (b.observe h).index.val + 1 ∧ admin = 3 from
    by simpa [ObservedFill.Position, phase] using running.2.2.2.2).1

theorem prefix_frame {Reference Frame : Type} {before after : Configuration Reference Frame} {n : Nat}
    (path : NativeFill.Steps Step n before after) : after.state.frame = before.state.frame := by
  induction path with
  | nil => rfl
  | cons head _ ih => exact ih.trans (step_frame head)

theorem prefix_owned {platform : Backing.Platform} {Reference : Type}
    {c : ObservedFill.Context platform} {index : Usize} {frame : Observed.Snapshot}
    {values : alloc.vec.Vec desc.Event} {last : Configuration Reference Observed.Snapshot} {n : Nat}
    (owned : ObservedFill.Realizes c frame c.input values)
    (path : NativeFill.Steps Step n (.running program (entry index frame)) last) :
    ObservedFill.Realizes c last.state.frame c.input values ∧ ObservedFill.Framed c last.state.frame.memory := by
  have same : last.state.frame = frame := prefix_frame path
  rw [same]
  exact ⟨owned, owned.framed⟩

theorem add_retains_cursor {Reference Frame : Type} (index offset : Usize) (frame : Frame)
    (addition : index + 1#usize = ok offset) (rest : List Instruction) :
    Step (.running (.addOne :: rest) (cleaned index frame : State Reference Frame))
      (.running rest { cleaned index frame with temporary := .live offset }) := by
  simp [Step, advance, cleaned, addition]

theorem move_consumes_temporary {Reference Frame : Type} (index offset : Usize) (frame : Frame)
    (rest : List Instruction) :
    Step (.running (.moveIndex :: rest)
      ({ cleaned index frame with temporary := .live offset } : State Reference Frame))
      (.running rest (cleaned offset frame)) := rfl

theorem retained_receiver_rejected {Reference Frame : Type} (index : Usize) (frame : Frame)
    (reference : Reference) :
    NativeFill.MustReturn Step
      (fun last => last = .failed (.liveLocal .receiver)
        { entry (Reference := Reference) index frame with argument := .dead, receiver := .live reference })
      2 (.running program { entry (Reference := Reference) index frame with receiver := .live reference }) := by
  unfold program
  apply next (by rfl)
  apply next (by rfl)
  exact .done rfl (failure_stops _ _)

theorem empty_temporary_rejected {Reference Frame : Type} (index : Usize) (frame : Frame) :
    Step (.running [.moveIndex] (cleaned index frame : State Reference Frame))
      (.failed .emptyTemporary (cleaned index frame)) := rfl

theorem dead_temporary_rejected {Reference Frame : Type} (index : Usize) (frame : Frame) :
    Step (.running [.moveIndex] ({ cleaned index frame with temporary := .dead } : State Reference Frame))
      (.failed (.deadLocal .temporary) { cleaned index frame with temporary := .dead }) := rfl

theorem maximum_overflows {Reference Frame : Type} (frame : Frame) :
    NativeFill.MustReturn Step
      (fun last => last = .failed (.arithmetic .integerOverflow)
        (cleaned core.num.Usize.MAX frame : State Reference Frame))
      5 (.running program (entry core.num.Usize.MAX frame)) := by
  apply overflows
  change UScalar.tryMk .Usize (core.num.Usize.MAX.val + (1#usize).val) = fail .integerOverflow
  simp [UScalar.tryMk, UScalar.tryMkOpt, core.num.Usize.MAX, Usize.max, Usize.numBits]

end Desc.Prepared.Increment

/-- info: 'Desc.Prepared.Increment.next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Increment.next

/-- info: 'Desc.Prepared.Increment.completes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Increment.completes

/-- info: 'Desc.Prepared.Increment.overflows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Increment.overflows

/-- info: 'Desc.Prepared.Increment.State.observe' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.Increment.State.observe

/-- info: 'Desc.Prepared.Increment.completed_effect' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.Increment.completed_effect

/-- info: 'Desc.Prepared.Increment.running_addition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Increment.running_addition

/-- info: 'Desc.Prepared.Increment.from_running' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Increment.from_running

/-- info: 'Desc.Prepared.Increment.prefix_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Increment.prefix_frame

/-- info: 'Desc.Prepared.Increment.prefix_owned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Increment.prefix_owned

/-- info: 'Desc.Prepared.Increment.add_retains_cursor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Increment.add_retains_cursor

/-- info: 'Desc.Prepared.Increment.move_consumes_temporary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Increment.move_consumes_temporary

/-- info: 'Desc.Prepared.Increment.retained_receiver_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Increment.retained_receiver_rejected

/-- info: 'Desc.Prepared.Increment.empty_temporary_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Increment.empty_temporary_rejected

/-- info: 'Desc.Prepared.Increment.dead_temporary_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Increment.dead_temporary_rejected

/-- info: 'Desc.Prepared.Increment.maximum_overflows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Increment.maximum_overflows
