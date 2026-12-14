import Desc.PreparedPushProgram
import Desc.PreparedIncrementProjection

/-! The source-selected operand moves and normal unit return derive the
increment-entry locals. The supplied return world and native receiver closure
remain primitive obligations; immutable source loans are not ended here. -/

open Aeneas Aeneas.Std Result
open affectio

namespace Desc.Prepared.PushLocals

theorem dispatch_operands {Reference Frame : Type} {before : Increment.State Reference Frame}
    {call : Pending Reference Frame} (actual : dispatch before = some call) :
    before.receiver = .live call.receiver ∧ before.argument = .live call.argument ∧
      before.returned = .uninit ∧
      call.caller = { before with receiver := .uninit, argument := .uninit, returned := .uninit } := by
  cases receiver : before.receiver <;> cases argument : before.argument <;> cases destination : before.returned <;>
    simp [dispatch, receiver, argument, destination] at actual
  cases actual
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem dispatch_exists {Reference Frame : Type} (before : Increment.State Reference Frame)
    (receiver : Reference) (argument : desc.Event)
    (receiverLive : before.receiver = .live receiver) (argumentLive : before.argument = .live argument)
    (destination : before.returned = .uninit) :
    ∃ call, dispatch before = some call ∧ call.receiver = receiver ∧ call.argument = argument := by
  simp [dispatch, receiverLive, argumentLive, destination]

theorem return_enters_increment {Reference Frame : Type} {before : Increment.State Reference Frame}
    {call : Pending Reference Frame} (actual : dispatch before = some call)
    (condition : before.condition = .uninit) (offset : before.offset = .live before.index)
    (temporary : before.temporary = .uninit) (frame : Frame) :
    call.returned frame = Increment.entry before.index frame := by
  have moved := (dispatch_operands actual).2.2.2
  have result := call.returned_entry frame
    (by simpa [moved] using condition) (by simpa [moved] using offset) (by simpa [moved] using temporary)
  simpa [moved] using result

theorem return_then_increment {Reference Frame : Type} {before : Increment.State Reference Frame}
    {call : Pending Reference Frame} (actual : dispatch before = some call)
    (condition : before.condition = .uninit) (offset : before.offset = .live before.index)
    (temporary : before.temporary = .uninit) (frame : Frame) (next : Usize)
    (addition : before.index + 1#usize = ok next) :
    NativeFill.MustReturn Increment.Step
      (fun last => last = .guard (Increment.finished next frame : Increment.State Reference Frame))
      8 (.running Increment.program (call.returned frame)) := by
  rw [return_enters_increment actual condition offset temporary]
  exact Increment.completes before.index next frame addition

theorem return_then_overflow {Reference Frame : Type} {before : Increment.State Reference Frame}
    {call : Pending Reference Frame} (actual : dispatch before = some call)
    (condition : before.condition = .uninit) (offset : before.offset = .live before.index)
    (temporary : before.temporary = .uninit) (frame : Frame) (error : Error)
    (addition : before.index + 1#usize = fail error) :
    NativeFill.MustReturn Increment.Step
      (fun last => last = .failed (.arithmetic error)
        (Increment.cleaned before.index frame : Increment.State Reference Frame))
      5 (.running Increment.program (call.returned frame)) := by
  rw [return_enters_increment actual condition offset temporary]
  exact Increment.overflows before.index frame error addition

/-- Supplies the entry premise shared by completion, prefix, and failure laws. -/
theorem projected_entry {H Reference : Type} {b : ObservedFill.Boundary H}
    {view : Projection.View H (Increment.Configuration Reference Observed.Snapshot)}
    (law : Increment.Realization b view) {h : H} (valid : view.valid h)
    {before : Increment.State Reference Observed.Snapshot} {call : Pending Reference Observed.Snapshot}
    (actual : dispatch before = some call)
    (condition : before.condition = .uninit) (offset : before.offset = .live before.index)
    (temporary : before.temporary = .uninit) (frame : Observed.Snapshot)
    (returned : view.state h = .running Increment.program (call.returned frame)) :
    view.state h = .running Increment.program
      (Increment.entry (b.observe h).index (b.observe h).data) := by
  have entered := return_enters_increment actual condition offset temporary frame
  have observed : b.observe h = (Increment.entry (Reference := Reference) before.index frame).observe := by
    rw [law.observe h valid, returned, entered]
    rfl
  rw [returned, entered, observed]
  rfl

theorem projected_after_return {platform : Backing.Platform} {H Reference : Type}
    {c : ObservedFill.Context platform} {b : ObservedFill.Boundary H}
    {view : Projection.View H (Increment.Configuration Reference Observed.Snapshot)}
    (law : Increment.Realization b view) {h : H} (ready : ObservedFill.Ready c b h)
    (phase : b.phase h = .increment) (valid : view.valid h)
    {before : Increment.State Reference Observed.Snapshot} {call : Pending Reference Observed.Snapshot}
    (actual : dispatch before = some call)
    (condition : before.condition = .uninit) (offset : before.offset = .live before.index)
    (temporary : before.temporary = .uninit) (frame : Observed.Snapshot)
    (returned : view.state h = .running Increment.program (call.returned frame)) :
    NativeFill.MustReach b.step (Increment.AtGuard b view h) (Projection.fuel view 8 h) h :=
  Increment.reach_increment law ready phase valid
    (projected_entry law valid actual condition offset temporary frame returned)

theorem moved_receiver_cannot_dispatch {Reference Frame : Type} (before : Increment.State Reference Frame)
    (moved : before.receiver = .uninit) : dispatch before = none := by
  simp [dispatch, moved]

theorem moved_argument_cannot_dispatch {Reference Frame : Type} (before : Increment.State Reference Frame)
    (moved : before.argument = .uninit) : dispatch before = none := by
  cases receiver : before.receiver <;> simp [dispatch, receiver, moved]

theorem dead_destination_cannot_dispatch {Reference Frame : Type} (before : Increment.State Reference Frame)
    (dead : before.returned = .dead) : dispatch before = none := by
  cases receiver : before.receiver <;> cases argument : before.argument <;>
    simp [dispatch, receiver, argument, dead]

theorem pending_retains_receiver {Reference Frame : Type} {before : Increment.State Reference Frame}
    {call : Pending Reference Frame} (actual : dispatch before = some call) :
    before.receiver = .live call.receiver ∧ call.caller.receiver = .uninit :=
  ⟨(dispatch_operands actual).1, call.receiverMoved⟩

theorem pending_cannot_redispatch {Reference Frame : Type} (call : Pending Reference Frame) :
    dispatch call.caller = none :=
  moved_receiver_cannot_dispatch call.caller call.receiverMoved

theorem returned_cannot_redispatch {Reference Frame : Type} (call : Pending Reference Frame) (frame : Frame) :
    dispatch (call.returned frame) = none :=
  moved_receiver_cannot_dispatch (call.returned frame) call.receiverMoved

end Desc.Prepared.PushLocals

/-- info: 'Desc.Prepared.PushLocals.dispatch_operands' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.PushLocals.dispatch_operands

/-- info: 'Desc.Prepared.PushLocals.dispatch_exists' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.PushLocals.dispatch_exists

/-- info: 'Desc.Prepared.PushLocals.return_enters_increment' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.PushLocals.return_enters_increment

/-- info: 'Desc.Prepared.PushLocals.return_then_increment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.PushLocals.return_then_increment

/-- info: 'Desc.Prepared.PushLocals.return_then_overflow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.PushLocals.return_then_overflow

/-- info: 'Desc.Prepared.PushLocals.projected_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.PushLocals.projected_entry

/-- info: 'Desc.Prepared.PushLocals.projected_after_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.PushLocals.projected_after_return

/-- info: 'Desc.Prepared.PushLocals.moved_receiver_cannot_dispatch' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.PushLocals.moved_receiver_cannot_dispatch

/-- info: 'Desc.Prepared.PushLocals.moved_argument_cannot_dispatch' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.PushLocals.moved_argument_cannot_dispatch

/-- info: 'Desc.Prepared.PushLocals.dead_destination_cannot_dispatch' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.PushLocals.dead_destination_cannot_dispatch

/-- info: 'Desc.Prepared.PushLocals.pending_retains_receiver' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.PushLocals.pending_retains_receiver

/-- info: 'Desc.Prepared.PushLocals.pending_cannot_redispatch' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.PushLocals.pending_cannot_redispatch

/-- info: 'Desc.Prepared.PushLocals.returned_cannot_redispatch' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.PushLocals.returned_cannot_redispatch
