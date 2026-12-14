import Desc.PreparedScalarLocals

/-! Caller locals across the admitted push call. A pending call retains the
moved operands. Normal return reconstructs caller locals; it does not establish
native receiver-loan closure, allocation behavior, or primitive completion. -/

open Aeneas Aeneas.Std
open affectio

namespace Desc.Prepared.PushLocals

structure Pending (Reference Frame : Type) where
  receiver : Reference
  argument : desc.Event
  caller : Increment.State Reference Frame
  receiverMoved : caller.receiver = .uninit
  argumentMoved : caller.argument = .uninit
  destination : caller.returned = .uninit

/-- The supplied frame is the actual normal-return world. -/
def Pending.returned {Reference Frame : Type} (call : Pending Reference Frame) (frame : Frame) :
    Increment.State Reference Frame :=
  { call.caller with returned := .live (), frame := frame }

theorem Pending.returned_entry {Reference Frame : Type} (call : Pending Reference Frame) (frame : Frame)
    (condition : call.caller.condition = .uninit)
    (offset : call.caller.offset = .live call.caller.index)
    (temporary : call.caller.temporary = .uninit) :
    call.returned frame = Increment.entry call.caller.index frame := by
  obtain ⟨receiver, argument, caller, receiverMoved, argumentMoved, destination⟩ := call
  cases caller
  dsimp at receiverMoved argumentMoved destination
  simp_all [Pending.returned, Increment.entry]

end Desc.Prepared.PushLocals

/-- info: 'Desc.Prepared.PushLocals.Pending' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.PushLocals.Pending

/-- info: 'Desc.Prepared.PushLocals.Pending.returned' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.PushLocals.Pending.returned

/-- info: 'Desc.Prepared.PushLocals.Pending.returned_entry' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.PushLocals.Pending.returned_entry
