import Minerva.Verification.Issy.SharedBoundsFutureControls

/-! Shared credit makes disjoint-resource invocation order observable. -/

namespace Minerva.Verification.Issy.SharedBoundsFutureExamples

open Aeneas Aeneas.Std issy_lifecycle bounds shared_bounds
open SharedBoundsFutureCore SharedBoundsFutureControls
open SharedBoundsGenerated (invoke_twice_complete completeTwice historical_class_exact)

def acquireLeft : Request := ⟨.Left, 0#u32, 4294967295#u32, 101#u32⟩
def acquireRight : Request := ⟨.Right, 0#u32, 4294967295#u32, 103#u32⟩

theorem shared_left_then_right_complete :
    SharedBounds.invoke_twice (emptyPair (1#u32)).val acquireLeft acquireRight = .ok
      (⟨⟨acquireLeft, .Accepted, .Ok (0#u32)⟩,
        ⟨acquireRight, .Refused .Exhausted, .Err ⟨0#u32⟩⟩,
        ⟨⟨⟨0#u32, 4294967295#u32⟩⟩, ⟨⟨0#u32, 0#u32⟩⟩, ⟨0#u32⟩⟩⟩ : TwoReply) := by
  rw [invoke_twice_complete]
  rfl

theorem shared_right_then_left_complete :
    SharedBounds.invoke_twice (emptyPair (1#u32)).val acquireRight acquireLeft = .ok
      (⟨⟨acquireRight, .Accepted, .Ok (0#u32)⟩,
        ⟨acquireLeft, .Refused .Exhausted, .Err ⟨0#u32⟩⟩,
        ⟨⟨⟨0#u32, 0#u32⟩⟩, ⟨⟨0#u32, 4294967295#u32⟩⟩, ⟨0#u32⟩⟩⟩ : TwoReply) := by
  rw [invoke_twice_complete]
  rfl

theorem shared_orders_observably_differ :
    Observation.historical_class
      ⟨(completeTwice (emptyPair (1#u32)).val acquireLeft acquireRight).owner⟩ = .ok .L0 ∧
    Observation.historical_class
      ⟨(completeTwice (emptyPair (1#u32)).val acquireRight acquireLeft).owner⟩ = .ok .R0 := by
  constructor <;> rw [historical_class_exact] <;> rfl

end Minerva.Verification.Issy.SharedBoundsFutureExamples

/-- info: 'Minerva.Verification.Issy.SharedBoundsFutureExamples.shared_left_then_right_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFutureExamples.shared_left_then_right_complete

/-- info: 'Minerva.Verification.Issy.SharedBoundsFutureExamples.shared_right_then_left_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFutureExamples.shared_right_then_left_complete

/-- info: 'Minerva.Verification.Issy.SharedBoundsFutureExamples.shared_orders_observably_differ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFutureExamples.shared_orders_observably_differ
