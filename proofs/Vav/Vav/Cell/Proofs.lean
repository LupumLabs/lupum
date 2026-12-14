import Vav.Cell.Funs

/-! The receipt observes the same cell that the generated executor updates. -/

namespace Vav.Cell

open Aeneas Aeneas.Std Result vav_cell

/-- Independent meaning of one replacement: retain the old value and install the requested value. -/
def meaning {T : Type} (requested previous : T) : (T × T) × T :=
  ((previous, requested), requested)

def observe {T : Type} (receipt : execution.Replaced T) : T × T :=
  (receipt.previous, receipt.current)

theorem construct_exact {T : Type} (value : T) :
    cell.Replace.new value = ok (⟨value⟩ : cell.Replace T) := rfl

theorem execute_exact {T : Type} (command : cell.Replace T) (previous : T) :
    execution.replace command previous = ok (⟨previous, command.value⟩, command.value) := rfl

theorem execution_corresponds {T : Type} (command : cell.Replace T) (previous : T) :
    (do let (receipt, state) ← execution.replace command previous; ok (observe receipt, state)) =
      ok (meaning command.value previous) := rfl

theorem caller_corresponds {T : Type} (value previous : T) :
    (do let (receipt, state) ← vav_cell.replace value previous; ok (observe receipt, state)) =
      ok (meaning value previous) := rfl

theorem receipt_tracks_state {T : Type} (command : cell.Replace T) (previous : T)
    (receipt : execution.Replaced T) (state : T)
    (returned : execution.replace command previous = ok (receipt, state)) :
    receipt.previous = previous ∧ receipt.current = state ∧ state = command.value := by
  rw [execute_exact] at returned
  cases returned
  exact ⟨rfl, rfl, rfl⟩

theorem frame_preserved {T F : Type} (value previous : T) (frame : F) :
    vav_cell.framed value (previous, frame) = ok (⟨previous, value⟩, (value, frame)) := rfl

theorem observed_corresponds (value previous : U64) :
    vav_cell.observed value previous = ok (meaning value previous) := rfl

/-- Shared-cell writes require ordering even when each primitive is total. -/
theorem distinct_writes_do_not_exchange {T : Type} (a b previous : T) (different : a ≠ b) :
    (do let (_, state) ← vav_cell.replace a previous; vav_cell.replace b state) ≠
    (do let (_, state) ← vav_cell.replace b previous; vav_cell.replace a state) := by
  intro equal
  have final := congrArg (fun result => match result with | .ok (_, state) => some state | _ => none) equal
  exact different (Option.some.inj final).symm

end Vav.Cell

/-- info: 'Vav.Cell.construct_exact' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.Cell.construct_exact
/-- info: 'Vav.Cell.execute_exact' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.Cell.execute_exact
/-- info: 'Vav.Cell.execution_corresponds' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.Cell.execution_corresponds
/-- info: 'Vav.Cell.caller_corresponds' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.Cell.caller_corresponds
/-- info: 'Vav.Cell.receipt_tracks_state' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.Cell.receipt_tracks_state
/-- info: 'Vav.Cell.frame_preserved' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.Cell.frame_preserved
/-- info: 'Vav.Cell.observed_corresponds' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.Cell.observed_corresponds
/-- info: 'Vav.Cell.distinct_writes_do_not_exchange' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.Cell.distinct_writes_do_not_exchange
