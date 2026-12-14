import Vav.Cell.Proofs

/-! Exchange of two total replacements with receipts indexed by cell position. -/

namespace Vav.Cell.Independent

open Aeneas Aeneas.Std Result vav_cell

abbrev Returned (L R : Type) :=
  (execution.Replaced L × execution.Replaced R) × (L × R)

/-- Each cell retains its predecessor; both requested values become the final state. -/
def meaning {L R : Type} (requested previous : L × R) :
    ((L × L) × (R × R)) × (L × R) :=
  (((previous.1, requested.1), (previous.2, requested.2)), requested)

def observe {L R : Type} (returned : Returned L R) :
    ((L × L) × (R × R)) × (L × R) :=
  ((Cell.observe returned.1.1, Cell.observe returned.1.2), returned.2)

theorem left_then_right_exact {L R : Type} (left : L) (right : R) (previous : L × R) :
    vav_cell.left_then_right left right previous =
      ok ((⟨previous.1, left⟩, ⟨previous.2, right⟩), (left, right)) := rfl

theorem right_then_left_exact {L R : Type} (left : L) (right : R) (previous : L × R) :
    vav_cell.right_then_left left right previous =
      ok ((⟨previous.1, left⟩, ⟨previous.2, right⟩), (left, right)) := rfl

/-- Equality includes both complete receipts and the returned state. -/
theorem orders_agree {L R : Type} (left : L) (right : R) (previous : L × R) :
    vav_cell.left_then_right left right previous =
      vav_cell.right_then_left left right previous := rfl

theorem left_then_right_corresponds {L R : Type} (left : L) (right : R) (previous : L × R) :
    (do let returned ← vav_cell.left_then_right left right previous; ok (observe returned)) =
      ok (meaning (left, right) previous) := rfl

theorem right_then_left_corresponds {L R : Type} (left : L) (right : R) (previous : L × R) :
    (do let returned ← vav_cell.right_then_left left right previous; ok (observe returned)) =
      ok (meaning (left, right) previous) := rfl

theorem frame_preserved {L R F : Type} (reverse : Bool)
    (left : L) (right : R) (previous : L × R) (frame : F) :
    vav_cell.framed_pair reverse left right (previous, frame) =
      ok ((⟨previous.1, left⟩, ⟨previous.2, right⟩), ((left, right), frame)) := by
  cases reverse <;> rfl

/-- Dependency is on the identical returned value; no new dependent bind rule is assumed. -/
theorem dependent_continuation_exchange {L R : Type}
    (Payload : Returned L R → Type)
    (next : (returned : Returned L R) → Result (Payload returned))
    (left : L) (right : R) (previous : L × R) :
    (do
      let returned ← vav_cell.left_then_right left right previous
      let payload ← next returned
      ok (⟨returned, payload⟩ : Σ returned, Payload returned)) =
    (do
      let returned ← vav_cell.right_then_left left right previous
      let payload ← next returned
      ok (⟨returned, payload⟩ : Σ returned, Payload returned)) := by
  rw [orders_agree]

end Vav.Cell.Independent

/-- info: 'Vav.Cell.Independent.left_then_right_exact' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.Cell.Independent.left_then_right_exact
/-- info: 'Vav.Cell.Independent.right_then_left_exact' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.Cell.Independent.right_then_left_exact
/-- info: 'Vav.Cell.Independent.orders_agree' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.Cell.Independent.orders_agree
/-- info: 'Vav.Cell.Independent.left_then_right_corresponds' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.Cell.Independent.left_then_right_corresponds
/-- info: 'Vav.Cell.Independent.right_then_left_corresponds' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.Cell.Independent.right_then_left_corresponds
/-- info: 'Vav.Cell.Independent.frame_preserved' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.Cell.Independent.frame_preserved
/-- info: 'Vav.Cell.Independent.dependent_continuation_exchange' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.Cell.Independent.dependent_continuation_exchange
