import Vav.Funs

namespace Vav.Checker

open Aeneas Aeneas.Std Result vav_core

/-- State relation for outer returns, including domain refusals. -/
structure CursorStep (before after : check.Cursor) : Prop where
  bytes_eq : after.bytes = before.bytes
  offset_le : before.offset.val ≤ after.offset.val
  in_bounds : after.offset.val ≤ before.bytes.length

theorem CursorStep.trans {first middle last : check.Cursor}
    (left : CursorStep first middle) (right : CursorStep middle last) :
    CursorStep first last :=
  ⟨right.bytes_eq.trans left.bytes_eq, left.offset_le.trans right.offset_le,
    by simpa [left.bytes_eq] using right.in_bounds⟩

theorem CursorStep.refl (cursor : check.Cursor)
    (bounded : cursor.offset.val ≤ cursor.bytes.length) : CursorStep cursor cursor :=
  ⟨rfl, le_rfl, bounded⟩

theorem CursorStep.returned_bound {before after : check.Cursor}
    (transition : CursorStep before after) : after.offset.val ≤ after.bytes.length := by
  simpa [transition.bytes_eq] using transition.in_bounds

/-- The returned cursors belong to the actual generated calls. -/
def AcceptedState (term : core.Term) (bytes : Slice U8) : Prop :=
  ∃ parsed finished,
    check.Cursor.term { bytes, offset := 0#usize } term =
      ok (Aeneas.Std.core.result.Result.Ok (), parsed) ∧
    check.Cursor.whitespace parsed = ok finished ∧
    finished.offset = Slice.len bytes

end Vav.Checker

/-- info: 'Vav.Checker.CursorStep.trans' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.Checker.CursorStep.trans

/-- info: 'Vav.Checker.CursorStep.refl' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.Checker.CursorStep.refl

/-- info: 'Vav.Checker.CursorStep.returned_bound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.Checker.CursorStep.returned_bound
