import Vav.Checker.Proofs

namespace Vav.Checker

open Aeneas Aeneas.Std Result WP vav_core

theorem whitespace_bounds (bytes : Slice U8) (start : Usize)
    (bounded : start.val ≤ bytes.length) :
    check.Cursor.whitespace_loop bytes start ⦃ finish =>
      start.val ≤ finish.val ∧ finish.val ≤ bytes.length ⦄ := by
  unfold check.Cursor.whitespace_loop
  apply loop.spec_decr_nat (fun offset => bytes.length - offset.val)
    (fun offset => start.val ≤ offset.val ∧ offset.val ≤ bytes.length)
  · intro offset bounds
    rw [check.Cursor.whitespace_loop.body]
    split
    · step as ⟨byte, value⟩
      rw [whitespace_exact]
      simp only [bind_tc_ok]
      split
      · step as ⟨next, advance⟩
        scalar_tac
      · exact bounds
    · exact bounds
  · exact ⟨le_rfl, bounded⟩

theorem whitespace_cursor (cursor : check.Cursor)
    (bounded : cursor.offset.val ≤ cursor.bytes.length) :
    check.Cursor.whitespace cursor ⦃ result => CursorStep cursor result ⦄ := by
  unfold check.Cursor.whitespace
  step with whitespace_bounds cursor.bytes cursor.offset bounded as ⟨finish, lower, upper⟩
  exact ⟨rfl, lower, upper⟩

theorem token_bounds (bytes : Slice U8) (start : Usize)
    (bounded : start.val ≤ bytes.length) :
    check.Cursor.expect_loop0 bytes start ⦃ finish =>
      start.val ≤ finish.val ∧ finish.val ≤ bytes.length ⦄ := by
  unfold check.Cursor.expect_loop0
  apply loop.spec_decr_nat (fun offset => bytes.length - offset.val)
    (fun offset => start.val ≤ offset.val ∧ offset.val ≤ bytes.length)
  · intro offset bounds
    rw [check.Cursor.expect_loop0.body]
    split
    · step as ⟨byte, value⟩
      split
      · split
        · step as ⟨next, advance⟩
          scalar_tac
        · exact bounds
      · exact bounds
    · exact bounds
  · exact ⟨le_rfl, bounded⟩

private theorem token_bounds1 (bytes : Slice U8) (start : Usize)
    (bounded : start.val ≤ bytes.length) :
    check.Cursor.expect_loop1 bytes start ⦃ finish =>
      start.val ≤ finish.val ∧ finish.val ≤ bytes.length ⦄ :=
  token_bounds bytes start bounded

private theorem token_bounds2 (bytes : Slice U8) (start : Usize)
    (bounded : start.val ≤ bytes.length) :
    check.Cursor.expect_loop2 bytes start ⦃ finish =>
      start.val ≤ finish.val ∧ finish.val ≤ bytes.length ⦄ :=
  token_bounds bytes start bounded

private theorem token_bounds3 (bytes : Slice U8) (start : Usize)
    (bounded : start.val ≤ bytes.length) :
    check.Cursor.expect_loop3 bytes start ⦃ finish =>
      start.val ≤ finish.val ∧ finish.val ≤ bytes.length ⦄ :=
  token_bounds bytes start bounded

@[step]
theorem peek_spec (bytes : Slice U8) (offset : Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8) bytes offset
      ⦃ result => result = bytes.val[offset.val]? ∧
        (result.isSome → offset.val < bytes.length) ⦄ := by
  simp [core.slice.Slice.get]

@[step]
theorem bytes_ne_spec (left right : Slice U8) :
    core.cmp.impls.PartialEqShared.ne
      (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) left right
      ⦃ result => result ↔ left ≠ right ⦄ := by
  apply core.cmp.PartialEq.ne.default.spec
  apply core.slice.cmp.PartialEqSlice.eq_homo_spec
  intro left right
  simp

attribute [local step] whitespace_cursor token_bounds token_bounds1 token_bounds2 token_bounds3

set_option maxHeartbeats 1000000 in
theorem expect_cursor (cursor : check.Cursor) (expected : Slice U8)
    (kind : check.EncodingErrorKind) (bounded : cursor.offset.val ≤ cursor.bytes.length) :
    check.Cursor.expect cursor expected kind ⦃ result => CursorStep cursor result.2 ⦄ := by
  unfold check.Cursor.expect
  step with whitespace_cursor cursor bounded as ⟨next, transition⟩
  obtain ⟨preserved, lower, upper⟩ := transition
  have nextBounded : next.offset.val ≤ next.bytes.length := by simpa [preserved] using upper
  simp only [check.EncodingError.new, bind_tc_ok]
  repeat' first | step | split
  all_goals simp_all only [Bool.false_eq_true]
  all_goals first
    | exact ⟨preserved, lower, upper⟩
    | (constructor <;> first | exact preserved | scalar_tac)

end Vav.Checker

/-- info: 'Vav.Checker.whitespace_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Checker.whitespace_bounds
/-- info: 'Vav.Checker.whitespace_cursor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Checker.whitespace_cursor
/-- info: 'Vav.Checker.token_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Checker.token_bounds
/-- info: 'Vav.Checker.expect_cursor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Checker.expect_cursor

/-- info: 'Vav.Checker.peek_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Checker.peek_spec
/-- info: 'Vav.Checker.bytes_ne_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Checker.bytes_ne_spec
