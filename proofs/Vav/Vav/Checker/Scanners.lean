import Vav.Checker.Grammar
import Vav.Checker.Cursor

namespace Vav.Checker

open Aeneas Aeneas.Std Result WP vav_core

private theorem empty_span {accept : U8 → Prop} {bytes : List U8} {start : Nat}
    (bounded : start ≤ bytes.length) : ByteSpan accept bytes start start := by
  exact ⟨le_rfl, bounded, by omega⟩

private theorem extend_span {accept : U8 → Prop} {bytes : List U8} {start finish : Nat}
    (span : ByteSpan accept bytes start finish) (bounded : finish < bytes.length)
    (accepted : accept (bytes[finish]'bounded)) :
    ByteSpan accept bytes start (finish + 1) := by
  refine ⟨by have := span.lower; omega, by omega, ?_⟩
  intro index lower upper
  by_cases before : index < finish
  · exact span.inside index lower before
  · have : index = finish := by omega
    subst index
    exact accepted

theorem whitespace_run (bytes : Slice U8) (start : Usize)
    (bounded : start.val ≤ bytes.length) :
    check.Cursor.whitespace_loop bytes start ⦃ finish =>
      MaximalRun IsWhitespace bytes.val start.val finish.val ⦄ := by
  unfold check.Cursor.whitespace_loop
  apply loop.spec_decr_nat (fun offset => bytes.length - offset.val)
    (fun offset => ByteSpan IsWhitespace bytes.val start.val offset.val)
  · intro offset span
    rw [check.Cursor.whitespace_loop.body]
    split
    · step as ⟨byte, value⟩
      rw [whitespace_exact]
      simp only [bind_tc_ok]
      split
      · step as ⟨next, advance⟩
        constructor
        · have accepted : IsWhitespace byte := by simpa [IsWhitespace] using ‹decide _ = true›
          have extended := extend_span span (by scalar_tac) (by simpa [value] using accepted)
          simpa only [advance] using extended
        · scalar_tac
      · refine ⟨span, ?_⟩
        intro bound
        rw [← value]
        simpa only [IsWhitespace, decide_eq_true_eq] using ‹¬(decide _ = true)›
    · exact ⟨span, by intro bound; scalar_tac⟩
  · exact empty_span bounded

theorem token_run (bytes : Slice U8) (start : Usize)
    (bounded : start.val ≤ bytes.length) :
    check.Cursor.expect_loop0 bytes start ⦃ finish =>
      MaximalRun IsLowercase bytes.val start.val finish.val ⦄ := by
  unfold check.Cursor.expect_loop0
  apply loop.spec_decr_nat (fun offset => bytes.length - offset.val)
    (fun offset => ByteSpan IsLowercase bytes.val start.val offset.val)
  · intro offset span
    rw [check.Cursor.expect_loop0.body]
    split
    · step as ⟨byte, value⟩
      split
      · split
        · step as ⟨next, advance⟩
          constructor
          · have accepted : IsLowercase byte := ⟨by assumption, by assumption⟩
            have extended := extend_span span (by scalar_tac) (by simpa only [value] using accepted)
            simpa only [advance] using extended
          · scalar_tac
        · refine ⟨span, ?_⟩
          intro bound accepted
          have byteAccepted : IsLowercase byte := by simpa only [value] using accepted
          exact ‹¬byte ≤ 122#u8› byteAccepted.2
      · refine ⟨span, ?_⟩
        intro bound accepted
        have byteAccepted : IsLowercase byte := by simpa only [value] using accepted
        exact ‹¬97#u8 ≤ byte› byteAccepted.1
    · exact ⟨span, by intro bound; scalar_tac⟩
  · exact empty_span bounded

theorem whitespace_run_iff (bytes : Slice U8) (start finish : Usize)
    (bounded : start.val ≤ bytes.length) :
    check.Cursor.whitespace_loop bytes start = ok finish ↔
      MaximalRun IsWhitespace bytes.val start.val finish.val := by
  obtain ⟨actual, returned, maximal⟩ := spec_imp_exists (whitespace_run bytes start bounded)
  constructor
  · intro observed
    rw [returned] at observed
    cases observed
    exact maximal
  · intro specified
    have endpoints := maximal.unique specified
    have : actual = finish := by scalar_tac
    simpa only [this] using returned

theorem token_run_iff (bytes : Slice U8) (start finish : Usize)
    (bounded : start.val ≤ bytes.length) :
    check.Cursor.expect_loop0 bytes start = ok finish ↔
      MaximalRun IsLowercase bytes.val start.val finish.val := by
  obtain ⟨actual, returned, maximal⟩ := spec_imp_exists (token_run bytes start bounded)
  constructor
  · intro observed
    rw [returned] at observed
    cases observed
    exact maximal
  · intro specified
    have endpoints := maximal.unique specified
    have : actual = finish := by scalar_tac
    simpa only [this] using returned

theorem whitespace_cursor_run (cursor : check.Cursor)
    (bounded : cursor.offset.val ≤ cursor.bytes.length) :
    check.Cursor.whitespace cursor ⦃ result => result.bytes = cursor.bytes ∧
      MaximalRun IsWhitespace cursor.bytes.val cursor.offset.val result.offset.val ⦄ := by
  unfold check.Cursor.whitespace
  step with whitespace_run cursor.bytes cursor.offset bounded as ⟨finish, maximal⟩
  exact maximal

end Vav.Checker

/-- info: 'Vav.Checker.whitespace_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Checker.whitespace_run
/-- info: 'Vav.Checker.token_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Checker.token_run
/-- info: 'Vav.Checker.whitespace_run_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Checker.whitespace_run_iff
/-- info: 'Vav.Checker.token_run_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Checker.token_run_iff
/-- info: 'Vav.Checker.whitespace_cursor_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Checker.whitespace_cursor_run
