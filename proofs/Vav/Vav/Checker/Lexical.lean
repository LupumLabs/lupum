import Vav.Checker.Scanners
import ResultModel

namespace Vav.Checker

open Aeneas Aeneas.Std Result WP vav_core

private theorem run_positive {bytes : List U8} {start finish : Nat} {byte : U8}
    (run : MaximalRun IsLowercase bytes start finish)
    (first : bytes[start]? = some byte) (accepted : IsLowercase byte) : start < finish := by
  obtain ⟨bound, value⟩ := List.getElem?_eq_some_iff.mp first
  by_contra empty
  have : finish = start := by have := run.lower; omega
  subst finish
  exact run.stopped bound (by simpa only [value] using accepted)

private theorem closing_bytes (expected : Slice U8) (length : expected.len = 1#usize)
    (head : expected.val[0]'(by scalar_tac) = 41#u8) : expected.val = [41#u8] := by
  apply List.ext_getElem
  · scalar_tac
  · intro index bounded singleton
    have : index = 0 := by simpa using singleton
    subst index
    exact head

private theorem token_run1 (bytes : Slice U8) (start : Usize)
    (bounded : start.val ≤ bytes.length) :
    check.Cursor.expect_loop1 bytes start ⦃ finish =>
      MaximalRun IsLowercase bytes.val start.val finish.val ⦄ :=
  token_run bytes start bounded

private theorem token_run2 (bytes : Slice U8) (start : Usize)
    (bounded : start.val ≤ bytes.length) :
    check.Cursor.expect_loop2 bytes start ⦃ finish =>
      MaximalRun IsLowercase bytes.val start.val finish.val ⦄ :=
  token_run bytes start bounded

private theorem token_run3 (bytes : Slice U8) (start : Usize)
    (bounded : start.val ≤ bytes.length) :
    check.Cursor.expect_loop3 bytes start ⦃ finish =>
      MaximalRun IsLowercase bytes.val start.val finish.val ⦄ :=
  token_run bytes start bounded

attribute [local step] token_run token_run1 token_run2 token_run3

set_option maxHeartbeats 1000000 in
theorem expect_lexes (cursor : check.Cursor) (expected : Slice U8)
    (kind : check.EncodingErrorKind) (bounded : cursor.offset.val ≤ cursor.bytes.length) :
    check.Cursor.expect cursor expected kind ⦃ result => result.1 = .Ok () →
      Lexes cursor.bytes.val cursor.offset.val expected.val result.2.offset.val ⦄ := by
  unfold check.Cursor.expect
  step with whitespace_cursor_run cursor bounded as ⟨next, preserved, skipped⟩
  have lower := skipped.lower
  have upper := skipped.upper
  have nextBounded : next.offset.val ≤ next.bytes.length := by simpa only [preserved] using upper
  simp only [check.EncodingError.new, bind_tc_ok]
  repeat' first | step | split
  all_goals try simp only [spec_ok, reduceCtorEq, true_implies, false_implies]
  all_goals simp_all only [Bool.false_eq_true]
  all_goals try (solve | assumption | simp_all)
  all_goals try (solve
    | have lower := (‹MaximalRun IsLowercase _ _ _›).lower; scalar_tac
    | have upper := (‹MaximalRun IsLowercase _ _ _›).upper; scalar_tac)
  all_goals refine ⟨_, skipped, ?_, ?_⟩
  all_goals first
    | (unfold Separated
       solve
       | (left; scalar_tac)
       | (right; left; scalar_tac)
       | (right; right; left
          apply List.getElem?_eq_some_iff.mpr
          exact ⟨by scalar_tac, by scalar_tac⟩)
       | (right; right; right
          exact closing_bytes expected ‹expected.len = 1#usize›
            (by simpa only [decide_eq_true_eq] using ‹decide _ = true›)))
    | skip
  all_goals try (refine AtomSpan.mk ?_ ?_ ?_ ?_)
  all_goals try (solve
    | scalar_tac
    | exact (‹MaximalRun IsLowercase _ _ _›).upper
    | exact run_positive ‹MaximalRun IsLowercase _ _ _› (Eq.symm ‹some _ = _›)
        ⟨by assumption, by assumption⟩
    | simp_all
    | exact Or.inr ‹MaximalRun IsLowercase _ _ _›
    | (left; constructor; scalar_tac; first | (left; symm; assumption) | (right; symm; assumption)))

private theorem atom_head {bytes expected : List U8} {start finish : Nat}
    (atom : AtomSpan bytes start finish expected) :
    bytes[start]? = some 40#u8 ∨ bytes[start]? = some 41#u8 ∨
      ∃ byte, bytes[start]? = some byte ∧ IsLowercase byte := by
  rcases atom.shape with ⟨_, opening | closing⟩ | word
  · exact Or.inl opening
  · exact Or.inr (Or.inl closing)
  · exact Or.inr (Or.inr ⟨bytes[start]'(atom.positive.trans_le atom.bounded),
      List.getElem?_eq_getElem _, word.inside start le_rfl atom.positive⟩)

private theorem atom_punctuation {bytes expected : List U8} {start finish : Nat}
    (atom : AtomSpan bytes start finish expected)
    (head : bytes[start]? = some 40#u8 ∨ bytes[start]? = some 41#u8) :
    finish = start + 1 := by
  rcases atom.shape with ⟨endpoint, _⟩ | word
  · exact endpoint
  · have lower := word.inside start le_rfl atom.positive
    rcases head with head | head
    all_goals
      obtain ⟨bound, value⟩ := List.getElem?_eq_some_iff.mp head
      simp only [IsLowercase, value] at lower
      scalar_tac

private theorem atom_word {bytes expected : List U8} {start finish : Nat} {byte : U8}
    (atom : AtomSpan bytes start finish expected) (head : bytes[start]? = some byte)
    (lower : IsLowercase byte) : MaximalRun IsLowercase bytes start finish := by
  rcases atom.shape with ⟨_, opening | closing⟩ | word
  · rw [head] at opening
    have : byte = 40#u8 := Option.some.inj opening
    simp only [IsLowercase, this] at lower
    scalar_tac
  · rw [head] at closing
    have : byte = 41#u8 := Option.some.inj closing
    simp only [IsLowercase, this] at lower
    scalar_tac
  · exact word

private theorem atom_byte {bytes expected : List U8} {start finish : Nat} {byte : U8}
    (atom : AtomSpan bytes start finish expected) (looked : bytes[start]? = some byte) :
    byte = 40#u8 ∨ byte = 41#u8 ∨ IsLowercase byte := by
  rcases atom_head atom with opening | closing | ⟨first, value, lower⟩
  · rw [looked] at opening
    exact Or.inl (Option.some.inj opening)
  · rw [looked] at closing
    exact Or.inr (Or.inl (Option.some.inj closing))
  · rw [looked] at value
    cases Option.some.inj value
    exact Or.inr (Or.inr lower)

set_option maxHeartbeats 1000000 in
theorem expect_complete (cursor : check.Cursor) (expected : Slice U8)
    (kind : check.EncodingErrorKind) (finish : Usize)
    (spelling : Lexes cursor.bytes.val cursor.offset.val expected.val finish.val) :
    check.Cursor.expect cursor expected kind ⦃ result =>
      result = (.Ok (), { bytes := cursor.bytes, offset := finish }) ⦄ := by
  obtain ⟨start, whitespace, separated, atom⟩ := spelling
  have bounded : cursor.offset.val ≤ cursor.bytes.length := whitespace.lower.trans whitespace.upper
  unfold check.Cursor.expect
  step with whitespace_cursor_run cursor bounded as ⟨next, preserved, skipped⟩
  have startExact := skipped.unique whitespace
  subst start
  have lower := skipped.lower
  have upper := skipped.upper
  have nextBounded : next.offset.val ≤ next.bytes.length := by simpa only [preserved] using upper
  have positive := atom.positive
  have finishBounded := atom.bounded
  have text := atom.text
  have head := atom_head atom
  have punctuation := atom_punctuation atom
  have word (byte : U8) (value : cursor.bytes.val[next.offset.val]? = some byte)
      (lower : IsLowercase byte) := atom_word atom value lower
  have allowed (byte : U8) (value : cursor.bytes.val[next.offset.val]? = some byte) :=
    atom_byte atom value
  simp only [check.EncodingError.new, bind_tc_ok]
  repeat' first | step | split
  all_goals try simp only [spec_ok, Prod.mk.injEq, check.Cursor.mk.injEq, reduceCtorEq,
    true_and, false_and]
  all_goals simp_all only [Bool.false_eq_true]
  all_goals try (have endpoint := punctuation (by first | (left; symm; assumption) | (right; symm; assumption)))
  all_goals try
    have scanned := ‹MaximalRun IsLowercase _ _ _›
    have maximal := word _ (Eq.symm ‹some _ = _›) ⟨by assumption, by assumption⟩
    have endpoint := scanned.unique maximal
  all_goals try (solve | scalar_tac)
  all_goals try (solve
    | have lower := (‹MaximalRun IsLowercase _ _ _›).lower; scalar_tac
    | have upper := (‹MaximalRun IsLowercase _ _ _›).upper; scalar_tac)
  all_goals try (solve
    | apply ‹_ ≠ expected›
      apply Subtype.ext
      rw [s_post1]
      simpa only [endpoint] using text)
  all_goals try (solve
    | rcases head with opening | closing | ⟨byte, value, lower⟩ <;>
        simp_all only [reduceCtorEq, Option.some.injEq, IsLowercase] <;> scalar_tac)
  all_goals try (solve
    | rcases separated with space | zero | previous | closing
      · scalar_tac
      · scalar_tac
      · obtain ⟨bound, value⟩ := List.getElem?_eq_some_iff.mp previous
        scalar_tac
      · simp_all only [List.getElem_cons_zero]
        scalar_tac)
  all_goals try (solve
    | have valid := allowed _ (Eq.symm ‹some _ = _›)
      rcases valid with opening | closing | lower
      · exact ‹_ = 40#u8 → False› opening
      · exact ‹_ = 41#u8 → False› closing
      · exact ‹¬97#u8 ≤ _› lower.1)

theorem expect_accepts_iff (cursor : check.Cursor) (expected : Slice U8)
    (kind : check.EncodingErrorKind) (finish : Usize)
    (bounded : cursor.offset.val ≤ cursor.bytes.length) :
    check.Cursor.expect cursor expected kind =
      ok (.Ok (), { bytes := cursor.bytes, offset := finish }) ↔
      Lexes cursor.bytes.val cursor.offset.val expected.val finish.val := by
  constructor
  · intro accepted
    obtain ⟨actual, returned, spelling⟩ := spec_imp_exists
      (expect_lexes cursor expected kind bounded)
    rw [accepted] at returned
    cases returned
    exact spelling rfl
  · intro spelling
    obtain ⟨actual, returned, exactResult⟩ := spec_imp_exists
      (expect_complete cursor expected kind finish spelling)
    simpa only [exactResult] using returned

theorem expect_step (cursor : check.Cursor) (expected : Slice U8)
    (kind : check.EncodingErrorKind) (bounded : cursor.offset.val ≤ cursor.bytes.length) :
    check.Cursor.expect cursor expected kind ⦃ result => CursorStep cursor result.2 ∧
      (result.1 = .Ok () → Lexes cursor.bytes.val cursor.offset.val expected.val result.2.offset.val) ⦄ :=
  MinervaExtract.ResultModel.spec_and
    (expect_cursor cursor expected kind bounded) (expect_lexes cursor expected kind bounded)

end Vav.Checker

/-- info: 'Vav.Checker.expect_lexes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Checker.expect_lexes

/-- info: 'Vav.Checker.expect_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Checker.expect_complete

/-- info: 'Vav.Checker.expect_accepts_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Checker.expect_accepts_iff

/-- info: 'Vav.Checker.expect_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Checker.expect_step
