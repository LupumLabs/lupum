import Vav.Checker.Lexical

namespace Vav.Checker

open Aeneas Aeneas.Std Result WP vav_core

private theorem prefix_snoc {bytes : List U8} {start count middle afterOpen finish : Nat}
    (spelled : IndexPrefix bytes start count middle)
    (opened : Lexes bytes middle [40#u8] afterOpen)
    (named : Lexes bytes afterOpen [102#u8, 115#u8, 117#u8, 99#u8] finish) :
    IndexPrefix bytes start (count + 1) finish := by
  induction count generalizing start with
  | zero =>
    simp only [IndexPrefix] at spelled
    subst middle
    exact ⟨afterOpen, finish, opened, named, rfl⟩
  | succ count induction =>
    obtain ⟨first, second, opening, constructorSpelling, rest⟩ := spelled
    exact ⟨first, second, opening, constructorSpelling, induction rest⟩

theorem index_prefix_spells (cursor : check.Cursor) (index : Usize)
    (bounded : cursor.offset.val ≤ cursor.bytes.length) :
    check.Cursor.index_loop0 cursor.bytes cursor.offset index (.Ok ())
      ⦃ (bytes, offset, result) => CursorStep cursor { bytes, offset } ∧
        (result = .Ok () → IndexPrefix cursor.bytes.val cursor.offset.val index.val offset.val) ⦄ := by
  unfold check.Cursor.index_loop0
  apply loop.spec_decr_nat (fun (_, _, count, _) => count.val)
    (fun (bytes, offset, count, outcome) => CursorStep cursor { bytes, offset } ∧
      count.val ≤ index.val ∧ (outcome = .Ok () →
        IndexPrefix cursor.bytes.val cursor.offset.val (index.val - count.val) offset.val))
  · rintro ⟨bytes, offset, count, outcome⟩ ⟨transition, countBound, spelled⟩
    dsimp only at transition countBound spelled ⊢
    unfold check.Cursor.index_loop0.body
    split
    · cases hOutcome : outcome <;>
        simp only [core.result.Result.is_ok, lift, bind_tc_ok, Bool.false_eq_true, ↓reduceIte]
      · have before := spelled hOutcome
        step with expect_step { bytes, offset } _ _ transition.returned_bound
          as ⟨result, first, firstStep, opens⟩
        have fromStart := transition.trans firstStep
        cases hResult : result <;> simp only [bind_tc_ok]
        · have opened := opens hResult
          step with expect_step first _ _ firstStep.returned_bound
            as ⟨second, secondStep, names⟩
          obtain ⟨secondResult, finish⟩ := second
          simp only [Aeneas.Std.uncurry, bind_tc_ok]
          step as ⟨decreased, countDown, _⟩
          refine ⟨fromStart.trans secondStep, by scalar_tac, ?_, by scalar_tac⟩
          intro accepted
          have named := names accepted
          have preserved : bytes = cursor.bytes := transition.bytes_eq
          simp only [firstStep.bytes_eq, preserved, Array.to_slice, Array.make] at opened named
          have extended := prefix_snoc before opened named
          have counts : index.val - decreased.val = (index.val - count.val) + 1 := by scalar_tac
          simpa only [counts] using extended
        · step as ⟨decreased, countDown, _⟩
          exact ⟨fromStart, by scalar_tac, by simp, by scalar_tac⟩
      · exact ⟨transition, by simp⟩
    · refine ⟨transition, ?_⟩
      intro accepted
      have zero : count.val = 0 := by scalar_tac
      simpa only [zero, Nat.sub_zero] using spelled accepted
  · exact ⟨CursorStep.refl cursor bounded, le_rfl, by intro; simp only [Nat.sub_self, IndexPrefix]⟩

theorem index_prefix_complete (cursor : check.Cursor) (index finish : Usize)
    (spelling : IndexPrefix cursor.bytes.val cursor.offset.val index.val finish.val) :
    check.Cursor.index_loop0 cursor.bytes cursor.offset index (.Ok ()) ⦃ result =>
      result = (cursor.bytes, finish, .Ok ()) ⦄ := by
  unfold check.Cursor.index_loop0
  apply loop.spec_decr_nat (fun (_, _, count, _) => count.val)
    (fun (bytes, offset, count, outcome) => bytes = cursor.bytes ∧ outcome = .Ok () ∧
      IndexPrefix cursor.bytes.val offset.val count.val finish.val)
  · rintro ⟨bytes, offset, count, outcome⟩ ⟨sameBytes, sameOutcome, spelled⟩
    dsimp only at sameBytes sameOutcome spelled ⊢
    rw [sameBytes, sameOutcome]
    unfold check.Cursor.index_loop0.body
    split
    · simp only [core.result.Result.is_ok, lift, bind_tc_ok, ↓reduceIte]
      obtain ⟨remaining, countValue⟩ := Nat.exists_eq_succ_of_ne_zero (show count.val ≠ 0 by scalar_tac)
      rw [countValue, IndexPrefix] at spelled
      obtain ⟨afterOpen, afterSucc, opened, named, rest⟩ := spelled
      let openOffset := Usize.ofNatCore afterOpen (by have := opened.bounds.2; scalar_tac)
      let succOffset := Usize.ofNatCore afterSucc (by have := named.bounds.2; scalar_tac)
      step with expect_complete { bytes := cursor.bytes, offset }
        (Array.to_slice (Array.make 1#usize [40#u8])) .Parameter openOffset
        (by simpa only [openOffset, Usize.ofNatCore_val_eq, Array.to_slice, Array.make] using opened)
        as ⟨result, after, exactResult⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj exactResult
      step with expect_complete { bytes := cursor.bytes, offset := openOffset }
        (Array.to_slice (Array.make 4#usize [102#u8, 115#u8, 117#u8, 99#u8])) .Parameter succOffset
        (by simpa only [openOffset, succOffset, Usize.ofNatCore_val_eq, Array.to_slice, Array.make] using named)
        as ⟨second, exactResult⟩
      simp only [exactResult, Aeneas.Std.uncurry, bind_tc_ok]
      step as ⟨decreased, countDown, _⟩
      refine ⟨?_, by scalar_tac⟩
      have counts : decreased.val = remaining := by scalar_tac
      simpa only [counts, succOffset, Usize.ofNatCore_val_eq] using rest
    · have zero : count.val = 0 := by scalar_tac
      simp only [zero, IndexPrefix] at spelled
      have endpoint : offset = finish := by scalar_tac
      simp only [spec_ok, endpoint]
  · exact ⟨rfl, rfl, spelling⟩

theorem index_suffix_spells (cursor : check.Cursor) (index : Usize)
    (bounded : cursor.offset.val ≤ cursor.bytes.length) :
    check.Cursor.index_loop1 cursor index (.Ok ()) ⦃ (bytes, offset, result) =>
      CursorStep cursor { bytes, offset } ∧
        (result = .Ok () → IndexSuffix cursor.bytes.val cursor.offset.val index.val offset.val) ⦄ := by
  unfold check.Cursor.index_loop1
  apply loop.spec_decr_nat (fun (_, count, _) => count.val)
    (fun (next, count, outcome) => CursorStep cursor next ∧ count.val ≤ index.val ∧
      (outcome = .Ok () →
        IndexSuffix cursor.bytes.val cursor.offset.val (index.val - count.val) next.offset.val))
  · rintro ⟨next, count, outcome⟩ ⟨transition, countBound, suffix⟩
    dsimp only at transition countBound suffix ⊢
    unfold check.Cursor.index_loop1.body
    split
    · cases hOutcome : outcome <;>
        simp only [core.result.Result.is_ok, lift, bind_tc_ok, Bool.false_eq_true, ↓reduceIte]
      · have spelled := suffix hOutcome
        step with expect_step next _ _ transition.returned_bound
          as ⟨result, finish, advanced, closes⟩
        step as ⟨decreased, countDown, _⟩
        refine ⟨transition.trans advanced, by scalar_tac, ?_, by scalar_tac⟩
        intro accepted
        have closed := closes accepted
        rw [transition.bytes_eq] at closed
        have extended := spelled.snoc closed
        have counts : index.val - decreased.val = (index.val - count.val) + 1 := by scalar_tac
        simpa only [counts] using extended
      · exact ⟨transition, by simp⟩
    · refine ⟨transition, ?_⟩
      intro accepted
      have zero : count.val = 0 := by scalar_tac
      simpa only [zero, Nat.sub_zero] using suffix accepted
  · exact ⟨CursorStep.refl cursor bounded, le_rfl, by intro; simp only [Nat.sub_self, IndexSuffix]⟩

theorem index_suffix_complete (cursor : check.Cursor) (index finish : Usize)
    (spelling : IndexSuffix cursor.bytes.val cursor.offset.val index.val finish.val) :
    check.Cursor.index_loop1 cursor index (.Ok ()) ⦃ result =>
      result = (cursor.bytes, finish, .Ok ()) ⦄ := by
  unfold check.Cursor.index_loop1
  apply loop.spec_decr_nat (fun (_, count, _) => count.val)
    (fun (next, count, outcome) => next.bytes = cursor.bytes ∧ outcome = .Ok () ∧
      IndexSuffix cursor.bytes.val next.offset.val count.val finish.val)
  · rintro ⟨next, count, outcome⟩ ⟨sameBytes, sameOutcome, suffix⟩
    dsimp only at sameBytes sameOutcome suffix ⊢
    rw [sameOutcome]
    unfold check.Cursor.index_loop1.body
    split
    · simp only [core.result.Result.is_ok, lift, bind_tc_ok, ↓reduceIte]
      obtain ⟨remaining, countValue⟩ := Nat.exists_eq_succ_of_ne_zero (show count.val ≠ 0 by scalar_tac)
      rw [countValue, IndexSuffix] at suffix
      obtain ⟨afterClose, closed, rest⟩ := suffix
      let offset := Usize.ofNatCore afterClose (by have := closed.bounds.2; scalar_tac)
      step with expect_complete next (Array.to_slice (Array.make 1#usize [41#u8])) .Parameter offset
        (by simpa only [sameBytes, offset, Usize.ofNatCore_val_eq, Array.to_slice, Array.make] using closed)
        as ⟨result, after, exactResult⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj exactResult
      step as ⟨decreased, countDown, _⟩
      refine ⟨sameBytes, ?_, by scalar_tac⟩
      have counts : decreased.val = remaining := by scalar_tac
      simpa only [counts, offset, Usize.ofNatCore_val_eq] using rest
    · have zero : count.val = 0 := by scalar_tac
      simp only [zero, IndexSuffix] at suffix
      have endpoint : next.offset = finish := by scalar_tac
      simp only [spec_ok, sameBytes, endpoint]
  · exact ⟨rfl, rfl, spelling⟩

theorem index_spells (cursor : check.Cursor) (index : Usize)
    (bounded : cursor.offset.val ≤ cursor.bytes.length) :
    check.Cursor.index cursor index ⦃ result => CursorStep cursor result.2 ∧
      (result.1 = .Ok () →
        IndexSpells cursor.bytes.val cursor.offset.val index.val result.2.offset.val) ⦄ := by
  unfold check.Cursor.index
  step with index_prefix_spells cursor index bounded
    as ⟨bytes, offset, result, prefixStep, successors⟩
  cases hResult : result <;>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, lift,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  · have opened := successors hResult
    step with expect_step { bytes, offset } _ _ prefixStep.returned_bound
      as ⟨result, afterZero, zeroStep, zero⟩
    have fromStart := prefixStep.trans zeroStep
    cases hResult : result <;> simp only [bind_tc_ok]
    · have marked := zero hResult
      step with index_suffix_spells afterZero index zeroStep.returned_bound
        as ⟨finishedBytes, finish, result, suffixStep, closes⟩
      refine ⟨fromStart.trans suffixStep, ?_⟩
      intro accepted
      have closed := closes accepted
      have preserved : bytes = cursor.bytes := prefixStep.bytes_eq
      simp only [zeroStep.bytes_eq, preserved, Array.to_slice, Array.make] at marked closed
      exact ⟨offset.val, afterZero.offset.val, opened, marked, closed⟩
    · exact ⟨fromStart, by simp⟩
  · exact ⟨prefixStep, by simp⟩

theorem index_complete (cursor : check.Cursor) (index finish : Usize)
    (spelling : IndexSpells cursor.bytes.val cursor.offset.val index.val finish.val) :
    check.Cursor.index cursor index ⦃ result =>
      result = (.Ok (), { bytes := cursor.bytes, offset := finish }) ⦄ := by
  obtain ⟨afterPrefix, afterZero, successors, zero, closes⟩ := spelling
  let prefixOffset := Usize.ofNatCore afterPrefix
    (by have := zero.bounds.1; have := zero.bounds.2; scalar_tac)
  let zeroOffset := Usize.ofNatCore afterZero (by have := zero.bounds.2; scalar_tac)
  unfold check.Cursor.index
  step with index_prefix_complete cursor index prefixOffset
    (by simpa only [prefixOffset, Usize.ofNatCore_val_eq] using successors)
    as ⟨bytes, offset, result, exactResult⟩
  obtain ⟨rfl, rfl, rfl⟩ := by simpa only [Prod.mk.injEq] using exactResult
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, lift]
  step with expect_complete { bytes := cursor.bytes, offset := prefixOffset }
    (Array.to_slice (Array.make 5#usize [102#u8, 122#u8, 101#u8, 114#u8, 111#u8])) .Parameter zeroOffset
    (by simpa only [prefixOffset, zeroOffset, Usize.ofNatCore_val_eq, Array.to_slice, Array.make] using zero)
    as ⟨result, after, exactResult⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj exactResult
  simp only [bind_tc_ok]
  step with index_suffix_complete { bytes := cursor.bytes, offset := zeroOffset } index finish
    (by simpa only [zeroOffset, Usize.ofNatCore_val_eq] using closes)
    as ⟨bytes, offset, result, exactResult⟩
  obtain ⟨rfl, rfl, rfl⟩ := by simpa only [Prod.mk.injEq] using exactResult
  exact ⟨rfl, rfl⟩

theorem index_accepts_iff (cursor : check.Cursor) (index finish : Usize)
    (bounded : cursor.offset.val ≤ cursor.bytes.length) :
    check.Cursor.index cursor index =
      ok (.Ok (), { bytes := cursor.bytes, offset := finish }) ↔
      IndexSpells cursor.bytes.val cursor.offset.val index.val finish.val := by
  constructor
  · intro accepted
    obtain ⟨actual, returned, _, spelling⟩ := spec_imp_exists (index_spells cursor index bounded)
    rw [accepted] at returned
    cases returned
    exact spelling rfl
  · intro spelling
    obtain ⟨actual, returned, exactResult⟩ := spec_imp_exists (index_complete cursor index finish spelling)
    simpa only [exactResult] using returned

end Vav.Checker

/-- info: 'Vav.Checker.index_prefix_spells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Checker.index_prefix_spells

/-- info: 'Vav.Checker.index_prefix_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Checker.index_prefix_complete

/-- info: 'Vav.Checker.index_suffix_spells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Checker.index_suffix_spells

/-- info: 'Vav.Checker.index_suffix_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Checker.index_suffix_complete

/-- info: 'Vav.Checker.index_spells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Checker.index_spells

/-- info: 'Vav.Checker.index_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Checker.index_complete

/-- info: 'Vav.Checker.index_accepts_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Checker.index_accepts_iff
