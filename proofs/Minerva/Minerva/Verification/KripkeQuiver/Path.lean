import Minerva.Verification.KripkeQuiver.Basic
import Kripke.Funs
import MinervaOrder.Spine

/-! Successful admission retains the exact occurrence word, including parallel arrows and cycles. -/

namespace Minerva.Verification.KripkeQuiver

open Aeneas Aeneas.Std Result ControlFlow WP
open minerva MinervaOrder.Spine


/-- Arrow indices name occurrences, independently of equal vertex or action labels. -/
def incidenceSystem (incidences : List potentia.quiver.Incidence) : LTS Std.Usize Std.Usize :=
  ⟨fun source arrow target => ∃ h : arrow.val < incidences.length,
    incidences[arrow.val].source = source ∧ incidences[arrow.val].target = target⟩

/-- Successful slicing exposes exactly the stored prefix, independently of admission. -/
theorem arrow_indices_success {T : Type} {V A CAP : Std.Usize}
    (path : potentia.path.Path T V A CAP) (indices : Slice Std.Usize)
    (returned : potentia.path.Path.arrow_indices path = ok indices) :
    indices.val = path.word.val.take path.length.val := by
  unfold potentia.path.Path.arrow_indices at returned
  rw [Array.index_SliceIndexRangeToUsizeSlice] at returned
  unfold core.slice.index.SliceIndexRangeToUsizeSlice.index at returned
  split at returned
  · cases returned
    simp [Array.to_slice, List.slice]
  · simp at returned

private abbrev WordIter :=
  core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Std.Usize)

private structure AdmittedPrefix {CAP : Std.Usize}
    (incidences : List potentia.quiver.Incidence) (source : Std.Usize)
    (word : Slice Std.Usize) (iter : WordIter) (indices : Array Std.Usize CAP)
    (target : Std.Usize) : Prop where
  slice : iter.iter.slice = word
  position : iter.count.val = iter.iter.i
  bound : iter.iter.i ≤ word.val.length
  copied : indices.val.take iter.iter.i = word.val.take iter.iter.i
  path : (incidenceSystem incidences).Path (word.val.take iter.iter.i) source target

private theorem enumerate_next (iter : WordIter) (word : Slice Std.Usize)
    (slice : iter.iter.slice = word) (position : iter.count.val = iter.iter.i)
    (before : iter.iter.i < word.val.length) :
    ∃ count, count.val = iter.iter.i + 1 ∧
      core.iter.adapters.enumerate.IteratorEnumerate.next
        (core.iter.traits.iterator.IteratorSliceIter Std.Usize) iter =
        ok (some (iter.count, word.val[iter.iter.i]),
          ⟨⟨word, iter.iter.i + 1⟩, count⟩) := by
  have bound := word.property
  obtain ⟨count, added, value⟩ := spec_imp_exists
    (Std.Usize.add_spec (x := iter.count) (y := 1#usize) (by scalar_tac))
  refine ⟨count, by scalar_tac, ?_⟩
  simp [core.iter.adapters.enumerate.IteratorEnumerate.next,
    core.slice.iter.IteratorSliceIter.next, slice, before, added]

private theorem admit_body {A CAP : Std.Usize}
    (incidences : Array potentia.quiver.Incidence A) (source : Std.Usize)
    (word : Slice Std.Usize) (capacity : word.val.length ≤ CAP.val)
    (iter : WordIter) (indices : Array Std.Usize CAP) (target : Std.Usize)
    (valid : AdmittedPrefix incidences.val source word iter indices target) :
    Returns (potentia.path.Path.admit_word_loop.body incidences iter indices target)
      (fun result => match result with
        | .cont (iter, indices, target) =>
            AdmittedPrefix incidences.val source word iter indices target
        | .done (.Err _) => True
        | .done (.Ok (indices, target)) =>
            indices.val.take word.val.length = word.val ∧
              (incidenceSystem incidences.val).Path word.val source target) := by
  unfold potentia.path.Path.admit_word_loop.body
  by_cases before : iter.iter.i < word.val.length
  · obtain ⟨count, countValue, next⟩ := enumerate_next iter word valid.slice valid.position before
    rw [next]
    simp only [bind_tc_ok]
    dsimp! only
    simp only [lift, bind_tc_ok, core.slice.Slice.get,
      core.slice.index.Usize.get,
      Array.to_slice]
    cases lookup : incidences.val[(word.val[iter.iter.i]).val]? with
    | none =>
      simp [Returns, core.option.Option.ok_or,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from]
    | some incidence =>
      obtain ⟨arrowBound, incidenceEq⟩ := List.getElem?_eq_some_iff.mp lookup
      simp only [core.option.Option.ok_or, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTry.branch,
        potentia.quiver.Incidence.impl.source]
      split
      · simp [Returns]
      · rename_i connected
        have connected' : incidence.source = target :=
          UScalar.eq_of_val_eq (by simpa using connected)
        have indexBound : iter.count.val < indices.val.length := by
          have := indices.property
          have := valid.position
          omega
        obtain ⟨updated, update, updateEq⟩ := spec_imp_exists
          (Array.update_spec indices iter.count (word.val[iter.iter.i]) (by simpa using indexBound))
        rw [update]
        simp only [bind_tc_ok, potentia.quiver.Incidence.impl.target]
        simp only [returns_ok]
        have updatedPrefix : updated.val.take (iter.iter.i + 1) =
            word.val.take (iter.iter.i + 1) := by
          rw [updateEq]
          change (indices.val.set iter.count.val (word.val[iter.iter.i])).take _ = _
          rw [valid.position, List.take_succ_eq_append_getElem (by simp; omega),
            List.take_set_of_le (le_refl _), List.getElem_set_self]
          rw [valid.copied, ← List.take_succ_eq_append_getElem before]
        refine ⟨rfl, countValue, by dsimp only; omega, updatedPrefix, ?_⟩
        rw [List.take_succ_eq_append_getElem before]
        apply valid.path.snoc
        exact ⟨arrowBound, by rw [incidenceEq]; exact connected', by rw [incidenceEq]⟩
  · have endPosition : iter.iter.i = word.val.length := by have := valid.bound; omega
    simp only [core.iter.adapters.enumerate.IteratorEnumerate.next,
        core.slice.iter.IteratorSliceIter.next, valid.slice, Slice.len_val,
      before, ↓reduceDIte, bind_tc_ok]
    dsimp! only
    simp only [returns_ok]
    exact ⟨by simpa [endPosition] using valid.copied,
      by simpa [endPosition] using valid.path⟩

/-- The generated loop copies every position and checks incidence in forward order. -/
theorem admit_word_success (T : Type) (V : Std.Usize) {A : Std.Usize} (CAP : Std.Usize)
    (incidences : Array potentia.quiver.Incidence A) (source : Std.Usize)
    (word : Slice Std.Usize) (capacity : word.val.length ≤ CAP.val)
    (indices : Array Std.Usize CAP) (target : Std.Usize)
    (accepted : potentia.path.Path.admit_word T V CAP incidences source word =
      ok (.Ok (indices, target))) :
    indices.val.take word.val.length = word.val ∧
      (incidenceSystem incidences.val).Path word.val source target := by
  let initial : WordIter := ⟨⟨word, 0⟩, 0#usize⟩
  have valid : AdmittedPrefix incidences.val source word initial (Array.repeat CAP 0#usize) source :=
    ⟨rfl, rfl, by simp [initial], by simp [initial], by simp [initial]; exact LTS.Path.nil source⟩
  have invariant := returns_loop
    (fun state : WordIter × Array Std.Usize CAP × Std.Usize =>
      potentia.path.Path.admit_word_loop.body incidences state.1 state.2.1 state.2.2)
    (fun state => AdmittedPrefix incidences.val source word state.1 state.2.1 state.2.2)
    (fun result => match result with
      | .Err _ => True
      | .Ok (indices, target) => indices.val.take word.val.length = word.val ∧
          (incidenceSystem incidences.val).Path word.val source target)
    (by
      rintro ⟨iter, indices, target⟩ valid result returned
      have preserved := admit_body incidences source word capacity iter indices target valid result returned
      cases result with
      | cont next => rcases next with ⟨iter, indices, target⟩; exact preserved
      | done value => cases value with
        | Err error => exact preserved
        | Ok value => rcases value with ⟨indices, target⟩; exact preserved)
    (initial, Array.repeat CAP 0#usize, source) valid
  apply invariant (.Ok (indices, target))
  simpa [potentia.path.Path.admit_word, potentia.path.Path.admit_word_loop,
    core.slice.Slice.iter, core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,
    initial] using accepted

/-- Success binds the path to its input carrier, source, length, and complete occurrence word. -/
theorem path_new_success {T : Type} {V A : Std.Usize} (CAP : Std.Usize)
    (quiver : potentia.quiver.Quiv T V A) (source : Std.Usize)
    (word : Slice Std.Usize) (path : potentia.path.Path T V A CAP)
    (accepted : potentia.path.Path.new CAP quiver source word = ok (.Ok path)) :
    path.quiv = quiver ∧ path.source = source ∧ source.val < V.val ∧
      path.length = Slice.len word ∧ path.length.val ≤ CAP.val ∧
      path.word.val.take path.length.val = word.val ∧
      (incidenceSystem quiver.arrows.val).Path word.val source path.target := by
  unfold potentia.path.Path.new at accepted
  split at accepted
  · simp at accepted
  · rename_i sourceBound
    simp only [potentia.path.Path.check_capacity] at accepted
    split at accepted
    · simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from] at accepted
    · rename_i capacity
      simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
        potentia.quiver.Quiv.incidences] at accepted
      cases run : potentia.path.Path.admit_word T V CAP quiver.arrows source word with
      | fail error => simp [run] at accepted
      | div => simp [run] at accepted
      | ok result =>
        cases result with
        | Err error =>
          simp [run,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            core.convert.FromSame.from] at accepted
        | Ok result =>
          rcases result with ⟨indices, target⟩
          simp only [run, bind_tc_ok] at accepted
          dsimp! only at accepted
          simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at accepted
          subst path
          have capacity' : word.val.length ≤ CAP.val := by simpa using capacity
          have retained := admit_word_success T V CAP quiver.arrows source word capacity' indices target run
          exact ⟨rfl, rfl, by simpa using sourceBound, rfl, capacity', retained⟩

end Minerva.Verification.KripkeQuiver

/-- info: 'Minerva.Verification.KripkeQuiver.arrow_indices_success' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.arrow_indices_success

/-- info: 'Minerva.Verification.KripkeQuiver.admit_word_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.admit_word_success
/-- info: 'Minerva.Verification.KripkeQuiver.path_new_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.path_new_success
