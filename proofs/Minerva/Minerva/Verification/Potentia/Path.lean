import Potentia.Funs
import MinervaOrder.Spine

/-! Admission for the direct Potentia extraction, using the occurrence-path
semantics also used by the separate Kripke lowering. Its generated carriers
are not identified with the Kripke carriers. -/
namespace Minerva.Verification.Potentia
open Aeneas Aeneas.Std Result ControlFlow WP
open MinervaOrder.Spine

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
    spec (potentia.path.Path.admit_word_loop.body incidences iter indices target)
      (fun result => match result with
        | .cont (next, indices, target) =>
            AdmittedPrefix incidences.val source word next indices target ∧
              word.val.length - next.iter.i < word.val.length - iter.iter.i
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
      simp [spec_ok, core.option.Option.ok_or,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from]
    | some incidence =>
      obtain ⟨arrowBound, incidenceEq⟩ := List.getElem?_eq_some_iff.mp lookup
      simp only [core.option.Option.ok_or, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTry.branch,
        potentia.quiver.Incidence.impl.source]
      split
      · simp [spec_ok]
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
        simp only [spec_ok]
        have updatedPrefix : updated.val.take (iter.iter.i + 1) =
            word.val.take (iter.iter.i + 1) := by
          rw [updateEq]
          change (indices.val.set iter.count.val (word.val[iter.iter.i])).take _ = _
          rw [valid.position, List.take_succ_eq_append_getElem (by simp; omega),
            List.take_set_of_le (le_refl _), List.getElem_set_self]
          rw [valid.copied, ← List.take_succ_eq_append_getElem before]
        refine ⟨?_, by omega⟩
        refine ⟨rfl, countValue, by dsimp only; omega, updatedPrefix, ?_⟩
        rw [List.take_succ_eq_append_getElem before]
        apply valid.path.snoc
        exact ⟨arrowBound, by rw [incidenceEq]; exact connected', by rw [incidenceEq]⟩
  · have endPosition : iter.iter.i = word.val.length := by have := valid.bound; omega
    simp only [core.iter.adapters.enumerate.IteratorEnumerate.next,
        core.slice.iter.IteratorSliceIter.next, valid.slice, Slice.len_val,
      before, ↓reduceDIte, bind_tc_ok]
    dsimp! only
    simp only [spec_ok]
    exact ⟨by simpa [endPosition] using valid.copied,
      by simpa [endPosition] using valid.path⟩

/-- The generated loop copies every position and checks incidence in forward
order. The proof also establishes termination of the bounded traversal. -/
theorem admit_word_success (T : Type) (V : Std.Usize) {A : Std.Usize} (CAP : Std.Usize)
    (incidences : Array potentia.quiver.Incidence A) (source : Std.Usize)
    (word : Slice Std.Usize) (capacity : word.val.length ≤ CAP.val)
    (indices : Array Std.Usize CAP) (target : Std.Usize)
    (accepted : potentia.path.Path.admit_word T V CAP incidences source word =
      ok (.Ok (indices, target))) :
    indices.val.take word.val.length = word.val ∧
      (incidenceSystem incidences.val).Path word.val source target := by
  have total : spec (potentia.path.Path.admit_word T V CAP incidences source word)
      (fun result => match result with
        | .Err _ => True
        | .Ok (indices, target) => indices.val.take word.val.length = word.val ∧
            (incidenceSystem incidences.val).Path word.val source target) := by
    unfold potentia.path.Path.admit_word
    simp only [core.slice.Slice.iter,
      core.iter.traits.iterator.Iterator.enumerate.trait_default,
      core.iter.traits.iterator.Iterator.enumerate.default, bind_tc_ok]
    apply loop.spec_decr_nat
      (inv := fun state : WordIter × Array Std.Usize CAP × Std.Usize =>
        AdmittedPrefix incidences.val source word state.1 state.2.1 state.2.2)
      (measure := fun state : WordIter × Array Std.Usize CAP × Std.Usize =>
        word.val.length - state.1.iter.i)
    · rintro ⟨iter, indices, target⟩ valid
      convert admit_body incidences source word capacity iter indices target valid using 1
      funext result
      cases result with
      | cont state => rcases state with ⟨iter, indices, target⟩; rfl
      | done result => cases result with
        | Err error => rfl
        | Ok state => rcases state with ⟨indices, target⟩; rfl
    · exact ⟨rfl, rfl, by simp, by simp, by simp; exact LTS.Path.nil source⟩
  obtain ⟨result, run, evidence⟩ := spec_imp_exists total
  rw [accepted] at run
  cases run
  exact evidence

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



private theorem admit_loop_complete {A CAP : Std.Usize}
    (incidences : Array potentia.quiver.Incidence A) (word : Slice Std.Usize)
    (capacity : word.val.length ≤ CAP.val) {actions : List Std.Usize}
    {source target : Std.Usize}
    (path : (incidenceSystem incidences.val).Path actions source target) :
    ∀ (position : Std.Usize) (indices : Array Std.Usize CAP),
      word.val.drop position.val = actions → position.val ≤ word.val.length →
      ∃ completed : Array Std.Usize CAP,
        potentia.path.Path.admit_word_loop
          (⟨⟨word, position.val⟩, position⟩ : WordIter) incidences indices source =
            ok (.Ok (completed, target)) := by
  induction path with
  | nil source =>
      intro position indices suffix bound
      have endPosition : position.val = word.val.length := by
        have after := List.drop_eq_nil_iff.mp suffix
        omega
      refine ⟨indices, ?_⟩
      unfold potentia.path.Path.admit_word_loop
      rw [loop.eq_1]
      simp [potentia.path.Path.admit_word_loop.body,
        core.iter.adapters.enumerate.IteratorEnumerate.next,
        core.slice.iter.IteratorSliceIter.next, endPosition]
  | @cons arrow source next target actions step tail ih =>
      intro position indices suffix bound
      have before : position.val < word.val.length := by
        have length := congrArg List.length suffix
        simp only [List.length_drop, List.length_cons] at length
        omega
      have split := List.drop_eq_getElem_cons before
      rw [suffix] at split
      have selected : word.val[position.val] = arrow := (List.cons.inj split).1.symm
      have nextSuffix : word.val.drop (position.val + 1) = actions :=
        (List.cons.inj split).2.symm
      obtain ⟨nextPosition, added, nextValue⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := position) (y := 1#usize) (by
          have := word.property
          scalar_tac))
      change nextPosition.val = position.val + 1 at nextValue
      obtain ⟨updated, update, _⟩ := spec_imp_exists
        (Array.update_spec indices position arrow (by scalar_tac))
      obtain ⟨arrowBound, sourceEq, targetEq⟩ := step
      have lookup : incidences.val[arrow.val]? = some incidences.val[arrow.val] :=
        List.getElem?_eq_getElem arrowBound
      have nextIter :
          core.iter.adapters.enumerate.IteratorEnumerate.next
            (core.iter.traits.iterator.IteratorSliceIter Std.Usize)
            (⟨⟨word, position.val⟩, position⟩ : WordIter) =
              ok (some (position, arrow),
                (⟨⟨word, nextPosition.val⟩, nextPosition⟩ : WordIter)) := by
        simp [core.iter.adapters.enumerate.IteratorEnumerate.next,
          core.slice.iter.IteratorSliceIter.next, before, added, nextValue]
        exact selected
      have executed :
          potentia.path.Path.admit_word_loop.body incidences
            (⟨⟨word, position.val⟩, position⟩ : WordIter) indices source =
              ok (.cont
                ((⟨⟨word, nextPosition.val⟩, nextPosition⟩ : WordIter), updated, next)) := by
        unfold potentia.path.Path.admit_word_loop.body
        rw [nextIter]
        simp [lift, core.slice.Slice.get, core.slice.index.Usize.get, Array.to_slice,
          lookup, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
          potentia.quiver.Incidence.impl.source, sourceEq, update,
          potentia.quiver.Incidence.impl.target, targetEq]
      obtain ⟨completed, returned⟩ := ih nextPosition updated
        (by simpa only [nextValue] using nextSuffix) (by omega)
      refine ⟨completed, ?_⟩
      unfold potentia.path.Path.admit_word_loop at returned ⊢
      rw [loop.eq_1]
      dsimp! only
      rw [executed]
      exact returned

/-- Capacity and forward incidence suffice for an actual constructor return,
with both numeric endpoints and the complete input occurrence word retained. -/
theorem path_new_complete {T : Type} {V A : Std.Usize} (CAP : Std.Usize)
    (quiver : potentia.quiver.Quiv T V A) (source target : Std.Usize)
    (word : Slice Std.Usize) (sourceBound : source.val < V.val)
    (capacity : word.val.length ≤ CAP.val)
    (path : (incidenceSystem quiver.arrows.val).Path word.val source target) :
    ∃ returned : potentia.path.Path T V A CAP,
      potentia.path.Path.new CAP quiver source word = ok (.Ok returned) ∧
      returned.quiv = quiver ∧ returned.source = source ∧ returned.target = target ∧
      returned.length = Slice.len word ∧ returned.length.val ≤ CAP.val ∧
      returned.word.val.take returned.length.val = word.val ∧
      potentia.path.Path.arrow_indices returned = ok word := by
  obtain ⟨indices, run⟩ := admit_loop_complete quiver.arrows word capacity path
    0#usize (Array.repeat CAP 0#usize) (by simp) (by simp)
  have admitted : potentia.path.Path.admit_word T V CAP quiver.arrows source word =
      ok (.Ok (indices, target)) := by
    simpa [potentia.path.Path.admit_word, core.slice.Slice.iter,
      core.iter.traits.iterator.Iterator.enumerate.trait_default,
      core.iter.traits.iterator.Iterator.enumerate.default] using run
  let returned : potentia.path.Path T V A CAP :=
    ⟨quiver, source, target, indices, Slice.len word⟩
  have accepted : potentia.path.Path.new CAP quiver source word = ok (.Ok returned) := by
    have sourceWithin : ¬ source ≥ V := by scalar_tac
    have capacityWithin : ¬ Slice.len word > CAP := by scalar_tac
    simp [potentia.path.Path.new, sourceWithin, potentia.path.Path.check_capacity,
      capacityWithin, potentia.quiver.Quiv.incidences, admitted,
      core.result.Result.Insts.CoreOpsTry.branch, returned]
  have copied := (admit_word_success T V CAP quiver.arrows source word capacity indices target
    admitted).1
  refine ⟨returned, accepted, rfl, rfl, rfl, rfl, capacity, copied, ?_⟩
  unfold potentia.path.Path.arrow_indices
  rw [Array.index_SliceIndexRangeToUsizeSlice]
  unfold core.slice.index.SliceIndexRangeToUsizeSlice.index
  simp [returned, Array.to_slice, List.slice, copied, capacity]

/-- The receiver's path entry completes the same bounded occurrence word. -/
theorem quiver_path_complete {T : Type} {V A : Std.Usize} (CAP : Std.Usize)
    (quiver : potentia.quiver.Quiv T V A) (source target : Std.Usize)
    (word : Slice Std.Usize) (sourceBound : source.val < V.val)
    (capacity : word.val.length ≤ CAP.val)
    (path : (incidenceSystem quiver.arrows.val).Path word.val source target) :
    ∃ returned : potentia.path.Path T V A CAP,
      potentia.quiver.Quiv.path CAP quiver source word = ok (.Ok returned) ∧
      returned.quiv = quiver ∧ returned.source = source ∧ returned.target = target ∧
      returned.length = Slice.len word ∧ returned.length.val ≤ CAP.val ∧
      returned.word.val.take returned.length.val = word.val ∧
      potentia.path.Path.arrow_indices returned = ok word := by
  exact path_new_complete CAP quiver source target word sourceBound capacity path


end Minerva.Verification.Potentia

/-- info: 'Minerva.Verification.Potentia.incidenceSystem' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.incidenceSystem
/-- info: 'Minerva.Verification.Potentia.arrow_indices_success' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.arrow_indices_success
/-- info: 'Minerva.Verification.Potentia.admit_word_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.admit_word_success
/-- info: 'Minerva.Verification.Potentia.path_new_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.path_new_success
/-- info: 'Minerva.Verification.Potentia.path_new_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.path_new_complete
/-- info: 'Minerva.Verification.Potentia.quiver_path_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.quiver_path_complete
