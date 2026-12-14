import Minerva.Verification.KripkeQuiver.Basic
import Minerva.Verification.KripkeQuiver.Path

/-! A finite connected occurrence word within capacity completes the actual
generated path admission loop. No callback or equality law is required. -/

namespace Minerva.Verification.KripkeQuiver

open Aeneas Aeneas.Std Result ControlFlow WP
open minerva MinervaOrder.Spine

private abbrev WordIter :=
  core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Std.Usize)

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

/-- The generated view entry needs no model callbacks to complete path admission. -/
theorem view_path_complete {M S Action E : Type} {V A : Std.Usize} (CAP : Std.Usize)
    (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
    (view : kripke_quiver.ClosedView M S Action E V A) (source target : Std.Usize)
    (word : Slice Std.Usize) (sourceBound : source.val < V.val)
    (capacity : word.val.length ≤ CAP.val)
    (path : (incidenceSystem view.quiver.arrows.val).Path word.val source target) :
    ∃ returned : potentia.path.Path S V A CAP,
      kripke_quiver.ClosedView.path CAP MI AE view source word = ok (.Ok returned) ∧
      returned.quiv = view.quiver ∧ returned.source = source ∧ returned.target = target ∧
      returned.length = Slice.len word ∧ returned.length.val ≤ CAP.val ∧
      returned.word.val.take returned.length.val = word.val ∧
      potentia.path.Path.arrow_indices returned = ok word := by
  exact quiver_path_complete CAP view.quiver source target word sourceBound capacity path

end Minerva.Verification.KripkeQuiver

/-- info: 'Minerva.Verification.KripkeQuiver.path_new_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.path_new_complete
/-- info: 'Minerva.Verification.KripkeQuiver.quiver_path_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.quiver_path_complete
/-- info: 'Minerva.Verification.KripkeQuiver.view_path_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.view_path_complete
