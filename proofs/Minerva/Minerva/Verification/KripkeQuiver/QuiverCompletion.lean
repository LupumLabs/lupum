import Minerva.Verification.KripkeQuiver.Basic
import Kripke.Funs

/-! In-range numeric endpoints suffice for the actual finite quiver scan to
return normally, retaining both input arrays and the generated identity field. -/

namespace Minerva.Verification.KripkeQuiver

open Aeneas Aeneas.Std Result ControlFlow WP
open minerva

private abbrev IncidenceIter :=
  core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter potentia.quiver.Incidence)

private theorem quiver_loop_complete {S : Type} {V A : Std.Usize}
    (vertices : Array S V) (arrows : Array potentia.quiver.Incidence A)
    (bounds : ∀ (i : Nat) (within : i < arrows.val.length),
      (arrows.val[i]).source.val < V.val ∧ (arrows.val[i]).target.val < V.val) :
    ∀ (remaining : Nat) (position : Std.Usize), position.val + remaining = arrows.val.length →
      potentia.quiver.Quiv.new_loop
        (⟨⟨Array.to_slice arrows, position.val⟩, position⟩ : IncidenceIter) vertices arrows =
          ok (.Ok ⟨vertices, arrows, 0#u8⟩) := by
  intro remaining
  induction remaining with
  | zero =>
      intro position suffix
      have exhausted : position.val = arrows.val.length := by omega
      unfold potentia.quiver.Quiv.new_loop
      rw [loop.eq_1]
      simp [potentia.quiver.Quiv.new_loop.body,
        core.iter.adapters.enumerate.IteratorEnumerate.next,
        core.slice.iter.IteratorSliceIter.next, Array.to_slice, exhausted]
  | succ remaining ih =>
      intro position suffix
      have before : position.val < arrows.val.length := by omega
      have beforeCapacity : position.val < A.val := by simpa only [arrows.property] using before
      obtain ⟨nextPosition, added, nextValue⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := position) (y := 1#usize) (by
          have := (Array.to_slice arrows).property
          scalar_tac))
      change nextPosition.val = position.val + 1 at nextValue
      have nextIter :
          core.iter.adapters.enumerate.IteratorEnumerate.next
            (core.iter.traits.iterator.IteratorSliceIter potentia.quiver.Incidence)
            (⟨⟨Array.to_slice arrows, position.val⟩, position⟩ : IncidenceIter) =
              ok (some (position, arrows.val[position.val]),
                (⟨⟨Array.to_slice arrows, nextPosition.val⟩, nextPosition⟩ : IncidenceIter)) := by
        simp [core.iter.adapters.enumerate.IteratorEnumerate.next,
          core.slice.iter.IteratorSliceIter.next, Array.to_slice, beforeCapacity, added, nextValue]
      obtain ⟨sourceBound, targetBound⟩ := bounds position.val before
      have executed :
          potentia.quiver.Quiv.new_loop.body vertices arrows
            (⟨⟨Array.to_slice arrows, position.val⟩, position⟩ : IncidenceIter) =
              ok (.cont
                (⟨⟨Array.to_slice arrows, nextPosition.val⟩, nextPosition⟩ : IncidenceIter)) := by
        unfold potentia.quiver.Quiv.new_loop.body
        rw [nextIter]
        simp [potentia.quiver.Quiv.validate_endpoint, Nat.not_le.mpr sourceBound,
          Nat.not_le.mpr targetBound,
          core.result.Result.Insts.CoreOpsTry.branch]
      have returned := ih nextPosition (by omega)
      unfold potentia.quiver.Quiv.new_loop at returned ⊢
      rw [loop.eq_1]
      rw [executed]
      exact returned

/-- Every checked endpoint being in range gives an actual generated constructor
return with exactly the supplied arrays, including the empty incidence case. -/
theorem quiver_new_complete {S : Type} {V A : Std.Usize}
    (vertices : Array S V) (arrows : Array potentia.quiver.Incidence A)
    (bounds : ∀ (i : Nat) (within : i < arrows.val.length),
      (arrows.val[i]).source.val < V.val ∧ (arrows.val[i]).target.val < V.val) :
    potentia.quiver.Quiv.new vertices arrows = ok (.Ok ⟨vertices, arrows, 0#u8⟩) := by
  have returned := quiver_loop_complete vertices arrows bounds arrows.val.length 0#usize (by simp)
  simpa [potentia.quiver.Quiv.new, lift, core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default] using returned

end Minerva.Verification.KripkeQuiver

/-- info: 'Minerva.Verification.KripkeQuiver.quiver_new_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.quiver_new_complete
