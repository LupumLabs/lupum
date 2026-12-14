import Potentia.Funs
import ResultModel.Dependent

/-! Actual quiver admission supplies the numeric incidence invariant consumed
by path-map construction. Labels remain arbitrary and are retained unchanged. -/
namespace Minerva.Verification.Potentia
open Aeneas Aeneas.Std Result ControlFlow WP potentia
open MinervaExtract.ResultModel.Dependent

/-- Numeric incidence bounds guaranteed by the Rust quiver constructor. -/
def QuiverValid {T : Type} {V A : Std.Usize} (q : quiver.Quiv T V A) : Prop :=
  ∀ (i : Nat) (bound : i < A.val),
    (q.arrows.val[i]'(by simpa using bound)).source.val < V.val ∧
    (q.arrows.val[i]'(by simpa using bound)).target.val < V.val

private abbrev IncidenceIter :=
  core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter quiver.Incidence)

private theorem quiver_loop_success_iff {T : Type} {V A : Std.Usize}
    (vertices : Array T V) (arrows : Array quiver.Incidence A) (position : Std.Usize)
    (output : quiver.Quiv T V A) :
    quiver.Quiv.new_loop (⟨⟨Array.to_slice arrows, position.val⟩, position⟩ : IncidenceIter)
      vertices arrows = ok (.Ok output) ↔
      output = ⟨vertices, arrows, 0#u8⟩ ∧
      ∀ (i : Nat) (bound : i < A.val), position.val ≤ i →
        (arrows.val[i]'(by simpa using bound)).source.val < V.val ∧
        (arrows.val[i]'(by simpa using bound)).target.val < V.val := by
  rw [quiver.Quiv.new_loop, loop.eq_1]
  simp only [quiver.Quiv.new_loop.body]
  by_cases before : position.val < A.val
  · have positionBound : position.val < arrows.val.length := by simpa using before
    obtain ⟨next, increment, nextValue⟩ := spec_imp_exists
      (Std.Usize.add_spec (x := position) (y := 1#usize) (by scalar_tac))
    have nextVal : next.val = position.val + 1 := by simpa using nextValue
    have nextRun : core.iter.adapters.enumerate.IteratorEnumerate.next
        (core.iter.traits.iterator.IteratorSliceIter quiver.Incidence)
        (⟨⟨Array.to_slice arrows, position.val⟩, position⟩ : IncidenceIter) =
      ok (some (position, arrows.val[position.val]),
        (⟨⟨Array.to_slice arrows, next.val⟩, next⟩ : IncidenceIter)) := by
      simp [core.iter.adapters.enumerate.IteratorEnumerate.next,
        core.slice.iter.IteratorSliceIter.next, Array.to_slice, before, increment, nextVal]
    rw [nextRun]
    simp only [bind_tc_ok]
    dsimp! only
    by_cases badSource : arrows.val[position.val].source ≥ V
    · simp only [quiver.Quiv.validate_endpoint, if_pos badSource, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from, Result.ok.injEq, reduceCtorEq, false_iff, not_and]
      intro _ bounds
      have := (bounds position.val before (le_refl _)).1
      scalar_tac
    · by_cases badTarget : arrows.val[position.val].target ≥ V
      · simp only [quiver.Quiv.validate_endpoint, if_neg badSource, if_pos badTarget, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, Result.ok.injEq, reduceCtorEq, false_iff, not_and]
        intro _ bounds
        have := (bounds position.val before (le_refl _)).2
        scalar_tac
      · simp only [quiver.Quiv.validate_endpoint, if_neg badSource, if_neg badTarget, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTry.branch]
        change quiver.Quiv.new_loop (⟨⟨Array.to_slice arrows, next.val⟩, next⟩ : IncidenceIter)
          vertices arrows = ok (.Ok output) ↔ _
        rw [quiver_loop_success_iff]
        constructor
        · rintro ⟨same, rest⟩
          refine ⟨same, ?_⟩
          intro i bound after
          by_cases current : i = position.val
          · subst i
            exact ⟨by simpa using badSource, by simpa using badTarget⟩
          · exact rest i bound (by omega)
        · rintro ⟨same, bounds⟩
          exact ⟨same, fun i bound after => bounds i bound (by omega)⟩
  · simp [core.iter.adapters.enumerate.IteratorEnumerate.next,
      core.slice.iter.IteratorSliceIter.next, Array.to_slice, before]
    constructor
    · intro same
      refine ⟨same.symm, ?_⟩
      intro i bound after
      omega
    · exact fun evidence => evidence.1.symm
termination_by A.val - position.val
decreasing_by omega

/-- Constructor success is exactly the original labels and incidence arrays,
zero identity marker, and both endpoints of every generator being in range. -/
theorem quiver_new_success_iff {T : Type} {V A : Std.Usize}
    (vertices : Array T V) (arrows : Array quiver.Incidence A) (output : quiver.Quiv T V A) :
    quiver.Quiv.new vertices arrows = ok (.Ok output) ↔
      output = ⟨vertices, arrows, 0#u8⟩ ∧ QuiverValid output := by
  have loopIff := quiver_loop_success_iff vertices arrows 0#usize output
  have zero : (0#usize).val = 0 := by simp
  simp only [zero, Nat.zero_le, true_implies] at loopIff
  simp only [quiver.Quiv.new, lift, core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default, bind_tc_ok]
  rw [loopIff]
  constructor
  · rintro ⟨rfl, valid⟩
    exact ⟨rfl, valid⟩
  · rintro ⟨rfl, valid⟩
    exact ⟨rfl, valid⟩

/-- The source-bound map API can consume the invariant on this actual return. -/
def certifyQuiver {T : Type} {V A : Std.Usize}
    (vertices : Array T V) (arrows : Array quiver.Incidence A) :
    Computation {q : quiver.Quiv T V A // QuiverValid q} error.QuivError :=
  certify QuiverValid (quiver.Quiv.new vertices arrows)
    (fun output returned => ((quiver_new_success_iff vertices arrows output).mp returned).2)

/-- Erasing incidence evidence preserves every exact constructor result. -/
theorem certifyQuiver_erases {T : Type} {V A : Std.Usize}
    (vertices : Array T V) (arrows : Array quiver.Incidence A) :
    chain (certifyQuiver vertices arrows) (fun output => ok (.Ok output.val)) =
      quiver.Quiv.new vertices arrows := by
  exact certify_erases _ _ _

/-- A certified carrier is the same value returned by the production constructor. -/
theorem certifyQuiver_success {T : Type} {V A : Std.Usize}
    (vertices : Array T V) (arrows : Array quiver.Incidence A)
    (output : {q : quiver.Quiv T V A // QuiverValid q}) :
    certifyQuiver vertices arrows = ok (.Ok output) ↔
      quiver.Quiv.new vertices arrows = ok (.Ok output.val) := by
  exact certify_success _ _ _ _

end Minerva.Verification.Potentia

/-- info: 'Minerva.Verification.Potentia.QuiverValid' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.QuiverValid
/-- info: 'Minerva.Verification.Potentia.quiver_new_success_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.quiver_new_success_iff
/-- info: 'Minerva.Verification.Potentia.certifyQuiver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.certifyQuiver
/-- info: 'Minerva.Verification.Potentia.certifyQuiver_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.certifyQuiver_erases
/-- info: 'Minerva.Verification.Potentia.certifyQuiver_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.certifyQuiver_success
