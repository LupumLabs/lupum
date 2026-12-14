import Minerva.Verification.KripkeQuiver.Path

/-! Concrete edge cases for the generated path admission function. -/

namespace Minerva.Verification.KripkeQuiver.Examples

open Aeneas Aeneas.Std Result ControlFlow WP
open minerva

private abbrev WordIter :=
  core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Std.Usize)

private abbrev AdmitState (CAP : Std.Usize) :=
  WordIter × Array Std.Usize CAP × Std.Usize

private def admitBody {A CAP : Std.Usize}
    (incidences : Array potentia.quiver.Incidence A) :
    AdmitState CAP → Result (ControlFlow (AdmitState CAP)
      (core.result.Result ((Array Std.Usize CAP) × Std.Usize) potentia.error.PathError)) :=
  fun state => potentia.path.Path.admit_word_loop.body incidences
    state.1 state.2.1 state.2.2

private abbrev zeroQuiver : potentia.quiver.Quiv Unit 1#usize 0#usize :=
  ⟨Array.make 1#usize [()], ⟨[], by simp⟩, 0#u8⟩

private abbrev emptyWord : Slice Std.Usize := ⟨[], by simp⟩

private abbrev zeroIndices : Array Std.Usize 0#usize := Array.repeat 0#usize 0#usize

private abbrev zeroIter : WordIter := ⟨⟨emptyWord, 0⟩, 0#usize⟩

private abbrev zeroPath : potentia.path.Path Unit 1#usize 0#usize 0#usize :=
  ⟨zeroQuiver, 0#usize, 0#usize, zeroIndices, 0#usize⟩

private theorem enumerate_next (iter : WordIter) (word : Slice Std.Usize)
    (slice : iter.iter.slice = word) (position : iter.count.val = iter.iter.i)
    (before : iter.iter.i < word.val.length) :
    ∃ count, count.val = iter.iter.i + 1 ∧
      core.iter.adapters.enumerate.IteratorEnumerate.next
        (core.iter.traits.iterator.IteratorSliceIter Std.Usize) iter =
        ok (some (iter.count, word.val[iter.iter.i]), ⟨⟨word, iter.iter.i + 1⟩, count⟩) := by
  have bound := word.property
  obtain ⟨count, added, value⟩ := spec_imp_exists
    (Std.Usize.add_spec (x := iter.count) (y := 1#usize) (by scalar_tac))
  refine ⟨count, by scalar_tac, ?_⟩
  simp [core.iter.adapters.enumerate.IteratorEnumerate.next,
    core.slice.iter.IteratorSliceIter.next, slice, before, added]

private theorem enumerate_next_count (iter : WordIter) (word : Slice Std.Usize)
    (slice : iter.iter.slice = word) (position : iter.count.val = iter.iter.i)
    (before : iter.iter.i < word.val.length) (nextCount : Std.Usize)
    (nextValue : nextCount.val = iter.iter.i + 1) :
    core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.iter.traits.iterator.IteratorSliceIter Std.Usize) iter =
      ok (some (iter.count, word.val[iter.iter.i]),
        ⟨⟨word, iter.iter.i + 1⟩, nextCount⟩) := by
  obtain ⟨count, value, run⟩ := enumerate_next iter word slice position before
  have same : count = nextCount := by scalar_tac
  simpa only [same] using run

private abbrev parallelQuiver : potentia.quiver.Quiv Unit 2#usize 2#usize :=
  ⟨Array.make 2#usize [(), ()],
    Array.make 2#usize [⟨0#usize, 1#usize⟩, ⟨0#usize, 1#usize⟩], 0#u8⟩

private abbrev parallelWord0 : Slice Std.Usize := ⟨[0#usize], by simp; scalar_tac⟩
private abbrev parallelWord1 : Slice Std.Usize := ⟨[1#usize], by simp; scalar_tac⟩
private abbrev parallelIndices : Array Std.Usize 1#usize := Array.repeat 1#usize 0#usize
private abbrev parallelOutput0 : Array Std.Usize 1#usize := Array.repeat 1#usize 0#usize
private abbrev parallelOutput1 : Array Std.Usize 1#usize := Array.make 1#usize [1#usize]
private abbrev parallelIter0 : WordIter := ⟨⟨parallelWord0, 0⟩, 0#usize⟩
private abbrev parallelIter1 : WordIter := ⟨⟨parallelWord1, 0⟩, 0#usize⟩

private theorem parallel_zero_admit_loop :
    potentia.path.Path.admit_word_loop parallelIter0 parallelQuiver.arrows
      parallelIndices 0#usize = ok (.Ok (parallelOutput0, 1#usize)) := by
  unfold potentia.path.Path.admit_word_loop
  change loop (admitBody parallelQuiver.arrows) (parallelIter0, parallelIndices, 0#usize) = _
  obtain ⟨count1, count1Value, next1⟩ := enumerate_next parallelIter0 parallelWord0 rfl rfl
    (by simp)
  let state1 : AdmitState 1#usize :=
    (⟨⟨parallelWord0, 1⟩, count1⟩, parallelOutput0, 1#usize)
  have step0 : admitBody parallelQuiver.arrows (parallelIter0, parallelIndices, 0#usize) =
      ok (.cont state1) := by
    unfold admitBody
    unfold potentia.path.Path.admit_word_loop.body
    dsimp only
    rw [next1]
    simp only [bind_tc_ok]
    dsimp! only
    simp only [lift, bind_tc_ok, core.slice.Slice.get,
      core.slice.index.Usize.get, Array.to_slice]
    simp [core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, potentia.quiver.Incidence.impl.source,
      potentia.quiver.Incidence.impl.target, parallelWord0, parallelIndices,
      Array.make, Array.update]
    simp [state1, parallelOutput0, parallelWord0, Array.repeat]
  have finish : admitBody parallelQuiver.arrows state1 =
      ok (.done (.Ok (parallelOutput0, 1#usize))) := by
    simp [admitBody, potentia.path.Path.admit_word_loop.body,
      core.iter.adapters.enumerate.IteratorEnumerate.next,
      core.slice.iter.IteratorSliceIter.next, state1, parallelWord0]
  calc
    loop (admitBody parallelQuiver.arrows) (parallelIter0, parallelIndices, 0#usize) =
        loop (admitBody parallelQuiver.arrows) state1 := by rw [loop.eq_1, step0]
    _ = ok (.Ok (parallelOutput0, 1#usize)) := by rw [loop.eq_1, finish]

private theorem parallel_one_admit_loop :
    potentia.path.Path.admit_word_loop parallelIter1 parallelQuiver.arrows
      parallelIndices 0#usize = ok (.Ok (parallelOutput1, 1#usize)) := by
  unfold potentia.path.Path.admit_word_loop
  change loop (admitBody parallelQuiver.arrows) (parallelIter1, parallelIndices, 0#usize) = _
  have next1 := enumerate_next_count parallelIter1 parallelWord1 rfl rfl
    (by simp) 1#usize rfl
  let state1 : AdmitState 1#usize :=
    (⟨⟨parallelWord1, 1⟩, 1#usize⟩, parallelOutput1, 1#usize)
  have step0 : admitBody parallelQuiver.arrows (parallelIter1, parallelIndices, 0#usize) =
      ok (.cont state1) := by
    unfold admitBody potentia.path.Path.admit_word_loop.body
    dsimp only
    rw [next1]
    simp only [bind_tc_ok]
    dsimp! only
    simp only [lift, bind_tc_ok, core.slice.Slice.get,
      core.slice.index.Usize.get, Array.to_slice]
    simp [core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, potentia.quiver.Incidence.impl.source,
      potentia.quiver.Incidence.impl.target, parallelWord1, parallelIndices,
      Array.make, Array.update]
    simp [state1, parallelOutput1, parallelWord1, Array.make]
  have finish : admitBody parallelQuiver.arrows state1 =
      ok (.done (.Ok (parallelOutput1, 1#usize))) := by
    simp [admitBody, potentia.path.Path.admit_word_loop.body,
      core.iter.adapters.enumerate.IteratorEnumerate.next,
      core.slice.iter.IteratorSliceIter.next, state1, parallelWord1]
  calc
    loop (admitBody parallelQuiver.arrows) (parallelIter1, parallelIndices, 0#usize) =
        loop (admitBody parallelQuiver.arrows) state1 := by rw [loop.eq_1, step0]
    _ = ok (.Ok (parallelOutput1, 1#usize)) := by rw [loop.eq_1, finish]

private theorem parallel_zero_admit_word :
    potentia.path.Path.admit_word Unit 2#usize 1#usize parallelQuiver.arrows 0#usize parallelWord0 =
      ok (.Ok (parallelOutput0, 1#usize)) := by
  rw [potentia.path.Path.admit_word.eq_1]
  simp only [core.slice.Slice.iter, bind_tc_ok,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default, bind_tc_ok]
  exact parallel_zero_admit_loop

private theorem parallel_one_admit_word :
    potentia.path.Path.admit_word Unit 2#usize 1#usize parallelQuiver.arrows 0#usize parallelWord1 =
      ok (.Ok (parallelOutput1, 1#usize)) := by
  rw [potentia.path.Path.admit_word.eq_1]
  simp only [core.slice.Slice.iter, bind_tc_ok,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default, bind_tc_ok]
  exact parallel_one_admit_loop

private abbrev cycleQuiver : potentia.quiver.Quiv Unit 2#usize 2#usize :=
  ⟨Array.make 2#usize [(), ()],
    Array.make 2#usize [⟨0#usize, 1#usize⟩, ⟨1#usize, 0#usize⟩], 0#u8⟩

private abbrev cycleWord : Slice Std.Usize :=
  ⟨[0#usize, 1#usize, 0#usize, 1#usize], by simp; scalar_tac⟩

private abbrev cycleIndices : Array Std.Usize 4#usize := Array.repeat 4#usize 0#usize
private abbrev cycleHalf : Array Std.Usize 4#usize :=
  Array.make 4#usize [0#usize, 1#usize, 0#usize, 0#usize]
private abbrev cycleOutput : Array Std.Usize 4#usize :=
  Array.make 4#usize [0#usize, 1#usize, 0#usize, 1#usize]

private abbrev cycleIter0 : WordIter := ⟨⟨cycleWord, 0⟩, 0#usize⟩
private abbrev cycleIter1 : WordIter := ⟨⟨cycleWord, 1⟩, 1#usize⟩
private abbrev cycleIter2 : WordIter := ⟨⟨cycleWord, 2⟩, 2#usize⟩
private abbrev cycleIter3 : WordIter := ⟨⟨cycleWord, 3⟩, 3#usize⟩
private abbrev cycleIter4 : WordIter := ⟨⟨cycleWord, 4⟩, 4#usize⟩

private theorem cycle_admit_loop :
    potentia.path.Path.admit_word_loop cycleIter0 cycleQuiver.arrows cycleIndices 0#usize =
      ok (.Ok (cycleOutput, 0#usize)) := by
  unfold potentia.path.Path.admit_word_loop
  change loop (admitBody cycleQuiver.arrows) (cycleIter0, cycleIndices, 0#usize) = _
  have next0 := enumerate_next_count cycleIter0 cycleWord rfl rfl (by simp) 1#usize rfl
  have next1 := enumerate_next_count cycleIter1 cycleWord rfl rfl (by simp) 2#usize rfl
  have next2 := enumerate_next_count cycleIter2 cycleWord rfl rfl (by simp) 3#usize rfl
  have next3 := enumerate_next_count cycleIter3 cycleWord rfl rfl (by simp) 4#usize rfl
  have step0 : admitBody cycleQuiver.arrows (cycleIter0, cycleIndices, 0#usize) =
      ok (.cont (cycleIter1, cycleIndices, 1#usize)) := by
    unfold admitBody potentia.path.Path.admit_word_loop.body
    dsimp only
    rw [next0]
    simp only [bind_tc_ok]
    dsimp! only
    simp only [lift, bind_tc_ok, core.slice.Slice.get,
      core.slice.index.Usize.get, Array.to_slice]
    simp [core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, potentia.quiver.Incidence.impl.source,
      potentia.quiver.Incidence.impl.target, cycleWord, cycleIndices,
      Array.make, Array.update]
    simp [Array.repeat]
  have step1 : admitBody cycleQuiver.arrows (cycleIter1, cycleIndices, 1#usize) =
      ok (.cont (cycleIter2, cycleHalf, 0#usize)) := by
    unfold admitBody potentia.path.Path.admit_word_loop.body
    dsimp only
    rw [next1]
    simp only [bind_tc_ok]
    dsimp! only
    simp only [lift, bind_tc_ok, core.slice.Slice.get,
      core.slice.index.Usize.get, Array.to_slice]
    simp [core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, potentia.quiver.Incidence.impl.source,
      potentia.quiver.Incidence.impl.target, cycleWord, cycleIndices,
      Array.make, Array.update]
  have step2 : admitBody cycleQuiver.arrows (cycleIter2, cycleHalf, 0#usize) =
      ok (.cont (cycleIter3, cycleHalf, 1#usize)) := by
    unfold admitBody potentia.path.Path.admit_word_loop.body
    dsimp only
    rw [next2]
    simp only [bind_tc_ok]
    dsimp! only
    simp only [lift, bind_tc_ok, core.slice.Slice.get,
      core.slice.index.Usize.get, Array.to_slice]
    simp [core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, potentia.quiver.Incidence.impl.source,
      potentia.quiver.Incidence.impl.target, cycleWord, cycleHalf,
      Array.make, Array.update]
  have step3 : admitBody cycleQuiver.arrows (cycleIter3, cycleHalf, 1#usize) =
      ok (.cont (cycleIter4, cycleOutput, 0#usize)) := by
    unfold admitBody potentia.path.Path.admit_word_loop.body
    dsimp only
    rw [next3]
    simp only [bind_tc_ok]
    dsimp! only
    simp only [lift, bind_tc_ok, core.slice.Slice.get,
      core.slice.index.Usize.get, Array.to_slice]
    simp [core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, potentia.quiver.Incidence.impl.source,
      potentia.quiver.Incidence.impl.target, cycleWord, cycleHalf,
      Array.make, Array.update]
  have finish : admitBody cycleQuiver.arrows (cycleIter4, cycleOutput, 0#usize) =
      ok (.done (.Ok (cycleOutput, 0#usize))) := by
    simp [admitBody, potentia.path.Path.admit_word_loop.body,
      core.iter.adapters.enumerate.IteratorEnumerate.next,
      core.slice.iter.IteratorSliceIter.next, cycleWord]
  calc
    loop (admitBody cycleQuiver.arrows) (cycleIter0, cycleIndices, 0#usize) =
        loop (admitBody cycleQuiver.arrows) (cycleIter1, cycleIndices, 1#usize) := by
      rw [loop.eq_1, step0]
    _ = loop (admitBody cycleQuiver.arrows) (cycleIter2, cycleHalf, 0#usize) := by
      rw [loop.eq_1, step1]
    _ = loop (admitBody cycleQuiver.arrows) (cycleIter3, cycleHalf, 1#usize) := by
      rw [loop.eq_1, step2]
    _ = loop (admitBody cycleQuiver.arrows) (cycleIter4, cycleOutput, 0#usize) := by
      rw [loop.eq_1, step3]
    _ = ok (.Ok (cycleOutput, 0#usize)) := by rw [loop.eq_1, finish]

private theorem cycle_admit_word :
    potentia.path.Path.admit_word Unit 2#usize 4#usize cycleQuiver.arrows 0#usize cycleWord =
      ok (.Ok (cycleOutput, 0#usize)) := by
  rw [potentia.path.Path.admit_word.eq_1]
  simp only [core.slice.Slice.iter, bind_tc_ok,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default, bind_tc_ok]
  exact cycle_admit_loop

private abbrev unknownWord : Slice Std.Usize := ⟨[2#usize], by simp; scalar_tac⟩
private abbrev unknownIter : WordIter := ⟨⟨unknownWord, 0⟩, 0#usize⟩

private theorem unknown_admit_loop :
    potentia.path.Path.admit_word_loop unknownIter parallelQuiver.arrows parallelIndices 0#usize =
      ok (.Err (.ArrowOutOfBounds 0#usize 2#usize 2#usize)) := by
  unfold potentia.path.Path.admit_word_loop
  change loop (admitBody parallelQuiver.arrows) (unknownIter, parallelIndices, 0#usize) = _
  have next1 := enumerate_next_count unknownIter unknownWord rfl rfl (by simp) 1#usize rfl
  have stop : admitBody parallelQuiver.arrows (unknownIter, parallelIndices, 0#usize) =
      ok (.done (.Err (.ArrowOutOfBounds 0#usize 2#usize 2#usize))) := by
    unfold admitBody potentia.path.Path.admit_word_loop.body
    dsimp only
    rw [next1]
    simp only [bind_tc_ok]
    dsimp! only
    simp only [lift, bind_tc_ok, core.slice.Slice.get,
      core.slice.index.Usize.get, Array.to_slice]
    simp [core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, unknownWord, Array.make]
  rw [loop.eq_1, stop]

private theorem unknown_admit_word :
    potentia.path.Path.admit_word Unit 2#usize 1#usize parallelQuiver.arrows 0#usize unknownWord =
      ok (.Err (.ArrowOutOfBounds 0#usize 2#usize 2#usize)) := by
  rw [potentia.path.Path.admit_word.eq_1]
  simp only [core.slice.Slice.iter, bind_tc_ok,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default, bind_tc_ok]
  exact unknown_admit_loop

private theorem zero_admit_loop :
    potentia.path.Path.admit_word_loop zeroIter zeroQuiver.arrows zeroIndices 0#usize =
      ok (.Ok (zeroIndices, 0#usize)) := by
  unfold potentia.path.Path.admit_word_loop
  change loop (admitBody zeroQuiver.arrows) (zeroIter, zeroIndices, 0#usize) = _
  have done : admitBody zeroQuiver.arrows (zeroIter, zeroIndices, 0#usize) =
      ok (.done (.Ok (zeroIndices, 0#usize))) := by
    simp [admitBody, potentia.path.Path.admit_word_loop.body,
      core.iter.adapters.enumerate.IteratorEnumerate.next,
      core.slice.iter.IteratorSliceIter.next, emptyWord, zeroIndices]
  rw [loop.eq_1, done]

private theorem zero_admit_word :
    potentia.path.Path.admit_word Unit 1#usize 0#usize zeroQuiver.arrows 0#usize emptyWord =
      ok (.Ok (zeroIndices, 0#usize)) := by
  rw [potentia.path.Path.admit_word.eq_1]
  simp only [core.slice.Slice.iter, bind_tc_ok,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default, bind_tc_ok]
  change potentia.path.Path.admit_word_loop zeroIter zeroQuiver.arrows zeroIndices 0#usize = _
  exact zero_admit_loop

private theorem path_new_from_admitted_word {T : Type} {V A CAP : Std.Usize}
    (quiver : potentia.quiver.Quiv T V A) (source : Std.Usize) (word : Slice Std.Usize)
    (indices : Array Std.Usize CAP) (target : Std.Usize)
    (sourceBound : source.val < V.val) (capacity : word.val.length ≤ CAP.val)
    (admitted : potentia.path.Path.admit_word T V CAP quiver.arrows source word =
      ok (.Ok (indices, target))) :
    potentia.path.Path.new CAP quiver source word =
      ok (.Ok ⟨quiver, source, target, indices, Slice.len word⟩) := by
  rw [potentia.path.Path.new.eq_1]
  have sourceOk : ¬source ≥ V := by scalar_tac
  have capacityOk : ¬Slice.len word > CAP := by scalar_tac
  simp only [if_neg sourceOk]
  simp only [potentia.path.Path.check_capacity, if_neg capacityOk, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry.branch]
  simp only [potentia.quiver.Quiv.incidences, bind_tc_ok]
  rw [admitted]
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame.from]

theorem zero_capacity_identity :
    potentia.path.Path.new 0#usize zeroQuiver 0#usize emptyWord = ok (.Ok zeroPath) := by
  change potentia.path.Path.new 0#usize zeroQuiver 0#usize emptyWord =
    ok (.Ok ⟨zeroQuiver, 0#usize, 0#usize, zeroIndices, 0#usize⟩)
  apply path_new_from_admitted_word zeroQuiver 0#usize emptyWord zeroIndices 0#usize
    (by scalar_tac) (by simp)
  exact zero_admit_word

/-- Equal vertex labels and equal incidences do not identify the two generator occurrences. -/
theorem parallel_occurrence_zero :
    potentia.path.Path.new 1#usize parallelQuiver 0#usize parallelWord0 =
      ok (.Ok ⟨parallelQuiver, 0#usize, 1#usize, parallelOutput0, 1#usize⟩) := by
  apply path_new_from_admitted_word parallelQuiver 0#usize parallelWord0 parallelOutput0 1#usize
    (by scalar_tac) (by simp)
  exact parallel_zero_admit_word

theorem parallel_occurrence_one :
    potentia.path.Path.new 1#usize parallelQuiver 0#usize parallelWord1 =
      ok (.Ok ⟨parallelQuiver, 0#usize, 1#usize, parallelOutput1, 1#usize⟩) := by
  apply path_new_from_admitted_word parallelQuiver 0#usize parallelWord1 parallelOutput1 1#usize
    (by scalar_tac) (by simp)
  exact parallel_one_admit_word

theorem parallel_occurrences_distinct : parallelOutput0.val ≠ parallelOutput1.val := by
  decide

/-- Traversing the cycle twice preserves all four positions and returns to vertex zero. -/
theorem repeated_cycle :
    potentia.path.Path.new 4#usize cycleQuiver 0#usize cycleWord =
      ok (.Ok ⟨cycleQuiver, 0#usize, 0#usize, cycleOutput, 4#usize⟩) := by
  apply path_new_from_admitted_word cycleQuiver 0#usize cycleWord cycleOutput 0#usize
    (by scalar_tac) (by simp)
  exact cycle_admit_word

theorem nonempty_zero_capacity_refused :
    potentia.path.Path.new 0#usize parallelQuiver 0#usize parallelWord0 =
      ok (.Err (.Capacity 1#usize 0#usize)) := by
  rw [potentia.path.Path.new.eq_1]
  have sourceOk : ¬(0#usize) ≥ (2#usize) := by scalar_tac
  have insufficient : Slice.len parallelWord0 > (0#usize) := by scalar_tac
  simp [sourceOk, potentia.path.Path.check_capacity, insufficient,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame.from, parallelWord0]
  rfl

theorem unknown_occurrence_refused :
    potentia.path.Path.new 1#usize parallelQuiver 0#usize unknownWord =
      ok (.Err (.ArrowOutOfBounds 0#usize 2#usize 2#usize)) := by
  rw [potentia.path.Path.new.eq_1]
  have sourceOk : ¬(0#usize) ≥ (2#usize) := by scalar_tac
  have capacityOk : ¬Slice.len unknownWord > (1#usize) := by scalar_tac
  simp only [if_neg sourceOk]
  simp only [potentia.path.Path.check_capacity, if_neg capacityOk, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry.branch]
  simp only [potentia.quiver.Quiv.incidences, bind_tc_ok]
  rw [unknown_admit_word]
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame.from]

end Minerva.Verification.KripkeQuiver.Examples

/-- info: 'Minerva.Verification.KripkeQuiver.Examples.zero_capacity_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.Examples.zero_capacity_identity
/-- info: 'Minerva.Verification.KripkeQuiver.Examples.parallel_occurrence_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.Examples.parallel_occurrence_zero
/-- info: 'Minerva.Verification.KripkeQuiver.Examples.parallel_occurrence_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.Examples.parallel_occurrence_one
/-- info: 'Minerva.Verification.KripkeQuiver.Examples.parallel_occurrences_distinct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.Examples.parallel_occurrences_distinct
/-- info: 'Minerva.Verification.KripkeQuiver.Examples.repeated_cycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.Examples.repeated_cycle
/-- info: 'Minerva.Verification.KripkeQuiver.Examples.nonempty_zero_capacity_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.Examples.nonempty_zero_capacity_refused
/-- info: 'Minerva.Verification.KripkeQuiver.Examples.unknown_occurrence_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.Examples.unknown_occurrence_refused
