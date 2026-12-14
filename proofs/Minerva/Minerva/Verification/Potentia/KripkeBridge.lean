import Minerva.Verification.Potentia.Quiver
import Minerva.Verification.Potentia.Path
import Minerva.Verification.KripkeQuiver.Path

/-! Explicit conversions between the two nominal generated Potentia carriers.
These equations concern generated values and computations, not native addresses. -/
namespace Minerva.Verification.Potentia.KripkeBridge
open Aeneas Aeneas.Std Result ControlFlow WP
open MinervaExtract.ResultModel.Dependent

def toIncidence (i : potentia.quiver.Incidence) : minerva.potentia.quiver.Incidence :=
  ⟨i.source, i.target⟩
def fromIncidence (i : minerva.potentia.quiver.Incidence) : potentia.quiver.Incidence :=
  ⟨i.source, i.target⟩

def toArrows {A : Std.Usize} (arrows : Array potentia.quiver.Incidence A) :
    Array minerva.potentia.quiver.Incidence A :=
  ⟨arrows.val.map toIncidence, by simp⟩
def fromArrows {A : Std.Usize} (arrows : Array minerva.potentia.quiver.Incidence A) :
    Array potentia.quiver.Incidence A :=
  ⟨arrows.val.map fromIncidence, by simp⟩

def toQuiver {T : Type} {V A : Std.Usize} (q : potentia.quiver.Quiv T V A) :
    minerva.potentia.quiver.Quiv T V A := ⟨q.vertices, toArrows q.arrows, q._identity⟩
def fromQuiver {T : Type} {V A : Std.Usize} (q : minerva.potentia.quiver.Quiv T V A) :
    potentia.quiver.Quiv T V A := ⟨q.vertices, fromArrows q.arrows, q._identity⟩

def toPath {T : Type} {V A CAP : Std.Usize} (p : potentia.path.Path T V A CAP) :
    minerva.potentia.path.Path T V A CAP :=
  ⟨toQuiver p.quiv, p.source, p.target, p.word, p.length⟩
def fromPath {T : Type} {V A CAP : Std.Usize} (p : minerva.potentia.path.Path T V A CAP) :
    potentia.path.Path T V A CAP :=
  ⟨fromQuiver p.quiv, p.source, p.target, p.word, p.length⟩

def toEndpoint : potentia.error.PotentiaEndpoint → minerva.potentia.error.Endpoint
  | .Source => .Source
  | .Target => .Target
def toQuivError (error : potentia.error.QuivError) : minerva.potentia.error.QuivError :=
  ⟨error.arrow, toEndpoint error.endpoint, error.vertex, error.vertices⟩

/-- Convert the inner Rust value and error while retaining the existing outer
failure and divergence carriers. -/
def transfer {A B E F : Type} (value : A → B) (error : E → F) (result : Computation A E) :
    Computation B F := chain (mapError error result) (fun output => ok (.Ok (value output)))

theorem from_to_arrows {A : Std.Usize} (arrows : Array potentia.quiver.Incidence A) :
    fromArrows (toArrows arrows) = arrows := by
  apply Subtype.ext
  simp [fromArrows, toArrows, List.map_map, Function.comp_def, fromIncidence, toIncidence]

theorem to_from_arrows {A : Std.Usize} (arrows : Array minerva.potentia.quiver.Incidence A) :
    toArrows (fromArrows arrows) = arrows := by
  apply Subtype.ext
  simp [fromArrows, toArrows, List.map_map, Function.comp_def, fromIncidence, toIncidence]

theorem from_to_quiver {T : Type} {V A : Std.Usize} (q : potentia.quiver.Quiv T V A) :
    fromQuiver (toQuiver q) = q := by
  cases q
  simp [fromQuiver, toQuiver, from_to_arrows]

theorem to_from_quiver {T : Type} {V A : Std.Usize} (q : minerva.potentia.quiver.Quiv T V A) :
    toQuiver (fromQuiver q) = q := by
  cases q
  simp [fromQuiver, toQuiver, to_from_arrows]

theorem from_to_path {T : Type} {V A CAP : Std.Usize} (p : potentia.path.Path T V A CAP) :
    fromPath (toPath p) = p := by
  cases p
  simp [fromPath, toPath, from_to_quiver]

theorem to_from_path {T : Type} {V A CAP : Std.Usize} (p : minerva.potentia.path.Path T V A CAP) :
    toPath (fromPath p) = p := by
  cases p
  simp [fromPath, toPath, to_from_quiver]

private abbrev DirectIter :=
  core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter potentia.quiver.Incidence)
private abbrev KripkeIter :=
  core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter minerva.potentia.quiver.Incidence)

private theorem quiver_loop_commutes {T : Type} {V A : Std.Usize}
    (vertices : Array T V) (arrows : Array potentia.quiver.Incidence A) (position : Std.Usize) :
    transfer toQuiver toQuivError
      (potentia.quiver.Quiv.new_loop
        (⟨⟨Array.to_slice arrows, position.val⟩, position⟩ : DirectIter) vertices arrows) =
      minerva.potentia.quiver.Quiv.new_loop
        (⟨⟨Array.to_slice (toArrows arrows), position.val⟩, position⟩ : KripkeIter)
        vertices (toArrows arrows) := by
  rw [potentia.quiver.Quiv.new_loop, loop.eq_1]
  rw [minerva.potentia.quiver.Quiv.new_loop, loop.eq_1]
  by_cases before : position.val < A.val
  · have bound : position.val < arrows.val.length := by simpa using before
    obtain ⟨next, increment, nextValue⟩ := spec_imp_exists
      (Std.Usize.add_spec (x := position) (y := 1#usize) (by scalar_tac))
    have nextVal : next.val = position.val + 1 := by simpa using nextValue
    have directNext : core.iter.adapters.enumerate.IteratorEnumerate.next
        (core.iter.traits.iterator.IteratorSliceIter potentia.quiver.Incidence)
        (⟨⟨Array.to_slice arrows, position.val⟩, position⟩ : DirectIter) =
      ok (some (position, arrows.val[position.val]),
        (⟨⟨Array.to_slice arrows, next.val⟩, next⟩ : DirectIter)) := by
      simp [core.iter.adapters.enumerate.IteratorEnumerate.next,
        core.slice.iter.IteratorSliceIter.next, Array.to_slice, before, increment, nextVal]
    have kripkeNext : core.iter.adapters.enumerate.IteratorEnumerate.next
        (core.iter.traits.iterator.IteratorSliceIter minerva.potentia.quiver.Incidence)
        (⟨⟨Array.to_slice (toArrows arrows), position.val⟩, position⟩ : KripkeIter) =
      ok (some (position, toIncidence arrows.val[position.val]),
        (⟨⟨Array.to_slice (toArrows arrows), next.val⟩, next⟩ : KripkeIter)) := by
      simp [core.iter.adapters.enumerate.IteratorEnumerate.next,
        core.slice.iter.IteratorSliceIter.next, Array.to_slice, toArrows, before, increment, nextVal]
    simp only [potentia.quiver.Quiv.new_loop.body, minerva.potentia.quiver.Quiv.new_loop.body]
    rw [directNext, kripkeNext]
    simp only [bind_tc_ok]
    dsimp! only
    simp only [toIncidence, potentia.quiver.Quiv.validate_endpoint,
      minerva.potentia.quiver.Quiv.validate_endpoint]
    by_cases badSource : arrows.val[position.val].source ≥ V
    · simp [badSource, transfer, chain, mapError, toQuivError, toEndpoint,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from]
    · by_cases badTarget : arrows.val[position.val].target ≥ V
      · simp [badSource, badTarget, transfer, chain, mapError, toQuivError, toEndpoint,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from]
      · simp only [if_neg badSource, if_neg badTarget, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTry.branch]
        exact quiver_loop_commutes vertices arrows next
  · simp [potentia.quiver.Quiv.new_loop.body, minerva.potentia.quiver.Quiv.new_loop.body,
      core.iter.adapters.enumerate.IteratorEnumerate.next,
      core.slice.iter.IteratorSliceIter.next, Array.to_slice, toArrows, before,
      transfer, mapError, chain, toQuiver]
termination_by A.val - position.val
decreasing_by omega

/-- Both actual extracted constructors agree after explicit conversion, for
every input, including the full error and its first failing endpoint. -/
theorem quiver_new_commutes {T : Type} {V A : Std.Usize}
    (vertices : Array T V) (arrows : Array potentia.quiver.Incidence A) :
    transfer toQuiver toQuivError (potentia.quiver.Quiv.new vertices arrows) =
      minerva.potentia.quiver.Quiv.new vertices (toArrows arrows) := by
  simpa [potentia.quiver.Quiv.new, minerva.potentia.quiver.Quiv.new, lift,
    core.slice.Slice.iter, core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default] using quiver_loop_commutes vertices arrows 0#usize

/-- Every path refusal keeps its original fields across the nominal boundary. -/
def toPathError : potentia.error.PotentiaPathError → minerva.potentia.error.PathError
  | .VertexOutOfBounds vertex vertices => .VertexOutOfBounds vertex vertices
  | .ArrowOutOfBounds position arrow arrows => .ArrowOutOfBounds position arrow arrows
  | .Disconnected position expected actual => .Disconnected position expected actual
  | .WrongQuiv => .WrongQuiv
  | .NotComposable target source => .NotComposable target source
  | .Capacity needed capacity => .Capacity needed capacity
  | .LengthOverflow => .LengthOverflow
  | .InvalidRange start finish length => .InvalidRange start finish length

private abbrev WordIter :=
  core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Std.Usize)

private theorem path_loop_commutes {A CAP : Std.Usize}
    (arrows : Array potentia.quiver.Incidence A) (word : Slice Std.Usize)
    (position : Std.Usize) (indices : Array Std.Usize CAP) (target : Std.Usize) :
    transfer id toPathError
      (potentia.path.Path.admit_word_loop
        (⟨⟨word, position.val⟩, position⟩ : WordIter) arrows indices target) =
      minerva.potentia.path.Path.admit_word_loop
        (⟨⟨word, position.val⟩, position⟩ : WordIter) (toArrows arrows) indices target := by
  rw [potentia.path.Path.admit_word_loop, loop.eq_1]
  rw [minerva.potentia.path.Path.admit_word_loop, loop.eq_1]
  simp only [potentia.path.Path.admit_word_loop.body,
    minerva.potentia.path.Path.admit_word_loop.body]
  by_cases before : position.val < word.val.length
  · obtain ⟨next, increment, nextValue⟩ := spec_imp_exists
      (Std.Usize.add_spec (x := position) (y := 1#usize) (by
        have := word.property
        scalar_tac))
    have nextVal : next.val = position.val + 1 := by simpa using nextValue
    have nextRun : core.iter.adapters.enumerate.IteratorEnumerate.next
        (core.iter.traits.iterator.IteratorSliceIter Std.Usize)
        (⟨⟨word, position.val⟩, position⟩ : WordIter) =
      ok (some (position, word.val[position.val]),
        (⟨⟨word, next.val⟩, next⟩ : WordIter)) := by
      simp [core.iter.adapters.enumerate.IteratorEnumerate.next,
        core.slice.iter.IteratorSliceIter.next, before, increment, nextVal]
      rfl
    rw [nextRun]
    simp only [bind_tc_ok]
    dsimp! only
    simp only [lift, bind_tc_ok, core.slice.Slice.get, core.slice.index.Usize.get,
      Array.to_slice, toArrows, Slice.getElem?_Usize_eq, List.getElem?_map]
    cases lookup : arrows.val[(word.val[position.val]).val]? with
    | none =>
        simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, transfer, mapError, chain, toPathError]
    | some incidence =>
        simp only [Option.map_some, core.option.Option.ok_or, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTry.branch,
          potentia.quiver.Incidence.impl.source, minerva.potentia.quiver.Incidence.impl.source,
          toIncidence]
        by_cases disconnected : (incidence.source != target) = true
        · simp [disconnected, transfer, mapError, chain, toPathError]
        · simp only [disconnected, Bool.false_eq_true, if_false]
          cases update : Array.update indices position word.val[position.val] with
          | fail error => simp [transfer, mapError, chain]
          | div => simp [transfer, mapError, chain]
          | ok updated =>
              simp only [bind_tc_ok, potentia.quiver.Incidence.impl.target,
                minerva.potentia.quiver.Incidence.impl.target]
              have recurse := path_loop_commutes arrows word next updated incidence.target
              simp only [potentia.path.Path.admit_word_loop,
                minerva.potentia.path.Path.admit_word_loop,
                potentia.path.Path.admit_word_loop.body, minerva.potentia.path.Path.admit_word_loop.body,
                lift, bind_tc_ok, core.slice.Slice.get, core.slice.index.Usize.get,
                Array.to_slice, toArrows, Slice.getElem?_Usize_eq, List.getElem?_map,
                core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
                potentia.quiver.Incidence.impl.source, minerva.potentia.quiver.Incidence.impl.source,
                potentia.quiver.Incidence.impl.target, minerva.potentia.quiver.Incidence.impl.target] at recurse
              dsimp! only at recurse
              exact recurse
  · simp [core.iter.adapters.enumerate.IteratorEnumerate.next,
      core.slice.iter.IteratorSliceIter.next, before, transfer, mapError, chain]
termination_by word.val.length - position.val
decreasing_by omega

private theorem admit_word_commutes {T : Type} {V A : Std.Usize} (CAP : Std.Usize)
    (arrows : Array potentia.quiver.Incidence A) (source : Std.Usize) (word : Slice Std.Usize) :
    transfer id toPathError (potentia.path.Path.admit_word T V CAP arrows source word) =
      minerva.potentia.path.Path.admit_word T V CAP (toArrows arrows) source word := by
  simpa [potentia.path.Path.admit_word, minerva.potentia.path.Path.admit_word,
    core.slice.Slice.iter, core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default] using
    path_loop_commutes arrows word 0#usize (Array.repeat CAP 0#usize) source

/-- The actual path constructors agree for all inputs: complete buffers and
endpoints on success, and exact refusals, outer errors and divergence otherwise. -/
theorem path_new_commutes {T : Type} {V A : Std.Usize} (CAP : Std.Usize)
    (q : potentia.quiver.Quiv T V A) (source : Std.Usize) (word : Slice Std.Usize) :
    transfer toPath toPathError (potentia.path.Path.new CAP q source word) =
      minerva.potentia.path.Path.new CAP (toQuiver q) source word := by
  simp only [potentia.path.Path.new, minerva.potentia.path.Path.new]
  by_cases badSource : source ≥ V
  · simp [badSource, transfer, mapError, chain, toPathError]
  · simp only [if_neg badSource, potentia.path.Path.check_capacity,
      minerva.potentia.path.Path.check_capacity]
    by_cases badCapacity : Slice.len word > CAP
    · simp [badCapacity, transfer, mapError, chain, toPathError,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from]
    · simp only [if_neg badCapacity, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
        potentia.quiver.Quiv.incidences, minerva.potentia.quiver.Quiv.incidences, toQuiver]
      rw [← admit_word_commutes (T := T) (V := V) CAP q.arrows source word]
      cases run : potentia.path.Path.admit_word T V CAP q.arrows source word with
      | fail error => simp [transfer, mapError, chain]
      | div => simp [transfer, mapError, chain]
      | ok result => cases result with
        | Err error =>
            simp [transfer, mapError, chain,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              core.convert.FromSame.from]
        | Ok pair =>
            rcases pair with ⟨indices, target⟩
            rfl

/-- The receiver-bound entry shares the same exact computation correspondence. -/
theorem quiver_path_commutes {T : Type} {V A : Std.Usize} (CAP : Std.Usize)
    (q : potentia.quiver.Quiv T V A) (source : Std.Usize) (word : Slice Std.Usize) :
    transfer toPath toPathError (potentia.quiver.Quiv.path CAP q source word) =
      minerva.potentia.quiver.Quiv.path CAP (toQuiver q) source word :=
  path_new_commutes CAP q source word

/-- Conversion retains the production prefix accessor, including failed reads. -/
theorem arrow_indices_commutes {T : Type} {V A CAP : Std.Usize}
    (p : potentia.path.Path T V A CAP) :
    potentia.path.Path.arrow_indices p = minerva.potentia.path.Path.arrow_indices (toPath p) := rfl

/-- Conversion preserves the occurrence transition system, including parallel
arrows whose labels and endpoints happen to agree. -/
theorem incidence_system_to (arrows : List potentia.quiver.Incidence) :
    Minerva.Verification.KripkeQuiver.incidenceSystem (arrows.map toIncidence) =
      incidenceSystem arrows := by
  unfold Minerva.Verification.KripkeQuiver.incidenceSystem incidenceSystem
  apply congrArg MinervaOrder.Spine.LTS.mk
  funext source arrow target
  apply propext
  simp [toIncidence]

/-- The two path predicates use the same complete occurrence word and endpoints. -/
theorem incidence_path_iff {T : Type} {V A : Std.Usize}
    (q : potentia.quiver.Quiv T V A) (word : List Std.Usize) (source target : Std.Usize) :
    (Minerva.Verification.KripkeQuiver.incidenceSystem (toQuiver q).arrows.val).Path
        word source target ↔ (incidenceSystem q.arrows.val).Path word source target := by
  simp only [toQuiver, toArrows, incidence_system_to]

/-- Evidence from the actual Kripke constructor supplies the same incidence
invariant as direct admission after conversion back to its nominal carrier. -/
theorem kripke_quiver_new_valid {T : Type} {V A : Std.Usize}
    (vertices : Array T V) (arrows : Array minerva.potentia.quiver.Incidence A)
    (output : minerva.potentia.quiver.Quiv T V A)
    (returned : minerva.potentia.quiver.Quiv.new vertices arrows = ok (.Ok output)) :
    QuiverValid (fromQuiver output) := by
  have same := quiver_new_commutes vertices (fromArrows arrows)
  rw [to_from_arrows, returned] at same
  cases run : potentia.quiver.Quiv.new vertices (fromArrows arrows) with
  | fail error => simp [run, transfer, mapError, chain] at same
  | div => simp [run, transfer, mapError, chain] at same
  | ok result => cases result with
    | Err error => simp [run, transfer, mapError, chain] at same
    | Ok q =>
        have equal : toQuiver q = output := by simpa [run, transfer, mapError, chain] using same
        rw [← equal, from_to_quiver]
        exact ((quiver_new_success_iff vertices (fromArrows arrows) q).mp run).2

/-- A direct admitted path is accepted by the older receiver's actual path
entry after conversion, with the complete generated record retained. -/
theorem quiver_path_success_to {T : Type} {V A CAP : Std.Usize}
    (q : potentia.quiver.Quiv T V A) (source : Std.Usize) (word : Slice Std.Usize)
    (output : potentia.path.Path T V A CAP)
    (returned : potentia.quiver.Quiv.path CAP q source word = ok (.Ok output)) :
    minerva.potentia.quiver.Quiv.path CAP (toQuiver q) source word = ok (.Ok (toPath output)) := by
  rw [← quiver_path_commutes, returned]
  rfl

end Minerva.Verification.Potentia.KripkeBridge

/-- info: 'Minerva.Verification.Potentia.KripkeBridge.toIncidence' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.KripkeBridge.toIncidence
/-- info: 'Minerva.Verification.Potentia.KripkeBridge.fromIncidence' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.KripkeBridge.fromIncidence
/-- info: 'Minerva.Verification.Potentia.KripkeBridge.toArrows' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.KripkeBridge.toArrows
/-- info: 'Minerva.Verification.Potentia.KripkeBridge.fromArrows' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.KripkeBridge.fromArrows
/-- info: 'Minerva.Verification.Potentia.KripkeBridge.toQuiver' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.KripkeBridge.toQuiver
/-- info: 'Minerva.Verification.Potentia.KripkeBridge.fromQuiver' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.KripkeBridge.fromQuiver
/-- info: 'Minerva.Verification.Potentia.KripkeBridge.toPath' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.KripkeBridge.toPath
/-- info: 'Minerva.Verification.Potentia.KripkeBridge.fromPath' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.KripkeBridge.fromPath
/-- info: 'Minerva.Verification.Potentia.KripkeBridge.toEndpoint' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.KripkeBridge.toEndpoint
/-- info: 'Minerva.Verification.Potentia.KripkeBridge.toQuivError' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.KripkeBridge.toQuivError
/-- info: 'Minerva.Verification.Potentia.KripkeBridge.transfer' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.KripkeBridge.transfer
/-- info: 'Minerva.Verification.Potentia.KripkeBridge.from_to_arrows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.KripkeBridge.from_to_arrows
/-- info: 'Minerva.Verification.Potentia.KripkeBridge.to_from_arrows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.KripkeBridge.to_from_arrows
/-- info: 'Minerva.Verification.Potentia.KripkeBridge.from_to_quiver' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.KripkeBridge.from_to_quiver
/-- info: 'Minerva.Verification.Potentia.KripkeBridge.to_from_quiver' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.KripkeBridge.to_from_quiver
/-- info: 'Minerva.Verification.Potentia.KripkeBridge.from_to_path' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.KripkeBridge.from_to_path
/-- info: 'Minerva.Verification.Potentia.KripkeBridge.to_from_path' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.KripkeBridge.to_from_path
/-- info: 'Minerva.Verification.Potentia.KripkeBridge.quiver_new_commutes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.KripkeBridge.quiver_new_commutes
/-- info: 'Minerva.Verification.Potentia.KripkeBridge.toPathError' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.KripkeBridge.toPathError
/-- info: 'Minerva.Verification.Potentia.KripkeBridge.path_new_commutes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.KripkeBridge.path_new_commutes
/-- info: 'Minerva.Verification.Potentia.KripkeBridge.quiver_path_commutes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.KripkeBridge.quiver_path_commutes
/-- info: 'Minerva.Verification.Potentia.KripkeBridge.arrow_indices_commutes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.KripkeBridge.arrow_indices_commutes
/-- info: 'Minerva.Verification.Potentia.KripkeBridge.incidence_system_to' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.KripkeBridge.incidence_system_to
/-- info: 'Minerva.Verification.Potentia.KripkeBridge.incidence_path_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.KripkeBridge.incidence_path_iff
/-- info: 'Minerva.Verification.Potentia.KripkeBridge.kripke_quiver_new_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.KripkeBridge.kripke_quiver_new_valid
/-- info: 'Minerva.Verification.Potentia.KripkeBridge.quiver_path_success_to' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.KripkeBridge.quiver_path_success_to
