import Minerva.Verification.Potentia.NerveAdmission

namespace Minerva.Verification.Potentia.NerveExamples
open Aeneas Aeneas.Std Result potentia nerve
open MinervaOrder.Spine
open MinervaExtract.ResultModel.Dependent

private def carrier : quiver.Quiv Unit 1#usize 1#usize :=
  ⟨⟨[()], by decide⟩, ⟨[⟨0#usize, 0#usize⟩], by decide⟩, 0#u8⟩
private def emptyWord : Slice Std.Usize := ⟨[], by simp⟩
private def loopWord : Slice Std.Usize := ⟨[0#usize], by simp; scalar_tac⟩
private def repeated : Array Std.Usize 3#usize := ⟨[0#usize, 0#usize, 0#usize], by decide⟩
private def singleton : Array Std.Usize 1#usize := ⟨[0#usize], by decide⟩

private theorem repeated_valid : NerveCutsValid 0#usize repeated := by
  refine ⟨by decide, ?_, ?_, rfl, rfl⟩
  · intro i bound
    have : i < 3 := by simpa using bound
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
      simp [nerveCut, repeated]
  · intro i bound positive
    have : i < 3 := by simpa using bound
    rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl <;>
      simp [nerveCut, repeated]

private theorem singleton_valid : NerveCutsValid 0#usize singleton := by
  refine ⟨by decide, ?_, ?_, rfl, rfl⟩
  · intro i bound
    have : i = 0 := by simp at bound; omega
    subst i
    decide
  · intro i bound positive
    simp at bound
    omega

/-- Actual empty-path admission feeds a zero-capacity nerve with repeated cuts.
The dependent read uses the returned array and its admitted vertex count. -/
theorem zero_capacity_repeated_cuts :
    ∃ (path : potentia.path.Path Unit 1#usize 1#usize 0#usize)
      (output : {raw : Nerve Unit 1#usize 1#usize 3#usize 0#usize // NerveWitness path repeated raw}),
      potentia.path.Path.new 0#usize carrier 0#usize emptyWord = ok (.Ok path) ∧
      certifyNerve path repeated = ok (.Ok output) ∧
      output.val = ⟨path, repeated⟩ ∧
      (nerveCutOffset output ⟨1, by decide⟩).val = 0 ∧
      (nerveLastVertex output).val = 2 := by
  obtain ⟨path, returned, _, _, _, length, _, _, _⟩ :=
    path_new_complete 0#usize carrier 0#usize 0#usize emptyWord
      (by decide) (by simp [emptyWord]) (LTS.Path.nil _)
  have zero : path.length = 0#usize := by
    apply UScalar.eq_of_val_eq
    simpa [emptyWord] using congrArg UScalar.val length
  let output : {raw : Nerve Unit 1#usize 1#usize 3#usize 0#usize // NerveWitness path repeated raw} :=
    ⟨⟨path, repeated⟩, rfl, by simpa [zero] using repeated_valid⟩
  refine ⟨path, output, returned, ?_, rfl, rfl, rfl⟩
  apply (certifyNerve_success path repeated output).mpr
  exact (nerve_new_success_iff path repeated output.val).mpr ⟨rfl, by simpa [zero] using repeated_valid⟩

/-- A one-vertex subdivision is admitted precisely on an empty complete word. -/
theorem singleton_empty_word :
    ∃ (path : potentia.path.Path Unit 1#usize 1#usize 0#usize)
      (output : {raw : Nerve Unit 1#usize 1#usize 1#usize 0#usize // NerveWitness path singleton raw}),
      potentia.path.Path.new 0#usize carrier 0#usize emptyWord = ok (.Ok path) ∧
      certifyNerve path singleton = ok (.Ok output) ∧
      (nerveCutOffset output (nerveLastVertex output)).val = 0 := by
  obtain ⟨path, returned, _, _, _, length, _, _, _⟩ :=
    path_new_complete 0#usize carrier 0#usize 0#usize emptyWord
      (by decide) (by simp [emptyWord]) (LTS.Path.nil _)
  have zero : path.length = 0#usize := by
    apply UScalar.eq_of_val_eq
    simpa [emptyWord] using congrArg UScalar.val length
  let output : {raw : Nerve Unit 1#usize 1#usize 1#usize 0#usize // NerveWitness path singleton raw} :=
    ⟨⟨path, singleton⟩, rfl, by simpa [zero] using singleton_valid⟩
  refine ⟨path, output, returned, ?_, rfl⟩
  apply (certifyNerve_success path singleton output).mpr
  exact (nerve_new_success_iff path singleton output.val).mpr ⟨rfl, by simpa [zero] using singleton_valid⟩

/-- Empty cuts refuse normally, retaining the exact diagnostic through erasure. -/
theorem empty_cuts_refused {T : Type} {V A CAP : Std.Usize}
    (path : potentia.path.Path T V A CAP) :
    Nerve.new path (⟨[], by decide⟩ : Array Std.Usize 0#usize) = ok (.Err .Empty) ∧
      chain (certifyNerve path (⟨[], by decide⟩ : Array Std.Usize 0#usize))
        (fun output => ok (.Ok output.val)) = ok (.Err .Empty) := by
  have refused : Nerve.new path (⟨[], by decide⟩ : Array Std.Usize 0#usize) = ok (.Err .Empty) := by
    simp [Nerve.new, potentia.path.Path.len, Nerve.validate_cuts,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from]
  exact ⟨refused, (certifyNerve_erases path _).trans refused⟩

private theorem loop_incidence :
    (incidenceSystem carrier.arrows.val).Path loopWord.val 0#usize 0#usize := by
  apply LTS.Path.cons (q := 0#usize)
  · exact ⟨by decide, rfl, rfl⟩
  · exact LTS.Path.nil _

private theorem add_next (position next : Std.Usize) (value : next.val = position.val + 1) :
    position + 1#usize = ok next := by
  obtain ⟨actual, run, actualValue⟩ := Aeneas.Std.WP.spec_imp_exists
    (Std.Usize.add_spec (x := position) (y := 1#usize) (by
      have := next.hBounds
      scalar_tac))
  have same : actual = next := UScalar.eq_of_val_eq (by simpa [value] using actualValue)
  simpa [same] using run

private theorem sub_previous (position previous : Std.Usize)
    (positive : 0 < position.val) (value : previous.val = position.val - 1) :
    position - 1#usize = ok previous := by
  obtain ⟨actual, run, actualValue⟩ := Aeneas.Std.WP.spec_imp_exists
    (Std.Usize.sub_spec (x := position) (y := 1#usize) (by scalar_tac))
  have same : actual = previous := UScalar.eq_of_val_eq (by simpa [value] using actualValue.1)
  simpa [same] using run

private theorem cuts_unroll {POINTS : Std.Usize} (cuts : Array Std.Usize POINTS)
    (length position : Std.Usize) :
    Nerve.validate_cuts_loop cuts length position = (do
      let flow ← Nerve.validate_cuts_loop.body cuts length position
      match flow with
      | .cont next => Nerve.validate_cuts_loop cuts length next
      | .done result => ok result) := by
  rw [Nerve.validate_cuts_loop, loop.eq_1]
  cases Nerve.validate_cuts_loop.body cuts length position with
  | fail _ => rfl
  | div => rfl
  | ok flow => cases flow <;> simp only [bind_tc_ok, Nerve.validate_cuts_loop]

private theorem constructor_refusal {T : Type} {V A POINTS CAP : Std.Usize}
    (path : potentia.path.Path T V A CAP) (cuts : Array Std.Usize POINTS) (error : error.NerveError)
    (refused : Nerve.validate_cuts T V A CAP cuts path.length = ok (.Err error)) :
    Nerve.new path cuts = ok (.Err error) := by
  simp [Nerve.new, potentia.path.Path.len, refused,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame.from]

/-- A decrease refuses at its actual position before checking later cuts. -/
theorem decreasing_cuts_refused {T : Type} {V A CAP : Std.Usize}
    (path : potentia.path.Path T V A CAP) (length : path.length = 2#usize) :
    Nerve.new path (⟨[0#usize, 2#usize, 1#usize, 2#usize], by decide⟩ : Array Std.Usize 4#usize) =
      ok (.Err (.NotMonotone 2#usize)) := by
  apply constructor_refusal
  simp only [length, Nerve.validate_cuts]
  have add01 := add_next 0#usize 1#usize (by simp)
  have add12 := add_next 1#usize 2#usize (by simp)
  have sub10 := sub_previous 1#usize 0#usize (by simp) (by simp)
  have sub21 := sub_previous 2#usize 1#usize (by simp) (by simp)
  rw [cuts_unroll]
  simp [Nerve.validate_cuts_loop.body, Array.index_usize, add01]
  rw [cuts_unroll]
  simp [Nerve.validate_cuts_loop.body, Array.index_usize, add12, sub10]
  rw [cuts_unroll]
  simp [Nerve.validate_cuts_loop.body, Array.index_usize, sub21]

/-- An out-of-bounds cut takes precedence over endpoint completeness. -/
theorem out_of_bounds_cuts_refused {T : Type} {V A CAP : Std.Usize}
    (path : potentia.path.Path T V A CAP) (length : path.length = 2#usize) :
    Nerve.new path (⟨[1#usize, 3#usize], by decide⟩ : Array Std.Usize 2#usize) =
      ok (.Err (.CutOutOfBounds 1#usize 3#usize 2#usize)) := by
  apply constructor_refusal
  simp only [length, Nerve.validate_cuts]
  have add01 := add_next 0#usize 1#usize (by simp)
  rw [cuts_unroll]
  simp [Nerve.validate_cuts_loop.body, Array.index_usize, add01]
  rw [cuts_unroll]
  simp [Nerve.validate_cuts_loop.body, Array.index_usize]

/-- An earlier decrease wins over a later out-of-bounds cut. -/
theorem decreasing_precedes_later_bounds {T : Type} {V A CAP : Std.Usize}
    (path : potentia.path.Path T V A CAP) (length : path.length = 2#usize) :
    Nerve.new path (⟨[0#usize, 2#usize, 1#usize, 3#usize], by decide⟩ : Array Std.Usize 4#usize) =
      ok (.Err (.NotMonotone 2#usize)) := by
  apply constructor_refusal
  simp only [length, Nerve.validate_cuts]
  have add01 := add_next 0#usize 1#usize (by simp)
  have add12 := add_next 1#usize 2#usize (by simp)
  have sub10 := sub_previous 1#usize 0#usize (by simp) (by simp)
  have sub21 := sub_previous 2#usize 1#usize (by simp) (by simp)
  rw [cuts_unroll]
  simp [Nerve.validate_cuts_loop.body, Array.index_usize, add01]
  rw [cuts_unroll]
  simp [Nerve.validate_cuts_loop.body, Array.index_usize, add12, sub10]
  rw [cuts_unroll]
  simp [Nerve.validate_cuts_loop.body, Array.index_usize, sub21]

/-- A bounded monotone array still refuses an incomplete final offset. -/
theorem incomplete_spine_refused {T : Type} {V A CAP : Std.Usize}
    (path : potentia.path.Path T V A CAP) (length : path.length = 2#usize) :
    Nerve.new path (⟨[0#usize, 1#usize], by decide⟩ : Array Std.Usize 2#usize) =
      ok (.Err (.IncompleteSpine 0#usize 1#usize 2#usize)) := by
  apply constructor_refusal
  simp only [length, Nerve.validate_cuts]
  have add01 := add_next 0#usize 1#usize (by simp)
  have add12 := add_next 1#usize 2#usize (by simp)
  have sub10 := sub_previous 1#usize 0#usize (by simp) (by simp)
  have sub21 := sub_previous 2#usize 1#usize (by simp) (by simp)
  rw [cuts_unroll]
  simp [Nerve.validate_cuts_loop.body, Array.index_usize, add01]
  rw [cuts_unroll]
  simp [Nerve.validate_cuts_loop.body, Array.index_usize, add12, sub10]
  rw [cuts_unroll]
  simp [Nerve.validate_cuts_loop.body, Array.index_usize, sub21]

/-- Equal object endpoints retain distinct complete generator words.
The singleton identity subdivision cannot admit a nonempty loop. -/
theorem nonempty_loop_distinct_from_identity :
    ∃ (identity : potentia.path.Path Unit 1#usize 1#usize 1#usize)
      (loopPath : potentia.path.Path Unit 1#usize 1#usize 1#usize),
      potentia.path.Path.new 1#usize carrier 0#usize emptyWord = ok (.Ok identity) ∧
      potentia.path.Path.new 1#usize carrier 0#usize loopWord = ok (.Ok loopPath) ∧
      identity.source = loopPath.source ∧ identity.target = loopPath.target ∧
      identity.length = 0#usize ∧ loopPath.length = 1#usize ∧ identity ≠ loopPath ∧
      ∀ output, Nerve.new loopPath singleton ≠ ok (.Ok output) := by
  obtain ⟨identity, identityRun, _, identityStart, identityEnd, identityLength, _, _, _⟩ :=
    path_new_complete 1#usize carrier 0#usize 0#usize emptyWord
      (by decide) (by simp [emptyWord]) (LTS.Path.nil _)
  obtain ⟨loopPath, loopRun, _, loopStart, loopEnd, loopLength, _, _, _⟩ :=
    path_new_complete 1#usize carrier 0#usize 0#usize loopWord
      (by decide) (by simp [loopWord]) loop_incidence
  have zero : identity.length = 0#usize := by
    apply UScalar.eq_of_val_eq
    simpa [emptyWord] using congrArg UScalar.val identityLength
  have one : loopPath.length = 1#usize := by
    apply UScalar.eq_of_val_eq
    simpa [loopWord] using congrArg UScalar.val loopLength
  refine ⟨identity, loopPath, identityRun, loopRun, identityStart.trans loopStart.symm,
    identityEnd.trans loopEnd.symm, zero, one, ?_, ?_⟩
  · intro same
    have impossible := zero.symm.trans ((congrArg potentia.path.Path.length same).trans one)
    have : (0 : Nat) = 1 := congrArg UScalar.val impossible
    omega
  · intro output returned
    have valid := ((nerve_new_success_iff loopPath singleton output).mp returned).2
    have impossible := valid.last
    simp [singleton, nerveCut, one] at impossible

example (_raw : Nerve Unit 1#usize 1#usize 3#usize 0#usize) : True := by
  let vertex : Fin 3 := ⟨1, by decide⟩
  fail_if_success
    have wrong := nerveCutOffset _raw vertex
  trivial

end Minerva.Verification.Potentia.NerveExamples

/-- info: 'Minerva.Verification.Potentia.NerveExamples.zero_capacity_repeated_cuts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.NerveExamples.zero_capacity_repeated_cuts
/-- info: 'Minerva.Verification.Potentia.NerveExamples.singleton_empty_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.NerveExamples.singleton_empty_word
/-- info: 'Minerva.Verification.Potentia.NerveExamples.empty_cuts_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.NerveExamples.empty_cuts_refused
/-- info: 'Minerva.Verification.Potentia.NerveExamples.decreasing_cuts_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.NerveExamples.decreasing_cuts_refused
/-- info: 'Minerva.Verification.Potentia.NerveExamples.out_of_bounds_cuts_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.NerveExamples.out_of_bounds_cuts_refused
/-- info: 'Minerva.Verification.Potentia.NerveExamples.decreasing_precedes_later_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.NerveExamples.decreasing_precedes_later_bounds
/-- info: 'Minerva.Verification.Potentia.NerveExamples.incomplete_spine_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.NerveExamples.incomplete_spine_refused
/-- info: 'Minerva.Verification.Potentia.NerveExamples.nonempty_loop_distinct_from_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.NerveExamples.nonempty_loop_distinct_from_identity
