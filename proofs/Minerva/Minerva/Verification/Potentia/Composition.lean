import Minerva.Verification.Potentia.Refinement

/-! Composition of the actual owned substitutions used by `PathMap::then`.
Each generator image has its own output budget; application budgets remain
independent of that admission boundary. -/
namespace Minerva.Verification.Potentia
open Aeneas Aeneas.Std Result ControlFlow WP potentia word_substitution
open MinervaExtract.ResultModel.Dependent

/-- Every first image is a valid input to the next substitution and its complete
expansion fits the chosen per-image capacity. -/
def CompositionFits {A IMAGE B NEXT : Std.Usize} (OUTPUT : Std.Usize)
    (first : WordSubstitution A IMAGE) (next : WordSubstitution B NEXT) : Prop :=
  ∀ (arrow : Std.Usize), arrow.val < A.val →
    WordValid B (imageWord first arrow) ∧ expandedLength next (imageWord first arrow) ≤ OUTPUT.val

/-- The actual result has admitted lengths and exactly the twice-substituted
image of every source generator. -/
structure CompositionWitness {A IMAGE B NEXT OUTPUT : Std.Usize}
    (first : WordSubstitution A IMAGE) (next : WordSubstitution B NEXT)
    (output : WordSubstitution A OUTPUT) : Prop where
  valid : ImagesValid output
  images : ∀ (arrow : Std.Usize), arrow.val < A.val →
    imageWord output arrow = expandedWord next (imageWord first arrow)

private def Prefix {A IMAGE B NEXT OUTPUT : Std.Usize}
    (first : WordSubstitution A IMAGE) (next : WordSubstitution B NEXT)
    (current : WordSubstitution A OUTPUT) (position : Std.Usize) : Prop :=
  ImagesValid current ∧ ∀ (arrow : Std.Usize), arrow.val < position.val → arrow.val < A.val →
    imageWord current arrow = expandedWord next (imageWord first arrow)

private theorem store_image {A OUTPUT : Std.Usize} (current : WordSubstitution A OUTPUT)
    (valid : ImagesValid current) (position : Std.Usize) (before : position.val < A.val)
    (expanded : ExpandedWord OUTPUT) (bounded : expanded.length.val ≤ OUTPUT.val) :
    ∃ words lengths,
      Array.update current.words position expanded.word = ok words ∧
      Array.update current.lengths position expanded.length = ok lengths ∧
      ImagesValid (⟨words, lengths⟩ : WordSubstitution A OUTPUT) ∧
      ∀ arrow : Std.Usize, imageWord (⟨words, lengths⟩ : WordSubstitution A OUTPUT) arrow =
        if arrow = position then expanded.word.val.take expanded.length.val else imageWord current arrow := by
  obtain ⟨words, wordRun, wordValue⟩ := spec_imp_exists
    (Array.update_spec current.words position expanded.word (by simpa using before))
  obtain ⟨lengths, lengthRun, lengthValue⟩ := spec_imp_exists
    (Array.update_spec current.lengths position expanded.length (by simpa using before))
  refine ⟨words, lengths, wordRun, lengthRun, ?_, ?_⟩
  · intro i bound
    change (lengths.val[i]'(by simpa using bound)).val ≤ OUTPUT.val
    rw [lengthValue]
    by_cases same : i = position.val
    · subst i
      simpa using bounded
    · simpa [List.getElem_set, same, Ne.symm same] using valid i bound
  · intro arrow
    by_cases same : arrow = position
    · subst arrow
      simp [imageWord, before, wordValue, lengthValue]
    · have different : arrow.val ≠ position.val := fun equal => same (UScalar.eq_of_val_eq equal)
      simp [imageWord, wordValue, lengthValue, same, Ne.symm different]

private theorem then_loop_complete {A IMAGE B NEXT OUTPUT : Std.Usize}
    (first : WordSubstitution A IMAGE) (next : WordSubstitution B NEXT)
    (firstValid : ImagesValid first) (nextValid : ImagesValid next)
    (fits : CompositionFits OUTPUT first next)
    (current : WordSubstitution A OUTPUT) (position : Std.Usize)
    (retained : Prefix first next current position) :
    ∃ output, WordSubstitution.then_loop first next current.words current.lengths position = ok (.Ok output) ∧
      CompositionWitness first next output := by
  rw [WordSubstitution.then_loop, loop.eq_1]
  simp only [WordSubstitution.then_loop.body]
  by_cases before : position < A
  · have beforeVal : position.val < A.val := by simpa using before
    obtain ⟨image, imageRun, imageValue⟩ := image_at_complete first firstValid position beforeVal
    obtain ⟨expanded, expansion, exactLength, bounded, exactWord⟩ :=
      expand_complete OUTPUT next nextValid image
        (by simpa [imageValue] using (fits position beforeVal).1)
        (by simpa [imageValue] using (fits position beforeVal).2)
    obtain ⟨words, lengths, wordRun, lengthRun, valid, images⟩ :=
      store_image current retained.1 position beforeVal expanded bounded
    obtain ⟨after, increment, afterValue⟩ := spec_imp_exists
      (Std.Usize.add_spec (x := position) (y := 1#usize) (by scalar_tac))
    have afterVal : after.val = position.val + 1 := by simpa using afterValue
    have retained' : Prefix first next (⟨words, lengths⟩ : WordSubstitution A OUTPUT) after := by
      refine ⟨valid, ?_⟩
      intro arrow bound within
      rw [images]
      by_cases same : arrow = position
      · simpa [same, imageValue] using exactWord
      · have different : arrow.val ≠ position.val := fun equal => same (UScalar.eq_of_val_eq equal)
        simp only [if_neg same]
        exact retained.2 arrow (by omega) within
    obtain ⟨output, run, witness⟩ := then_loop_complete first next firstValid nextValid fits
      ⟨words, lengths⟩ after retained'
    refine ⟨output, ?_, witness⟩
    simp only [if_pos before, imageRun, expansion, wordRun, lengthRun, increment, bind_tc_ok]
    exact run
  · have after : A.val ≤ position.val := by simpa using before
    have admitted : WordSubstitution.new current.words current.lengths = ok (.Ok current) :=
      (new_success_iff current.words current.lengths current).mpr ⟨rfl, retained.1⟩
    refine ⟨current, ?_, retained.1, ?_⟩
    · simp [before, admitted]
    · intro arrow within
      exact retained.2 arrow (by omega) within
termination_by A.val - position.val
decreasing_by scalar_tac

/-- Valid and fitting generator images complete the actual composition loop. -/
theorem then_complete {A IMAGE B NEXT : Std.Usize} (OUTPUT : Std.Usize)
    (first : WordSubstitution A IMAGE) (next : WordSubstitution B NEXT)
    (firstValid : ImagesValid first) (nextValid : ImagesValid next)
    (fits : CompositionFits OUTPUT first next) :
    ∃ output, WordSubstitution.then OUTPUT first next = ok (.Ok output) ∧
      CompositionWitness first next output := by
  let initial : WordSubstitution A OUTPUT :=
    ⟨Array.repeat A (Array.repeat OUTPUT 0#usize), Array.repeat A 0#usize⟩
  have retained : Prefix first next initial 0#usize := by
    refine ⟨?_, ?_⟩
    · intro i bound
      simp [initial, Array.repeat]
    · intro arrow before
      have : ¬ arrow.val < (0#usize).val := by simp
      contradiction
  exact then_loop_complete first next firstValid nextValid fits initial 0#usize retained

private theorem then_loop_fits {A IMAGE B NEXT OUTPUT : Std.Usize}
    (first : WordSubstitution A IMAGE) (next : WordSubstitution B NEXT)
    (firstValid : ImagesValid first) (nextValid : ImagesValid next)
    (current : WordSubstitution A OUTPUT) (position : Std.Usize) (output : WordSubstitution A OUTPUT)
    (returned : WordSubstitution.then_loop first next current.words current.lengths position = ok (.Ok output)) :
    ∀ (arrow : Std.Usize), arrow.val < A.val → position.val ≤ arrow.val →
      WordValid B (imageWord first arrow) ∧ expandedLength next (imageWord first arrow) ≤ OUTPUT.val := by
  rw [WordSubstitution.then_loop, loop.eq_1] at returned
  simp only [WordSubstitution.then_loop.body] at returned
  by_cases before : position < A
  · have beforeVal : position.val < A.val := by simpa using before
    obtain ⟨image, imageRun, imageValue⟩ := image_at_complete first firstValid position beforeVal
    simp only [if_pos before, imageRun, bind_tc_ok] at returned
    cases expansion : WordSubstitution.expand OUTPUT next image with
    | fail error => simp [expansion] at returned
    | div => simp [expansion] at returned
    | ok result => cases result with
      | Err error => simp [expansion] at returned
      | Ok expanded =>
        obtain ⟨wordValid, exactLength, bounded, exactWord⟩ := expand_success next nextValid image expanded expansion
        obtain ⟨words, wordRun, _⟩ := spec_imp_exists
          (Array.update_spec current.words position expanded.word (by simpa using beforeVal))
        obtain ⟨lengths, lengthRun, _⟩ := spec_imp_exists
          (Array.update_spec current.lengths position expanded.length (by simpa using beforeVal))
        obtain ⟨after, increment, afterValue⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := position) (y := 1#usize) (by scalar_tac))
        have afterVal : after.val = position.val + 1 := by simpa using afterValue
        simp only [expansion, wordRun, lengthRun, increment, bind_tc_ok] at returned
        change WordSubstitution.then_loop first next words lengths after = ok (.Ok output) at returned
        have rest := then_loop_fits first next firstValid nextValid ⟨words, lengths⟩ after output returned
        intro arrow within afterPosition
        by_cases same : arrow = position
        · subst arrow
          rw [imageValue] at wordValid exactLength
          exact ⟨wordValid, by omega⟩
        · have different : arrow.val ≠ position.val := fun equal => same (UScalar.eq_of_val_eq equal)
          exact rest arrow within (by omega)
  · intro arrow within afterPosition
    have : A.val ≤ position.val := by simpa using before
    omega
termination_by A.val - position.val
decreasing_by scalar_tac

/-- Every successful actual composition proves its entire admission domain and
the exact image law; callers need not supply composition or capacity evidence. -/
theorem then_success {A IMAGE B NEXT OUTPUT : Std.Usize}
    (first : WordSubstitution A IMAGE) (next : WordSubstitution B NEXT)
    (firstValid : ImagesValid first) (nextValid : ImagesValid next)
    (output : WordSubstitution A OUTPUT)
    (returned : WordSubstitution.then OUTPUT first next = ok (.Ok output)) :
    CompositionFits OUTPUT first next ∧ CompositionWitness first next output := by
  let initial : WordSubstitution A OUTPUT :=
    ⟨Array.repeat A (Array.repeat OUTPUT 0#usize), Array.repeat A 0#usize⟩
  have fits : CompositionFits OUTPUT first next := by
    intro arrow within
    exact then_loop_fits first next firstValid nextValid initial 0#usize output returned arrow within (by simp)
  obtain ⟨actual, run, witness⟩ := then_complete OUTPUT first next firstValid nextValid fits
  have same : actual = output := by simpa only [returned, Result.ok.injEq, core.result.Result.Ok.injEq] using run.symm
  subst actual
  exact ⟨fits, witness⟩

/-- With admitted input substitutions, success is exactly valid intermediate
occurrences and a fitting complete expansion of every generator image. -/
theorem then_exists_iff {A IMAGE B NEXT : Std.Usize} (OUTPUT : Std.Usize)
    (first : WordSubstitution A IMAGE) (next : WordSubstitution B NEXT)
    (firstValid : ImagesValid first) (nextValid : ImagesValid next) :
    (∃ output, WordSubstitution.then OUTPUT first next = ok (.Ok output)) ↔ CompositionFits OUTPUT first next := by
  constructor
  · rintro ⟨output, returned⟩
    exact (then_success first next firstValid nextValid output returned).1
  · intro fits
    obtain ⟨output, returned, _⟩ := then_complete OUTPUT first next firstValid nextValid fits
    exact ⟨output, returned⟩

/-- The pointwise generated image law extends to every complete source word. -/
theorem composition_expandedWord {A IMAGE B NEXT OUTPUT : Std.Usize}
    (first : WordSubstitution A IMAGE) (next : WordSubstitution B NEXT)
    (output : WordSubstitution A OUTPUT) (witness : CompositionWitness first next output)
    (input : List Std.Usize) (valid : WordValid A input) :
    expandedWord output input = expandedWord next (expandedWord first input) := by
  induction input with
  | nil => rfl
  | cons arrow tail ih =>
    have head := valid arrow (by simp)
    have tailValid : WordValid A tail := fun a mem => valid a (by simp [mem])
    simp only [expandedWord, List.flatMap_cons]
    rw [witness.images arrow head]
    rw [List.flatMap_append]
    exact congrArg (fun rest => expandedWord next (imageWord first arrow) ++ rest) (ih tailValid)

/-- Valid images extend occurrence validity along complete source words. -/
theorem expandedWord_valid {A IMAGE B : Std.Usize} (first : WordSubstitution A IMAGE)
    (images : ∀ (arrow : Std.Usize), arrow.val < A.val → WordValid B (imageWord first arrow))
    (input : List Std.Usize) (valid : WordValid A input) : WordValid B (expandedWord first input) := by
  intro arrow member
  obtain ⟨source, sourceMem, imageMem⟩ := List.mem_flatMap.mp member
  exact images source (valid source sourceMem) arrow imageMem

/-- Successful production compositions associate on complete occurrence words.
All four composition calls retain their independently selected image capacities. -/
theorem then_associative_words {A B C I J K IJ JK LEFT RIGHT : Std.Usize}
    (first : WordSubstitution A I) (second : WordSubstitution B J) (third : WordSubstitution C K)
    (firstValid : ImagesValid first) (secondValid : ImagesValid second) (thirdValid : ImagesValid third)
    (front : WordSubstitution A IJ) (back : WordSubstitution B JK)
    (left : WordSubstitution A LEFT) (right : WordSubstitution A RIGHT)
    (frontRun : WordSubstitution.then IJ first second = ok (.Ok front))
    (backRun : WordSubstitution.then JK second third = ok (.Ok back))
    (leftRun : WordSubstitution.then LEFT front third = ok (.Ok left))
    (rightRun : WordSubstitution.then RIGHT first back = ok (.Ok right))
    (input : List Std.Usize) (valid : WordValid A input) :
    expandedWord left input = expandedWord right input := by
  obtain ⟨frontFits, frontWitness⟩ := then_success first second firstValid secondValid front frontRun
  have backWitness := (then_success second third secondValid thirdValid back backRun).2
  have leftWitness := (then_success front third frontWitness.valid thirdValid left leftRun).2
  have rightWitness := (then_success first back firstValid backWitness.valid right rightRun).2
  rw [composition_expandedWord front third left leftWitness input valid,
    composition_expandedWord first second front frontWitness input valid,
    composition_expandedWord first back right rightWitness input valid,
    composition_expandedWord second third back backWitness (expandedWord first input)
      (expandedWord_valid first (fun arrow bound => (frontFits arrow bound).1) input valid)]

/-- When both actual execution routes succeed, composing first and expanding
once gives the same full word and length as two expansions joined by the actual
prefix accessor. This does not equate their intermediate capacity obligations. -/
theorem then_expand_agrees {A IMAGE B NEXT COMPOSED MIDDLE FINAL DIRECT : Std.Usize}
    (first : WordSubstitution A IMAGE) (next : WordSubstitution B NEXT)
    (firstValid : ImagesValid first) (nextValid : ImagesValid next)
    (composed : WordSubstitution A COMPOSED)
    (compositionRun : WordSubstitution.then COMPOSED first next = ok (.Ok composed))
    (input : Slice Std.Usize) (middle : ExpandedWord MIDDLE) (indices : Slice Std.Usize)
    (successive : ExpandedWord FINAL) (direct : ExpandedWord DIRECT)
    (firstRun : WordSubstitution.expand MIDDLE first input = ok (.Ok middle))
    (indicesRun : ExpandedWord.arrow_indices middle = ok indices)
    (nextRun : WordSubstitution.expand FINAL next indices = ok (.Ok successive))
    (directRun : WordSubstitution.expand DIRECT composed input = ok (.Ok direct)) :
    direct.word.val.take direct.length.val = successive.word.val.take successive.length.val ∧
      direct.length = successive.length := by
  have composedWitness := (then_success first next firstValid nextValid composed compositionRun).2
  obtain ⟨inputValid, _, middleBound, middleWord⟩ := expand_success first firstValid input middle firstRun
  obtain ⟨actual, actualRun, actualValue⟩ := arrow_indices_complete middle middleBound
  have same : actual = indices := by simpa only [indicesRun, Result.ok.injEq] using actualRun.symm
  subst actual
  have indicesValue : indices.val = expandedWord first input.val := actualValue.trans middleWord
  obtain ⟨_, _, nextBound, nextWord⟩ := expand_success next nextValid indices successive nextRun
  obtain ⟨_, _, directBound, directWord⟩ := expand_success composed composedWitness.valid input direct directRun
  have exactWord : direct.word.val.take direct.length.val = successive.word.val.take successive.length.val := by
    rw [directWord, nextWord, indicesValue,
      composition_expandedWord first next composed composedWitness input.val inputValid]
  refine ⟨exactWord, ?_⟩
  apply UScalar.eq_of_val_eq
  have lengths := congrArg List.length exactWord
  simpa only [List.length_take, Array.length_eq, Nat.min_eq_left directBound,
    Nat.min_eq_left nextBound] using lengths

/-- Proof refinement attaches the composition law to the actual generated
result, preserving its existing error and divergence behavior. -/
def certifyComposition {A IMAGE B NEXT : Std.Usize} (OUTPUT : Std.Usize)
    (first : {raw : WordSubstitution A IMAGE // ImagesValid raw})
    (next : {raw : WordSubstitution B NEXT // ImagesValid raw}) :
    Computation {output : WordSubstitution A OUTPUT // CompositionWitness first.val next.val output} ImageError :=
  certify (CompositionWitness first.val next.val) (WordSubstitution.then OUTPUT first.val next.val)
    (fun output returned => (then_success first.val next.val first.property next.property output returned).2)

/-- Erasure recovers the complete production computation, including exact refusals. -/
theorem certifyComposition_erases {A IMAGE B NEXT : Std.Usize} (OUTPUT : Std.Usize)
    (first : {raw : WordSubstitution A IMAGE // ImagesValid raw})
    (next : {raw : WordSubstitution B NEXT // ImagesValid raw}) :
    chain (certifyComposition OUTPUT first next) (fun output => ok (.Ok output.val)) =
      WordSubstitution.then OUTPUT first.val next.val := by
  exact certify_erases _ _ _

/-- A certified output retains the exact successful generated value. -/
theorem certifyComposition_success {A IMAGE B NEXT OUTPUT : Std.Usize}
    (first : {raw : WordSubstitution A IMAGE // ImagesValid raw})
    (next : {raw : WordSubstitution B NEXT // ImagesValid raw})
    (output : {raw : WordSubstitution A OUTPUT // CompositionWitness first.val next.val raw}) :
    certifyComposition OUTPUT first next = ok (.Ok output) ↔
      WordSubstitution.then OUTPUT first.val next.val = ok (.Ok output.val) := by
  exact certify_success _ _ _ _

end Minerva.Verification.Potentia

/-- info: 'Minerva.Verification.Potentia.CompositionFits' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.CompositionFits
/-- info: 'Minerva.Verification.Potentia.CompositionWitness' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.CompositionWitness
/-- info: 'Minerva.Verification.Potentia.then_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.then_complete
/-- info: 'Minerva.Verification.Potentia.then_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.then_success
/-- info: 'Minerva.Verification.Potentia.then_exists_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.then_exists_iff
/-- info: 'Minerva.Verification.Potentia.composition_expandedWord' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.composition_expandedWord
/-- info: 'Minerva.Verification.Potentia.expandedWord_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.expandedWord_valid
/-- info: 'Minerva.Verification.Potentia.then_associative_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.then_associative_words
/-- info: 'Minerva.Verification.Potentia.then_expand_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.then_expand_agrees
/-- info: 'Minerva.Verification.Potentia.certifyComposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.certifyComposition
/-- info: 'Minerva.Verification.Potentia.certifyComposition_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.certifyComposition_erases
/-- info: 'Minerva.Verification.Potentia.certifyComposition_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.certifyComposition_success
