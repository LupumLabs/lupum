import Minerva.Verification.Potentia.Path
import Minerva.Verification.Potentia.Quiver

/-! Generated path access and trimming preserve the meaningful occurrence prefix.
Carrier equality here is generated-model equality, not native owner identity. -/
namespace Minerva.Verification.Potentia
open Aeneas Aeneas.Std Result ControlFlow WP
open MinervaOrder.Spine

/-- Only the prefix below the stored length belongs to the path. -/
def storedPathWord {T : Type} {V A CAP : Std.Usize}
    (path : potentia.path.Path T V A CAP) : List Std.Usize :=
  path.word.val.take path.length.val

/-- Constructor admission gives source bounds, capacity, and occurrence connectivity. -/
structure StoredPathValid {T : Type} {V A CAP : Std.Usize}
    (path : potentia.path.Path T V A CAP) : Prop where
  sourceBound : path.source.val < V.val
  lengthBound : path.length.val ≤ CAP.val
  connected : (incidenceSystem path.quiv.arrows.val).Path
    (storedPathWord path) path.source path.target

private def occurrenceObjectAt (incidences : List potentia.quiver.Incidence)
    (target : Std.Usize) : List Std.Usize → Nat → Std.Usize
  | [], _ => target
  | arrow :: _, 0 => (incidences[arrow.val]?.map (·.source)).getD target
  | _ :: rest, position + 1 => occurrenceObjectAt incidences target rest position

/-- Objects are occurrence endpoints; repeated labels do not identify objects. -/
def pathObjectAt {T : Type} {V A CAP : Std.Usize}
    (path : potentia.path.Path T V A CAP) (position : Nat) : Std.Usize :=
  occurrenceObjectAt path.quiv.arrows.val path.target (storedPathWord path) position

private theorem occurrence_split {incidences : List potentia.quiver.Incidence}
    {word : List Std.Usize} {source target : Std.Usize}
    (path : (incidenceSystem incidences).Path word source target)
    (position : Nat) (bound : position ≤ word.length) :
    (incidenceSystem incidences).Path (word.take position) source
        (occurrenceObjectAt incidences target word position) ∧
      (incidenceSystem incidences).Path (word.drop position)
        (occurrenceObjectAt incidences target word position) target := by
  induction path generalizing position with
  | nil source =>
      have zero : position = 0 := by simpa using bound
      subst position
      simp only [occurrenceObjectAt, List.take_nil, List.drop_nil]
      exact ⟨LTS.Path.nil source, LTS.Path.nil source⟩
  | @cons arrow source next target rest step tail ih =>
      obtain ⟨arrowBound, sourceEq, targetEq⟩ := step
      cases position with
      | zero =>
          have object : occurrenceObjectAt incidences target (arrow :: rest) 0 = source := by
            simp [occurrenceObjectAt, List.getElem?_eq_getElem arrowBound, sourceEq]
          rw [object]
          exact ⟨LTS.Path.nil source, LTS.Path.cons ⟨arrowBound, sourceEq, targetEq⟩ tail⟩
      | succ position =>
          obtain ⟨initial, suffix⟩ := ih position (by simpa using bound)
          exact ⟨LTS.Path.cons ⟨arrowBound, sourceEq, targetEq⟩ initial, suffix⟩

private theorem occurrence_lookup {incidences : List potentia.quiver.Incidence}
    {word : List Std.Usize} {source target : Std.Usize}
    (path : (incidenceSystem incidences).Path word source target)
    (position : Nat) (before : position < word.length) :
    ∃ arrowBound : word[position].val < incidences.length,
      occurrenceObjectAt incidences target word position =
        incidences[word[position].val].source := by
  induction path generalizing position with
  | nil source => simp at before
  | @cons arrow source next target rest step tail ih =>
      obtain ⟨arrowBound, sourceEq, targetEq⟩ := step
      cases position with
      | zero =>
          exact ⟨arrowBound, by simp [occurrenceObjectAt,
            List.getElem?_eq_getElem arrowBound]⟩
      | succ position =>
          simpa only [List.getElem_cons_succ, occurrenceObjectAt] using
            ih position (by simpa using before)

/-- The invariant counts the complete meaningful prefix, including length zero. -/
theorem storedPathWord_length {T : Type} {V A CAP : Std.Usize}
    (path : potentia.path.Path T V A CAP) (valid : StoredPathValid path) :
    (storedPathWord path).length = path.length.val := by
  have wordLength := path.word.property
  have capacity := valid.lengthBound
  simp only [storedPathWord, List.length_take]
  omega

/-- Every admitted offset splits the occurrence path at its actual object. -/
theorem pathObjectAt_split {T : Type} {V A CAP : Std.Usize}
    (path : potentia.path.Path T V A CAP) (valid : StoredPathValid path)
    (position : Nat) (bound : position ≤ path.length.val) :
    (incidenceSystem path.quiv.arrows.val).Path ((storedPathWord path).take position)
        path.source (pathObjectAt path position) ∧
      (incidenceSystem path.quiv.arrows.val).Path ((storedPathWord path).drop position)
        (pathObjectAt path position) path.target := by
  exact occurrence_split valid.connected position (by rw [storedPathWord_length path valid]; exact bound)

/-- The first object is the stored source, even for an empty path. -/
theorem pathObjectAt_zero {T : Type} {V A CAP : Std.Usize}
    (path : potentia.path.Path T V A CAP) (valid : StoredPathValid path) :
    pathObjectAt path 0 = path.source := by
  have initial := (pathObjectAt_split path valid 0 (Nat.zero_le _)).1
  simp only [List.take_zero] at initial
  exact ((LTS.Path.nil_iff _).mp initial).symm

/-- The final object is the stored target. -/
theorem pathObjectAt_length {T : Type} {V A CAP : Std.Usize}
    (path : potentia.path.Path T V A CAP) (valid : StoredPathValid path) :
    pathObjectAt path path.length.val = path.target := by
  have suffix := (pathObjectAt_split path valid path.length.val (le_refl _)).2
  have emptySuffix : (storedPathWord path).drop path.length.val = [] := by
    rw [← storedPathWord_length path valid, List.drop_length]
  rw [emptySuffix] at suffix
  exact (LTS.Path.nil_iff _).mp suffix

/-- The generated accessor succeeds at every offset through the final object. -/
theorem vertex_at_complete {T : Type} {V A CAP : Std.Usize}
    (path : potentia.path.Path T V A CAP) (valid : StoredPathValid path)
    (position : Std.Usize) (bound : position.val ≤ path.length.val) :
    potentia.path.Path.vertex_at path position =
      ok ⟨path.quiv, pathObjectAt path position.val⟩ := by
  by_cases atEnd : position = path.length
  · subst position
    simp [potentia.path.Path.vertex_at, pathObjectAt_length path valid]
  · have before : position.val < path.length.val := by
      have unequal : position.val ≠ path.length.val := fun h => atEnd (UScalar.eq_of_val_eq h)
      omega
    have prefixBefore : position.val < (storedPathWord path).length := by
      rw [storedPathWord_length path valid]
      exact before
    obtain ⟨arrowBound, object⟩ := occurrence_lookup valid.connected position.val prefixBefore
    have rawBefore : position.val < path.word.val.length := by
      have := path.word.property
      have := valid.lengthBound
      omega
    have rawArrowBound : path.word.val[position.val].val < path.quiv.arrows.val.length := by
      simpa only [storedPathWord, List.getElem_take] using arrowBound
    have objectEq : pathObjectAt path position.val =
        path.quiv.arrows.val[path.word.val[position.val].val].source := by
      simpa only [pathObjectAt, storedPathWord, List.getElem_take] using object
    obtain ⟨arrow, arrowRun, arrowEq⟩ := spec_imp_exists
      (Array.index_usize_spec path.word position (by simpa using rawBefore))
    subst arrow
    obtain ⟨incidence, incidenceRun, incidenceEq⟩ := spec_imp_exists
      (Array.index_usize_spec path.quiv.arrows path.word.val[position.val]
        (by simpa using rawArrowBound))
    subst incidence
    simp [potentia.path.Path.vertex_at, atEnd, potentia.quiver.Quiv.incidences,
      arrowRun, incidenceRun, potentia.quiver.Incidence.impl.source, objectEq]

/-- Actual constructor success supplies the invariant consumed by trimming. -/
theorem path_new_stored_valid {T : Type} {V A : Std.Usize} (CAP : Std.Usize)
    (quiver : potentia.quiver.Quiv T V A) (source : Std.Usize)
    (word : Slice Std.Usize) (path : potentia.path.Path T V A CAP)
    (accepted : potentia.path.Path.new CAP quiver source word = ok (.Ok path)) :
    StoredPathValid path := by
  obtain ⟨sameQuiver, sameSource, sourceBound, length, capacity, initial, connected⟩ :=
    path_new_success CAP quiver source word path accepted
  refine ⟨by simpa [sameSource] using sourceBound, capacity, ?_⟩
  simpa only [storedPathWord, sameQuiver, sameSource, initial] using connected

private theorem occurrenceObjectAt_drop (incidences : List potentia.quiver.Incidence)
    (target : Std.Usize) (word : List Std.Usize) (begin position : Nat) :
    occurrenceObjectAt incidences target (word.drop begin) position =
      occurrenceObjectAt incidences target word (begin + position) := by
  induction word generalizing begin with
  | nil => simp [occurrenceObjectAt]
  | cons arrow rest ih =>
      cases begin with
      | zero => simp
      | succ begin =>
          simpa only [List.drop_succ_cons, Nat.succ_add, occurrenceObjectAt] using ih begin

private theorem occurrenceObjectAt_take_before
    (incidences : List potentia.quiver.Incidence) (leftTarget rightTarget : Std.Usize)
    {word : List Std.Usize} {source target : Std.Usize}
    (connected : (incidenceSystem incidences).Path word source target) (count position : Nat)
    (within : count ≤ word.length) (before : position < count) :
    occurrenceObjectAt incidences leftTarget (word.take count) position =
      occurrenceObjectAt incidences rightTarget word position := by
  induction connected generalizing count position with
  | nil source => simp only [List.length_nil] at within; omega
  | @cons arrow source next target rest step tail ih =>
    cases count with
    | zero => omega
    | succ count =>
      cases position with
      | zero =>
        simp only [List.take_succ_cons, occurrenceObjectAt,
          List.getElem?_eq_getElem step.1, Option.map_some, Option.getD_some]
      | succ position =>
        simp only [List.take_succ_cons, occurrenceObjectAt]
        exact ih count position (by simpa using within) (by omega)

/-- Every offset in a trimmed word names its corresponding input object. -/
theorem pathObjectAt_subword {T : Type} {V A INPUT OUTPUT : Std.Usize}
    (input : potentia.path.Path T V A INPUT) (output : potentia.path.Path T V A OUTPUT)
    (inputValid : StoredPathValid input) (outputValid : StoredPathValid output)
    (begin end_ : Nat) (ordered : begin ≤ end_) (endBound : end_ ≤ input.length.val)
    (carrier : output.quiv = input.quiv) (target : output.target = pathObjectAt input end_)
    (length : output.length.val = end_ - begin)
    (word : storedPathWord output = ((storedPathWord input).drop begin).take (end_ - begin))
    (position : Nat) (bound : position ≤ output.length.val) :
    pathObjectAt output position = pathObjectAt input (begin + position) := by
  by_cases before : position < output.length.val
  · have within : end_ - begin ≤ ((storedPathWord input).drop begin).length := by
      rw [List.length_drop, storedPathWord_length input inputValid]
      exact Nat.sub_le_sub_right endBound begin
    unfold pathObjectAt
    rw [carrier, word]
    rw [occurrenceObjectAt_take_before _ _ input.target
      (pathObjectAt_split input inputValid begin (by omega)).2 _ position within
      (by simpa only [length] using before)]
    exact occurrenceObjectAt_drop _ _ _ _ _
  · have positionEq : position = output.length.val := by omega
    rw [positionEq, pathObjectAt_length output outputValid, target]
    congr 1
    rw [length]
    omega

/-- Any ordered pair of admitted offsets selects a path between their actual objects. -/
theorem pathObjectAt_subpath {T : Type} {V A CAP : Std.Usize}
    (path : potentia.path.Path T V A CAP) (valid : StoredPathValid path)
    (begin end_ : Nat) (ordered : begin ≤ end_) (bound : end_ ≤ path.length.val) :
    (incidenceSystem path.quiv.arrows.val).Path
      (((storedPathWord path).drop begin).take (end_ - begin))
      (pathObjectAt path begin) (pathObjectAt path end_) := by
  have suffix := (pathObjectAt_split path valid begin (by omega)).2
  have size : end_ - begin ≤ ((storedPathWord path).drop begin).length := by
    rw [List.length_drop, storedPathWord_length path valid]
    omega
  have initial := (occurrence_split suffix (end_ - begin) size).1
  rw [occurrenceObjectAt_drop] at initial
  simpa only [pathObjectAt, Nat.add_sub_of_le ordered] using initial

private theorem incidence_target_bound {T : Type} {V A : Std.Usize}
    (quiver : potentia.quiver.Quiv T V A) (valid : QuiverValid quiver)
    {word : List Std.Usize} {source target : Std.Usize}
    (connected : (incidenceSystem quiver.arrows.val).Path word source target)
    (sourceBound : source.val < V.val) : target.val < V.val := by
  induction connected with
  | nil source => exact sourceBound
  | @cons arrow source next target rest step tail ih =>
      obtain ⟨arrowBound, sourceEq, targetEq⟩ := step
      have nextBound := (valid arrow.val (by simpa using arrowBound)).2
      rw [targetEq] at nextBound
      exact ih nextBound

/-- Incidence admission supplies bounds for internal and final objects. -/
theorem pathObjectAt_bound {T : Type} {V A CAP : Std.Usize}
    (path : potentia.path.Path T V A CAP) (valid : StoredPathValid path)
    (quiverValid : QuiverValid path.quiv) (position : Nat)
    (bound : position ≤ path.length.val) : (pathObjectAt path position).val < V.val := by
  exact incidence_target_bound path.quiv quiverValid
    (pathObjectAt_split path valid position bound).1 valid.sourceBound

private theorem take_copied_prefix {α : Type} (storage copied : List α)
    (bound : copied.length ≤ storage.length) :
    (storage.setSlice! 0 copied).take copied.length = copied := by
  simp [List.setSlice!, Nat.min_eq_left bound]

/-- Generated trimming retains the carrier, exact endpoint objects, and exact subword. -/
theorem segment_complete {T : Type} {V A CAP : Std.Usize}
    (path : potentia.path.Path T V A CAP) (valid : StoredPathValid path)
    (begin end_ : Std.Usize) (ordered : begin.val ≤ end_.val)
    (bound : end_.val ≤ path.length.val) :
    ∃ segment : potentia.path.Path T V A CAP,
      potentia.path.Path.segment path begin end_ = ok segment ∧
      segment.quiv = path.quiv ∧
      segment.source = pathObjectAt path begin.val ∧
      segment.target = pathObjectAt path end_.val ∧
      segment.length.val = end_.val - begin.val ∧
      storedPathWord segment =
        ((storedPathWord path).drop begin.val).take (end_.val - begin.val) ∧
      segment.length.val ≤ CAP.val ∧
      (incidenceSystem segment.quiv.arrows.val).Path
        (storedPathWord segment) segment.source segment.target := by
  have capacity := valid.lengthBound
  have beginRun := vertex_at_complete path valid begin (by omega)
  have endRun := vertex_at_complete path valid end_ bound
  let initial : potentia.path.Path T V A CAP :=
    ⟨path.quiv, pathObjectAt path begin.val, pathObjectAt path begin.val,
      Array.repeat CAP 0#usize, 0#usize⟩
  have emptyRun : potentia.path.Path.empty CAP path.quiv (pathObjectAt path begin.val) =
      ok initial := rfl
  obtain ⟨difference, subtract, differenceValue⟩ := spec_imp_exists
    (Std.Usize.sub_spec (x := end_) (y := begin) (by scalar_tac))
  have differenceVal : difference.val = end_.val - begin.val := differenceValue.1
  have differenceBound : difference.val ≤ CAP.val := by omega
  obtain ⟨⟨destination, back⟩, destinationRun, destinationWord, destinationLength, backWord⟩ :=
    spec_imp_exists (Array.index_mut_SliceIndexRangeToUsizeSlice initial.word
      { «end» := difference } (by scalar_tac))
  obtain ⟨copied, copiedRun, copiedWord, copiedLength⟩ := spec_imp_exists
    (Array.index_SliceIndexRangeUsizeSlice.step path.word
      { start := begin, «end» := end_ } (by scalar_tac) (by scalar_tac))
  dsimp only at destinationLength copiedLength
  have sameLength : destination.length = copied.length := by omega
  obtain ⟨copy, copyRun, copyEq⟩ := spec_imp_exists
    (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyUsize destination copied sameLength)
  subst copy
  let segment : potentia.path.Path T V A CAP :=
    { initial with target := pathObjectAt path end_.val, word := back copied, length := difference }
  have run : potentia.path.Path.segment path begin end_ = ok segment := by
    simp only [potentia.path.Path.segment, beginRun, bind_tc_ok, emptyRun, subtract,
      destinationRun, copiedRun, endRun]
    dsimp! only
    simp only [copyRun, bind_tc_ok]
    rfl
  have meaningfulWord : storedPathWord segment = copied.val := by
    change (back copied).val.take difference.val = copied.val
    rw [backWord]
    have copiedBound : copied.val.length ≤ initial.word.val.length := by
      have storageLength := initial.word.property
      change copied.val.length = end_.val - begin.val at copiedLength
      omega
    rw [← differenceVal] at copiedLength
    rw [← copiedLength]
    exact take_copied_prefix initial.word.val copied.val copiedBound
  have subword : copied.val =
      ((storedPathWord path).drop begin.val).take (end_.val - begin.val) := by
    rw [copiedWord]
    simp only [List.slice, storedPathWord, List.drop_take, List.take_take]
    have trimmed : end_.val - begin.val ≤ path.length.val - begin.val := by omega
    simp [Nat.min_eq_left trimmed]
  refine ⟨segment, run, rfl, rfl, rfl, differenceVal,
    meaningfulWord.trans subword, differenceBound, ?_⟩
  change (incidenceSystem path.quiv.arrows.val).Path
    (storedPathWord segment) (pathObjectAt path begin.val) (pathObjectAt path end_.val)
  rw [meaningfulWord, subword]
  exact pathObjectAt_subpath path valid begin.val end_.val ordered bound

/-- Quiver endpoint admission upgrades the generated segment to the stored-path invariant. -/
theorem segment_stored_valid {T : Type} {V A CAP : Std.Usize}
    (path : potentia.path.Path T V A CAP) (valid : StoredPathValid path)
    (quiverValid : QuiverValid path.quiv) (begin end_ : Std.Usize)
    (ordered : begin.val ≤ end_.val) (bound : end_.val ≤ path.length.val) :
    ∃ segment : potentia.path.Path T V A CAP,
      potentia.path.Path.segment path begin end_ = ok segment ∧
      segment.quiv = path.quiv ∧
      segment.source = pathObjectAt path begin.val ∧
      segment.target = pathObjectAt path end_.val ∧
      segment.length.val = end_.val - begin.val ∧
      storedPathWord segment =
        ((storedPathWord path).drop begin.val).take (end_.val - begin.val) ∧
      StoredPathValid segment := by
  obtain ⟨segment, run, carrier, source, target, length, word, capacity, connected⟩ :=
    segment_complete path valid begin end_ ordered bound
  refine ⟨segment, run, carrier, source, target, length, word, ?_⟩
  refine ⟨?_, capacity, connected⟩
  rw [source]
  exact pathObjectAt_bound path valid quiverValid begin.val (by omega)

end Minerva.Verification.Potentia

/-- info: 'Minerva.Verification.Potentia.storedPathWord' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.storedPathWord
/-- info: 'Minerva.Verification.Potentia.StoredPathValid' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.StoredPathValid
/-- info: 'Minerva.Verification.Potentia.pathObjectAt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.pathObjectAt
/-- info: 'Minerva.Verification.Potentia.storedPathWord_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.storedPathWord_length
/-- info: 'Minerva.Verification.Potentia.pathObjectAt_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.pathObjectAt_split
/-- info: 'Minerva.Verification.Potentia.pathObjectAt_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.pathObjectAt_zero
/-- info: 'Minerva.Verification.Potentia.pathObjectAt_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.pathObjectAt_length
/-- info: 'Minerva.Verification.Potentia.pathObjectAt_subword' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.pathObjectAt_subword
/-- info: 'Minerva.Verification.Potentia.vertex_at_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.vertex_at_complete
/-- info: 'Minerva.Verification.Potentia.path_new_stored_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.path_new_stored_valid
/-- info: 'Minerva.Verification.Potentia.pathObjectAt_subpath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.pathObjectAt_subpath
/-- info: 'Minerva.Verification.Potentia.pathObjectAt_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.pathObjectAt_bound
/-- info: 'Minerva.Verification.Potentia.segment_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.segment_complete
/-- info: 'Minerva.Verification.Potentia.segment_stored_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.segment_stored_valid
