import Minerva.Experiments.RunKoszul.SparseHidingCriteria

/-!
# Repeated-label and actual square controls

Both raw labels reset the state, and the seed contains two separately named
copies of one label. Hiding the second copy is safe. The first copy is still
required, so empty failed-label counts alone do not determine availability
below the hidden minimum.

A three-name seed on a one-state table witnesses all four residual cuts of
a square and a concrete prefix with the hidden occurrence at its base.
-/

namespace Minerva.Experiments.RunKoszul.SparseHidingExamples

open EndingCells EndingCells.LiveHiding

inductive Raw where
  | tick | pulse
  deriving DecidableEq

inductive Name where
  | visible | earlier | later
  deriving DecidableEq

open Name

def reset : Automaton Bool Raw where
  step _ _ := some true
  declared _ a b := a ≠ b
  symmetric := Ne.symm
  irreflexive _ _ := fun different => different rfl
  square _ := ⟨true, rfl, rfl⟩

def label : Name → Raw
  | visible => .tick
  | earlier | later => .pulse

private abbrev tagged : Automaton Bool Name := reset.onOccurrences label

private instance (state : Bool) (a b : Raw) : Decidable (reset.declared state a b) :=
  inferInstanceAs (Decidable (a ≠ b))

private instance (state : Bool) (a b : Name) : Decidable (tagged.declared state a b) :=
  inferInstanceAs (Decidable (label a ≠ label b))

private theorem inverse : InverseCube reset false := by
  intro base left middle right
  cases left <;> cases middle <;> cases right <;> simp [UpperHalf, LowerHalf, reset]

private theorem no_lower (state : Bool) (left middle right : Raw) :
    ¬ LowerHalf reset state left middle right := by
  intro lower
  have different := lowerHalf_distinct_labels lower
  cases left <;> cases middle <;> cases right <;> simp at different

private def seedRun : Run tagged false := ⟨[visible, earlier, later], true, rfl⟩
private def swapFirst : Run tagged false := ⟨[earlier, visible, later], true, rfl⟩
private def earlyLate : Run tagged false := ⟨[earlier, later, visible], true, rfl⟩
private def keptRun : Run tagged false := ⟨[visible, earlier], true, rfl⟩
private def earlyVisible : Run tagged false := ⟨[earlier, visible], true, rfl⟩
private def firstOnly : Run tagged false := ⟨[earlier], true, rfl⟩

def seed : RunClass tagged false := RunClass.ofRun seedRun
def retained : RunClass tagged false := RunClass.ofRun keptRun

private theorem named : Distinct seed := distinct_of_word (run := seedRun) (by decide)
private theorem ending : Snoc retained later seed := Snoc.of_word keptRun seedRun rfl

private theorem earlyVisible_represents : RunClass.ofRun earlyVisible = retained :=
  (RunClass.eq_iff_flips.mpr (.single (.swap (Run.empty _ _) visible earlier [] (by decide) rfl rfl :
    Flip tagged false keptRun earlyVisible))).symm

private theorem earlyLate_represents : RunClass.ofRun earlyLate = seed :=
  (RunClass.eq_iff_flips.mpr (.tail
    (.single (.swap (Run.empty _ _) visible earlier [later] (by decide) rfl rfl :
      Flip tagged false seedRun swapFirst))
    (.swap firstOnly visible later [] (by decide) rfl rfl))).symm

private theorem earlier_of_later {F : Finset Name} (cut : IsCut seed F) (present : later ∈ F) :
    earlier ∈ F := by
  obtain ⟨run, initial, tail, represents, _, names, word⟩ := cut
  have path : Flips tagged false seedRun run := RunClass.eq_iff_flips.mp represents.symm
  have ordered := (path.preserves_label_order Raw.pulse).symm
  rw [word, List.filter_append] at ordered
  change initial.filter (fun name => decide (label name = .pulse)) ++
    tail.filter (fun name => decide (label name = .pulse)) = [earlier, later] at ordered
  have initialLater : later ∈ initial := by simpa [← names] using present
  have laterFiltered : later ∈ initial.filter (fun name => decide (label name = .pulse)) :=
    List.mem_filter.mpr ⟨initialLater, by decide⟩
  have earlierFiltered : earlier ∈ initial.filter (fun name => decide (label name = .pulse)) := by
    cases filtered : initial.filter (fun name => decide (label name = .pulse)) with
    | nil => simp [filtered] at laterFiltered
    | cons first rest =>
      have head : first = earlier := (List.cons.inj (by simpa [filtered] using ordered)).1
      simp [head]
  rw [← names, List.mem_toFinset]
  exact (List.mem_filter.mp earlierFiltered).1

/-- The earlier copy remains the exact named prerequisite of the hidden copy. -/
theorem repeat_minimum : HiddenMinimum seed retained later ({earlier} : Finset Name) where
  residualCut := ⟨earlyVisible, [earlier], [visible], earlyVisible_represents, by decide, rfl, rfl⟩
  presentCut := ⟨earlyLate, [earlier, later], [visible], earlyLate_represents, by decide, by decide, rfl⟩
  least {_} _ present := Finset.singleton_subset_iff.mpr
    ((Finset.mem_insert.mp (earlier_of_later present (Finset.mem_insert_self _ _))).resolve_left (by decide))

/-- Hiding the later occurrence of a repeated label is safe via the exact
raw outer-failure support. -/
theorem repeat_hidden_safe : Safe seed retained later := by
  apply safe_of_hidden_not_failed_outer inverse named ending
  classical
  simp only [failedOuterLabels, Finset.mem_filter, not_and]
  rintro _ ⟨base, left, middle, _, _, lower, _⟩
  exact no_lower base.target left middle (label later) lower

/-- Both cuts have the same failed-label counts, but only one is above the
minimum. This is an admitted counterexample to dropping that hypothesis. -/
theorem repeat_minimum_necessary :
    IsCut retained ∅ ∧ IsCut retained ({earlier} : Finset Name) ∧
      (∀ raw ∈ failedCubeLabels reset false ((occurrences seed).image label),
        rawCount label ∅ raw = rawCount label {earlier} raw) ∧
      (¬ IsCut seed ({later} : Finset Name)) ∧
      IsCut seed ({later, earlier} : Finset Name) := by
  refine ⟨⟨keptRun, [], [visible, earlier], rfl, by decide, rfl, rfl⟩,
    repeat_minimum.residualCut, ?_, ?_, repeat_minimum.presentCut⟩
  · intro raw member
    classical
    rw [failedCubeLabels, Finset.mem_filter] at member
    obtain ⟨_, outer | middle⟩ := member
    · obtain ⟨base, left, middle, _, _, lower, _⟩ := outer
      exact (no_lower base.target left middle raw lower).elim
    · obtain ⟨base, left, right, _, _, lower, _⟩ := middle
      exact (no_lower base.target left raw right lower).elim
  · intro impossible
    have prerequisite := earlier_of_later impossible (by decide)
    exact (by decide : earlier ∉ ({later} : Finset Name)) prerequisite

namespace FreeSquare

inductive Event where
  | left | right | erased
  deriving DecidableEq

open Event

private def free : Automaton Unit Event where
  step _ _ := some ()
  declared _ a b := a ≠ b
  symmetric := Ne.symm
  irreflexive _ _ := fun different => different rfl
  square _ := ⟨(), rfl, rfl⟩

private abbrev namedFree : Automaton Unit Event := free.onOccurrences id

private instance (state : Unit) (a b : Event) : Decidable (free.declared state a b) :=
  inferInstanceAs (Decidable (a ≠ b))

private instance (state : Unit) (a b : Event) : Decidable (namedFree.declared state a b) :=
  inferInstanceAs (Decidable (a ≠ b))

private theorem inverse : InverseCube free () := by
  intro _ _ _ _ upper
  obtain ⟨outer, ⟨_, _, middleRight⟩, ⟨_, _, leftMiddle⟩⟩ := upper
  exact ⟨leftMiddle, middleRight, (), rfl, outer⟩

private def run (word : List Event) : Run namedFree () :=
  ⟨word, (), by
    induction word with
    | nil => rfl
    | cons _ _ ih => exact ih⟩

private theorem swap (head tail : List Event) {a b : Event} (different : a ≠ b) :
    Flip namedFree () (run (head ++ a :: b :: tail)) (run (head ++ b :: a :: tail)) :=
  .swap (run head) a b tail different rfl rfl

def seed : RunClass namedFree () := RunClass.ofRun (run [left, right, erased])
def residual : RunClass namedFree () := RunClass.ofRun (run [left, right])
def raised : RunClass namedFree () := RunClass.ofRun (run [erased])

private theorem named : Distinct seed := distinct_of_word (run := run [left, right, erased]) (by decide)

theorem hidden_endable : Snoc residual erased seed :=
  Snoc.of_word (run [left, right]) (run [left, right, erased]) rfl

theorem hidden_outer_clean : erased ∉ failedOuterLabels free () ((occurrences seed).image id) := by
  classical
  simp only [failedOuterLabels, Finset.mem_filter, not_and]
  rintro _ ⟨_, _, _, _, _, lower, missing⟩
  obtain ⟨leftMiddle, middleRight, _, _, outer⟩ := lower
  exact missing ⟨outer, ⟨(), rfl, middleRight⟩, ⟨(), rfl, leftMiddle⟩⟩

private theorem rightFirst : RunClass.ofRun (run [right, left]) = residual :=
  (RunClass.eq_iff_flips.mpr (.single (swap [] [] (by decide : left ≠ right)))).symm

private theorem hiddenFirst : RunClass.ofRun (run [erased, left, right]) = seed :=
  (RunClass.eq_iff_flips.mpr
    (.tail (.single (swap [left] [] (by decide : right ≠ erased)))
      (swap [] [right] (by decide : left ≠ erased)))).symm

/-- Both visible names start at the empty cut, either order reaches the top,
and the concrete prefix over the base consists of the hidden name. -/
theorem actual_square_context : SquareContext seed residual erased ∅ left right raised where
  square :=
    { distinct := by decide
      leftFresh := by decide
      rightFresh := by decide
      base := ⟨run [left, right], [], [left, right], rfl, by decide, rfl, rfl⟩
      left := ⟨run [left, right], [left], [right], rfl, by decide, rfl, rfl⟩
      right := ⟨run [right, left], [right], [left], rightFirst, by decide, rfl, rfl⟩
      top := ⟨run [right, left], [right, left], [], rightFirst, by decide, rfl, rfl⟩ }
  raisedPrefix := ⟨run [erased, left, right], run [erased], [left, right], hiddenFirst, rfl, rfl⟩
  raisedNames := rfl

/-- The sparse criterion gives safety, and the inhabited square retains its
visible declaration at the actual hidden-present prefix. -/
theorem safe_and_preserves_actual_square :
    Safe seed residual erased ∧ namedFree.declared raised.target left right := by
  have safe := safe_of_hidden_not_failed_outer (label := id) inverse named hidden_endable hidden_outer_clean
  exact ⟨safe, preserves_actual_squares_of_safe (inverseCube_onOccurrences id inverse)
    named hidden_endable safe actual_square_context⟩

end FreeSquare

end Minerva.Experiments.RunKoszul.SparseHidingExamples

/--
info: 'Minerva.Experiments.RunKoszul.SparseHidingExamples.repeat_minimum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.SparseHidingExamples.repeat_minimum

/--
info: 'Minerva.Experiments.RunKoszul.SparseHidingExamples.repeat_hidden_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.SparseHidingExamples.repeat_hidden_safe

/--
info: 'Minerva.Experiments.RunKoszul.SparseHidingExamples.repeat_minimum_necessary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.SparseHidingExamples.repeat_minimum_necessary

/-- info: 'Minerva.Experiments.RunKoszul.SparseHidingExamples.FreeSquare.hidden_endable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.SparseHidingExamples.FreeSquare.hidden_endable

/--
info: 'Minerva.Experiments.RunKoszul.SparseHidingExamples.FreeSquare.hidden_outer_clean' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.SparseHidingExamples.FreeSquare.hidden_outer_clean

/--
info: 'Minerva.Experiments.RunKoszul.SparseHidingExamples.FreeSquare.actual_square_context' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.SparseHidingExamples.FreeSquare.actual_square_context

/--
info: 'Minerva.Experiments.RunKoszul.SparseHidingExamples.FreeSquare.safe_and_preserves_actual_square' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.SparseHidingExamples.FreeSquare.safe_and_preserves_actual_square
