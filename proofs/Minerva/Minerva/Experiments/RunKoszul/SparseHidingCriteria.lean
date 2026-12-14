import Minerva.Experiments.RunKoszul.LiveSquare
import Minerva.Experiments.RunKoszul.SparseHiding
import Minerva.Experiments.RunKoszul.SparseHidingSlices

/-!
# Count criteria from raw forward defects

The count range and protected ordinal segments belong to one witnessed
residual of the named seed. Outer-role failures suffice for the least-cut
test. Constancy at arbitrary members of a slice also uses middle-role
failures. The supports here specify which labels a finite admission scan
must mark. The theorems use the existing least-cut specification.
-/

namespace Minerva.Experiments.RunKoszul.EndingCells.LiveHiding

universe u v w

variable {State : Type u} {Event : Type v} {Name : Type w} [DecidableEq Event] [DecidableEq Name]
variable {A : Automaton State Event} {source : State} {label : Name → Event}

/-- Seed labels that occupy an outer position in some reachable forward failure. -/
noncomputable def failedOuterLabels (A : Automaton State Event) (source : State)
    (alphabet : Finset Event) : Finset Event := by
  classical
  exact alphabet.filter (OuterFailure A source alphabet)

/-- Seed labels that occupy any position in some reachable forward failure. -/
noncomputable def failedCubeLabels (A : Automaton State Event) (source : State)
    (alphabet : Finset Event) : Finset Event := by
  classical
  exact alphabet.filter (fun raw => OuterFailure A source alphabet raw ∨ MiddleFailure A source alphabet raw)

omit [DecidableEq Event] in
/-- The role-based support is exactly the union of the seed triples witnessing
reachable forward cube failures. A lower half forces the three labels distinct. -/
theorem mem_failedCubeLabels_iff {alphabet : Finset Event} {raw : Event} :
    raw ∈ failedCubeLabels A source alphabet ↔
      ∃ (base : Run A source) (left middle right : Event),
        left ∈ alphabet ∧ middle ∈ alphabet ∧ right ∈ alphabet ∧
        (raw = left ∨ raw = middle ∨ raw = right) ∧
        LowerHalf A base.target left middle right ∧ ¬ UpperHalf A base.target left middle right := by
  classical
  simp only [failedCubeLabels, Finset.mem_filter]
  constructor
  · rintro ⟨member, outer | middle⟩
    · obtain ⟨base, left, middle, leftIn, middleIn, lower, failure⟩ := outer
      exact ⟨base, left, middle, raw, leftIn, middleIn, member, .inr (.inr rfl), lower, failure⟩
    · obtain ⟨base, left, right, leftIn, rightIn, lower, failure⟩ := middle
      exact ⟨base, left, raw, right, leftIn, member, rightIn, .inr (.inl rfl), lower, failure⟩
  · rintro ⟨base, left, middle, right, leftIn, middleIn, rightIn, role, lower, failure⟩
    rcases role with rfl | rfl | rfl
    · exact ⟨leftIn, .inl (outerFailure_of_left middleIn rightIn lower failure)⟩
    · exact ⟨middleIn, .inr ⟨base, left, right, leftIn, rightIn, lower, failure⟩⟩
    · exact ⟨rightIn, .inl ⟨base, left, middle, leftIn, middleIn, lower, failure⟩⟩

variable [∀ state a b, Decidable (A.declared state a b)]

local instance (state : State) (a b : Name) :
    Decidable ((A.onOccurrences label).declared state a b) :=
  inferInstanceAs (Decidable (A.declared state (label a) (label b)))

omit [∀ state a b, Decidable (A.declared state a b)] in
private theorem raw_of_retained_append {total residual : RunClass (A.onOccurrences label) source}
    {hidden event : Name} {X Y : Finset Name} {dirty : Finset Event}
    (ending : Snoc residual hidden total) (append : Append residual event X Y)
    (clean : event ∉ retainedDirty label residual dirty) :
    label event ∈ (occurrences total).image label ∧ label event ∉ dirty := by
  have present := cut_subset append.target (append.added.symm ▸ Finset.mem_insert_self event X)
  exact ⟨Finset.mem_image_of_mem label (by rw [snoc_occurrences ending]; exact Finset.mem_insert_of_mem present),
    fun member => clean (Finset.mem_filter.mpr ⟨present, member⟩)⟩

private theorem clean_lifts_of_outer_coverage (inverse : InverseCube A source)
    {total residual : RunClass (A.onOccurrences label) source} {hidden : Name} {dirty : Finset Event}
    (distinct : Distinct total) (ending : Snoc residual hidden total)
    (coverage : ∀ ⦃raw⦄, raw ∈ (occurrences total).image label →
      OuterFailure A source ((occurrences total).image label) raw → raw ∈ dirty) :
    CleanLifts total residual hidden (retainedDirty label residual dirty) := by
  intro event X Y clean append present
  obtain ⟨member, absent⟩ := raw_of_retained_append ending append clean
  have law := outerForward_iff_no_failure.mpr (fun failure => absent (coverage member failure))
  exact lift_append_of_outer_forward (inverseCube_onOccurrences label inverse) distinct ending
    append present (.inl (outerForward_onOccurrences label law))

private theorem clean_no_repair_of_middle_coverage (inverse : InverseCube A source)
    {total residual : RunClass (A.onOccurrences label) source} {hidden : Name}
    {M : Finset Name} {dirty : Finset Event}
    (distinct : Distinct total) (ending : Snoc residual hidden total)
    (minimum : HiddenMinimum total residual hidden M)
    (coverage : ∀ ⦃raw⦄, raw ∈ (occurrences total).image label →
      MiddleFailure A source ((occurrences total).image label) raw → raw ∈ dirty) :
    CleanNoRepair total residual hidden M (retainedDirty label residual dirty) := by
  intro event X Y clean append above present
  obtain ⟨member, absent⟩ := raw_of_retained_append ending append clean
  have law := middleForward_iff_no_failure.mpr (fun failure => absent (coverage member failure))
  exact no_repair_of_middle_forward (inverseCube_onOccurrences label inverse) distinct ending
    minimum above append present (middleForward_onOccurrences label law)

/-- Hiding is safe exactly when the least cut in each nonempty outer-count
slice above the hidden minimum admits the hidden occurrence. A closure that
overshoots the chosen counts represents an empty slice. -/
theorem safe_iff_check_outer_count_closures (inverse : InverseCube A source)
    {total : RunClass (A.onOccurrences label) source} {retained : Run (A.onOccurrences label) source}
    {hidden : Name} {M : Finset Name} (distinct : Distinct total)
    (ending : Snoc (RunClass.ofRun retained) hidden total)
    (minimum : HiddenMinimum total (RunClass.ofRun retained) hidden M) :
    let dirty := failedOuterLabels A source ((occurrences total).image label)
    Safe total (RunClass.ofRun retained) hidden ↔
      ∀ (counts : Event → Nat), (∀ raw ∈ dirty, counts raw ≤ rawCount label retained.word.toFinset raw) →
        ∀ ⦃L⦄, LeastCut (RunClass.ofRun retained) (M ∪ protectedCounts label retained.word dirty counts) L →
          (∀ raw ∈ dirty, rawCount label L raw ≤ counts raw) → IsCut total (insert hidden L) := by
  classical
  exact safe_iff_check_count_slice_closures inverse distinct ending minimum
    (clean_lifts_of_outer_coverage inverse distinct ending (fun {_} member failure => by
      simpa [failedOuterLabels] using And.intro member failure))

/-- With all roles included, actual cuts above the minimum agree on hidden
availability whenever their retained counts agree on each failed-cube label. -/
theorem equal_failed_label_counts_lift_iff (inverse : InverseCube A source)
    {total : RunClass (A.onOccurrences label) source} {retained : Run (A.onOccurrences label) source}
    {hidden : Name} {M X Y : Finset Name} (distinct : Distinct total)
    (ending : Snoc (RunClass.ofRun retained) hidden total)
    (minimum : HiddenMinimum total (RunClass.ofRun retained) hidden M)
    (left : IsCut (RunClass.ofRun retained) X) (right : IsCut (RunClass.ofRun retained) Y)
    (aboveLeft : M ⊆ X) (aboveRight : M ⊆ Y)
    (same : ∀ raw ∈ failedCubeLabels A source ((occurrences total).image label),
      rawCount label X raw = rawCount label Y raw) :
    IsCut total (insert hidden X) ↔ IsCut total (insert hidden Y) := by
  classical
  have lifts := clean_lifts_of_outer_coverage inverse distinct ending
    (dirty := failedCubeLabels A source ((occurrences total).image label))
    (fun {_} member failure => by simp [failedCubeLabels, member, failure])
  have noRepair := clean_no_repair_of_middle_coverage inverse distinct ending minimum
    (dirty := failedCubeLabels A source ((occurrences total).image label))
    (fun {_} member failure => by simp [failedCubeLabels, member, failure])
  exact same_counts_lift_iff inverse (distinct_of_snoc distinct ending) lifts noRepair
    left right aboveLeft aboveRight same

/-- The least-count search is unnecessary if the hidden label has no
reachable outer-role forward failure on the seed alphabet. -/
theorem safe_of_hidden_not_failed_outer (inverse : InverseCube A source)
    {total residual : RunClass (A.onOccurrences label) source} {hidden : Name}
    (distinct : Distinct total) (ending : Snoc residual hidden total)
    (clean : label hidden ∉ failedOuterLabels A source ((occurrences total).image label)) :
    Safe total residual hidden := by
  classical
  apply safe_onOccurrences_of_hidden_outer_forward inverse distinct ending
  apply outerForward_iff_no_failure.mpr
  intro failure
  have member : label hidden ∈ (occurrences total).image label :=
    Finset.mem_image_of_mem label (by rw [snoc_occurrences ending]; exact Finset.mem_insert_self _ _)
  exact clean (by simpa [failedOuterLabels] using And.intro member failure)

/-- A lost actual square requires outer-role failures for the hidden label
    and at least one of the two visible labels. -/
theorem lost_actual_square_outer_failures
    {State : Type u} {Event : Type v} {Name : Type w}
    [DecidableEq Event] [DecidableEq Name]
    {A : Automaton State Event} {source : State} {label : Name → Event}
    [∀ state a b, Decidable (A.declared state a b)]
    {total residual raised : RunClass (A.onOccurrences label) source}
    {hidden a b : Name} {K : Finset Name}
    (inverse : InverseCube A source) (distinct : Distinct total)
    (ending : Snoc residual hidden total)
    (context : SquareContext total residual hidden K a b raised)
    (lost : ¬ (A.onOccurrences label).declared raised.target a b) :
    let alphabet := (occurrences total).image label
    OuterFailure A source alphabet (label hidden) ∧
      (OuterFailure A source alphabet (label a) ∨ OuterFailure A source alphabet (label b)) := by
  letI (state : State) (left right : Name) : Decidable ((A.onOccurrences label).declared state left right) :=
    inferInstanceAs (Decidable (A.declared state (label left) (label right)))
  rcases edge_obstruction_of_lost_declaration (inverseCube_onOccurrences label inverse)
    distinct ending context lost with left | right | top
  · obtain ⟨hiddenFailure, visibleFailure⟩ := outer_failures_of_named_obstruction inverse distinct ending left
    exact ⟨hiddenFailure, .inl visibleFailure⟩
  · obtain ⟨hiddenFailure, visibleFailure⟩ := outer_failures_of_named_obstruction inverse distinct ending right
    exact ⟨hiddenFailure, .inr visibleFailure⟩
  · obtain ⟨hiddenFailure, visibleFailure⟩ := outer_failures_of_named_obstruction inverse distinct ending top
    exact ⟨hiddenFailure, .inr visibleFailure⟩

end Minerva.Experiments.RunKoszul.EndingCells.LiveHiding

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.mem_failedCubeLabels_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.mem_failedCubeLabels_iff

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.safe_iff_check_outer_count_closures' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.safe_iff_check_outer_count_closures

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.equal_failed_label_counts_lift_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.equal_failed_label_counts_lift_iff

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.safe_of_hidden_not_failed_outer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.safe_of_hidden_not_failed_outer

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.lost_actual_square_outer_failures' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.lost_actual_square_outer_failures
