import Minerva.Experiments.RunKoszul.LiveHiding
import Mathlib.Data.Finset.Union

/-!
# Dirty slices for live hiding

When clean residual appends lift, it suffices to test the least cut above
the hidden minimum in each feasible slice. Slices fix the retained dirty
occurrences. In a tagged class their identities are determined by the raw
label counts, including when an earlier copy of the hidden label survives.
-/

namespace Minerva.Experiments.RunKoszul.EndingCells.LiveHiding

universe u v w

section Occurrences

variable {State : Type u} {Event : Type v} [DecidableEq Event]
variable {A : Automaton State Event} {source : State}

/-- Clean named appends preserve the ability to adjoin the hidden occurrence. -/
def CleanLifts (total residual : RunClass A source) (hidden : Event) (dirty : Finset Event) : Prop :=
  ∀ ⦃event X Y⦄, event ∉ dirty → Append residual event X Y →
    IsCut total (insert hidden X) → IsCut total (insert hidden Y)

/-- Above the hidden minimum, a clean append cannot restore a missing hidden extension. -/
def CleanNoRepair (total residual : RunClass A source) (hidden : Event)
    (M dirty : Finset Event) : Prop :=
  ∀ ⦃event X Y⦄, event ∉ dirty → Append residual event X Y → M ⊆ X →
    IsCut total (insert hidden Y) → IsCut total (insert hidden X)

/-- An actual residual cut above the hidden minimum with exactly the selected dirty names. -/
structure DirtySlice (residual : RunClass A source) (M dirty selected X : Finset Event) : Prop where
  cut : IsCut residual X
  above : M ⊆ X
  exactDirty : X ∩ dirty = selected

theorem DirtySlice.contains {residual : RunClass A source} {M dirty selected X : Finset Event}
    (member : DirtySlice residual M dirty selected X) : M ∪ selected ⊆ X := by
  rw [← member.exactDirty]
  exact Finset.union_subset member.above Finset.inter_subset_left

/-- A least containing cut meeting the slice's equality test is its least member. -/
theorem LeastCut.least_in_dirty_slice {residual : RunClass A source}
    {M dirty selected L : Finset Event} (closure : LeastCut residual (M ∪ selected) L)
    (exactDirty : L ∩ dirty = selected) :
    DirtySlice residual M dirty selected L ∧
      ∀ ⦃X⦄, DirtySlice residual M dirty selected X → L ⊆ X :=
  ⟨⟨closure.cut, Finset.subset_union_left.trans closure.contains, exactDirty⟩,
    fun {_} member => closure.least member.cut member.contains⟩

/-- A feasible slice forces the least containing cut to have exactly the protected dirty names. -/
theorem LeastCut.dirty_slice_nonempty_iff {residual : RunClass A source}
    {M dirty selected L : Finset Event} (closure : LeastCut residual (M ∪ selected) L) :
    (∃ X, DirtySlice residual M dirty selected X) ↔ L ∩ dirty = selected := by
  constructor
  · rintro ⟨X, member⟩
    apply Finset.Subset.antisymm
    · rw [← member.exactDirty]
      exact Finset.inter_subset_inter_right (closure.least member.cut member.contains)
    · exact Finset.subset_inter (Finset.subset_union_right.trans closure.contains)
        (by rw [← member.exactDirty]; exact Finset.inter_subset_right)
  · intro exactDirty
    exact ⟨L, (closure.least_in_dirty_slice exactDirty).1⟩

/-- If a selected set contains only dirty names, overshooting it makes the slice infeasible. -/
theorem LeastCut.dirty_slice_empty_iff_overshoot {residual : RunClass A source}
    {M dirty selected L : Finset Event} (closure : LeastCut residual (M ∪ selected) L)
    (selectedDirty : selected ⊆ dirty) :
    (¬ ∃ X, DirtySlice residual M dirty selected X) ↔ ∃ event ∈ L ∩ dirty, event ∉ selected := by
  have covers : selected ⊆ L ∩ dirty :=
    Finset.subset_inter (Finset.subset_union_right.trans closure.contains) selectedDirty
  rw [closure.dirty_slice_nonempty_iff]
  constructor
  · intro different
    classical
    by_contra noOvershoot
    apply different
    refine Finset.Subset.antisymm ?_ covers
    intro event kept
    by_contra absent
    exact noOvershoot ⟨event, kept, absent⟩
  · rintro ⟨event, kept, absent⟩ equal
    exact absent (equal ▸ kept)

private theorem subset_of_append_path {residual : RunClass A source} {X Y : Finset Event}
    (path : Relation.ReflTransGen (fun S T => ∃ event, Append residual event S T) X Y) : X ⊆ Y := by
  induction path with
  | refl => rfl
  | tail _ step ih =>
    obtain ⟨_, append⟩ := step
    rw [append.added]
    exact ih.trans (Finset.subset_insert _ _)

variable [∀ state a b, Decidable (A.declared state a b)]

/-- Comparable cuts with equal dirty projections have a path of clean appends in their class. -/
theorem clean_append_path_of_same_dirty (inverse : InverseCube A source)
    {residual : RunClass A source} {X Y dirty : Finset Event} (distinct : Distinct residual)
    (sourceCut : IsCut residual X) (targetCut : IsCut residual Y) (included : X ⊆ Y)
    (same : X ∩ dirty = Y ∩ dirty) :
    Relation.ReflTransGen (fun S T => ∃ event, event ∉ dirty ∧ Append residual event S T) X Y := by
  have path := append_path_of_subset inverse distinct sourceCut targetCut included
  clear sourceCut targetCut included
  induction path with
  | refl => exact .refl
  | @tail U V path step ih =>
    obtain ⟨event, append⟩ := step
    have before : X ⊆ U := subset_of_append_path path
    have edge : U ⊆ V := by rw [append.added]; exact Finset.subset_insert _ _
    have agreement : X ∩ dirty = U ∩ dirty := Finset.Subset.antisymm
      (Finset.inter_subset_inter_right before)
      (by rw [same]; exact Finset.inter_subset_inter_right edge)
    have clean : event ∉ dirty := by
      intro isDirty
      have added : event ∈ V := by rw [append.added]; exact Finset.mem_insert_self _ _
      have earlier : event ∈ X ∩ dirty := same.symm ▸ Finset.mem_inter.mpr ⟨added, isDirty⟩
      exact append.fresh (before (Finset.mem_inter.mp earlier).1)
    exact .tail (ih agreement) ⟨event, clean, append⟩

theorem CleanLifts.along_same_dirty (inverse : InverseCube A source)
    {total residual : RunClass A source} {hidden : Event} {dirty X Y : Finset Event}
    (lifts : CleanLifts total residual hidden dirty) (distinct : Distinct residual)
    (lower : IsCut residual X) (upper : IsCut residual Y) (included : X ⊆ Y)
    (same : X ∩ dirty = Y ∩ dirty) (present : IsCut total (insert hidden X)) :
    IsCut total (insert hidden Y) := by
  have path := clean_append_path_of_same_dirty inverse distinct lower upper included same
  clear lower upper included same
  induction path with
  | refl => exact present
  | tail _ step ih =>
    obtain ⟨_, clean, append⟩ := step
    exact lifts clean append ih

theorem CleanNoRepair.along_same_dirty (inverse : InverseCube A source)
    {total residual : RunClass A source} {hidden : Event} {M dirty X Y : Finset Event}
    (noRepair : CleanNoRepair total residual hidden M dirty) (distinct : Distinct residual)
    (lower : IsCut residual X) (upper : IsCut residual Y) (included : X ⊆ Y)
    (above : M ⊆ X) (same : X ∩ dirty = Y ∩ dirty)
    (present : IsCut total (insert hidden Y)) : IsCut total (insert hidden X) := by
  have path := clean_append_path_of_same_dirty inverse distinct lower upper included same
  clear lower upper included same
  induction path with
  | refl => exact present
  | @tail U V path step ih =>
    obtain ⟨_, clean, append⟩ := step
    have ordinary : Relation.ReflTransGen (fun S T => ∃ event, Append residual event S T) X U :=
      path.mono (fun _ _ ⟨event, _, edge⟩ => ⟨event, edge⟩)
    exact ih (noRepair clean append (above.trans (subset_of_append_path ordinary)) present)

/-- When clean appends also cannot repair a failed extension above the minimum,
all members of a slice agree, including incomparable cuts. -/
theorem dirty_slice_lift_iff (inverse : InverseCube A source)
    {total residual : RunClass A source} {hidden : Event} {M dirty selected X Y : Finset Event}
    (distinct : Distinct residual) (lifts : CleanLifts total residual hidden dirty)
    (noRepair : CleanNoRepair total residual hidden M dirty)
    (left : DirtySlice residual M dirty selected X) (right : DirtySlice residual M dirty selected Y) :
    IsCut total (insert hidden X) ↔ IsCut total (insert hidden Y) := by
  obtain ⟨L, closure⟩ := exists_least_cut inverse distinct (left.contains.trans (cut_subset left.cut))
  have exactDirty := closure.dirty_slice_nonempty_iff.mp ⟨X, left⟩
  obtain ⟨least, minimal⟩ := closure.least_in_dirty_slice exactDirty
  have same {Z} (member : DirtySlice residual M dirty selected Z) :
      IsCut total (insert hidden L) ↔ IsCut total (insert hidden Z) :=
    ⟨lifts.along_same_dirty inverse distinct least.cut member.cut (minimal member)
        (least.exactDirty.trans member.exactDirty.symm),
      noRepair.along_same_dirty inverse distinct least.cut member.cut (minimal member)
        least.above (least.exactDirty.trans member.exactDirty.symm)⟩
  exact (same left).symm.trans (same right)

/-- With clean lifts, the only required tests are the closures of the hidden minimum
and the selected dirty names whose closures preserve the dirty selection. -/
theorem safe_iff_check_dirty_slice_closures (inverse : InverseCube A source)
    {total residual : RunClass A source} {hidden : Event} {M dirty : Finset Event}
    (distinct : Distinct total) (ending : Snoc residual hidden total)
    (minimum : HiddenMinimum total residual hidden M) (lifts : CleanLifts total residual hidden dirty) :
    Safe total residual hidden ↔
      ∀ ⦃selected L⦄, LeastCut residual (M ∪ selected) L → L ∩ dirty = selected →
        IsCut total (insert hidden L) := by
  rw [safe_iff_principal inverse distinct ending minimum]
  constructor
  · intro principal selected L closure exactDirty
    exact (principal closure.cut).mpr (closure.least_in_dirty_slice exactDirty).1.above
  · intro check X cut
    refine ⟨minimum.least cut, fun above => ?_⟩
    have member : DirtySlice residual M dirty (X ∩ dirty) X := ⟨cut, above, rfl⟩
    have residualDistinct := distinct_of_snoc distinct ending
    obtain ⟨L, closure⟩ := exists_least_cut inverse residualDistinct (member.contains.trans (cut_subset cut))
    have exactDirty := closure.dirty_slice_nonempty_iff.mp ⟨X, member⟩
    have subset := (closure.least_in_dirty_slice exactDirty).2 member
    exact lifts.along_same_dirty inverse residualDistinct closure.cut cut subset exactDirty
      (check closure exactDirty)

end Occurrences

section Counts

variable {State : Type u} {Event : Type v} {Name : Type w} [DecidableEq Event] [DecidableEq Name]
variable {A : Automaton State Event} {source : State} {label : Name → Event}

/-- The number of named occurrences of a raw label in a cut. -/
def rawCount (label : Name → Event) (X : Finset Name) (raw : Event) : Nat :=
  (X.filter (fun name => label name = raw)).card

omit [DecidableEq Name] in
theorem rawCount_mono {X Y : Finset Name} (included : X ⊆ Y) (raw : Event) :
    rawCount label X raw ≤ rawCount label Y raw :=
  Finset.card_le_card (Finset.filter_subset_filter _ included)

/-- A candidate below a count of the base cut must overshoot in that coordinate. -/
theorem LeastCut.count_overshoot_below_minimum {residual : RunClass (A.onOccurrences label) source}
    {M selected L : Finset Name} (closure : LeastCut residual (M ∪ selected) L)
    {raw : Event} {count : Nat} (below : count < rawCount label M raw) : count < rawCount label L raw :=
  Nat.lt_of_lt_of_le below (rawCount_mono (Finset.subset_union_left.trans closure.contains) raw)

/-- The first named occurrences of one raw label in the given representative. -/
def firstOccurrences (label : Name → Event) (word : List Name) (raw : Event) (count : Nat) :
    Finset Name := ((word.filter (fun name => decide (label name = raw))).take count).toFinset

private theorem mem_firstOccurrences {word : List Name} {raw : Event} {count : Nat} {name : Name}
    (member : name ∈ firstOccurrences label word raw count) : name ∈ word ∧ label name = raw := by
  have inFiber := List.mem_of_mem_take (List.mem_toFinset.mp member)
  simpa only [List.mem_filter, decide_eq_true_eq] using inFiber

private theorem toFinset_filter_label (label : Name → Event) (word : List Name) (raw : Event) :
    (word.filter (fun name => decide (label name = raw))).toFinset =
      word.toFinset.filter (fun name => label name = raw) := by
  ext name
  simp

private theorem rawCount_toFinset (label : Name → Event) {word : List Name}
    (named : word.Nodup) (raw : Event) :
    rawCount label word.toFinset raw = (word.filter (fun name => decide (label name = raw))).length := by
  rw [rawCount, ← toFinset_filter_label, List.toFinset_card_of_nodup (named.filter _)]

/-- In an actual cut the names of each raw label form an initial segment of its seed order. -/
theorem cut_label_eq_firstOccurrences {seed : Run (A.onOccurrences label) source} {X : Finset Name}
    (cut : IsCut (RunClass.ofRun seed) X) (raw : Event) :
    X.filter (fun name => label name = raw) = firstOccurrences label seed.word raw (rawCount label X raw) := by
  obtain ⟨run, initial, suffix, represents, named, rfl, split⟩ := cut
  have order := (RunClass.eq_iff_flips.mp represents.symm).preserves_label_order raw
  rw [firstOccurrences, rawCount_toFinset label named raw, order, split, List.filter_append,
    List.take_append_length, toFinset_filter_label]

/-- Dirty names are taken from the residual class, so the hidden name is excluded. -/
def retainedDirty (label : Name → Event) (residual : RunClass (A.onOccurrences label) source)
    (dirtyLabels : Finset Event) : Finset Name :=
  (occurrences residual).filter (fun name => label name ∈ dirtyLabels)

/-- Protect the specified initial ordinal segments in a representative of the residual class. -/
def protectedCounts (label : Name → Event) (word : List Name) (dirtyLabels : Finset Event)
    (counts : Event → Nat) : Finset Name :=
  dirtyLabels.biUnion (fun raw => firstOccurrences label word raw (counts raw))

private theorem mem_protectedCounts {word : List Name} {dirtyLabels : Finset Event}
    {counts : Event → Nat} {name : Name} :
    name ∈ protectedCounts label word dirtyLabels counts ↔ label name ∈ dirtyLabels ∧
      name ∈ firstOccurrences label word (label name) (counts (label name)) := by
  rw [protectedCounts, Finset.mem_biUnion]
  constructor
  · rintro ⟨raw, isDirty, member⟩
    have same := (mem_firstOccurrences member).2
    exact ⟨same.symm ▸ isDirty, same.symm ▸ member⟩
  · exact fun ⟨isDirty, member⟩ => ⟨label name, isDirty, member⟩

theorem protectedCounts_subset_retainedDirty {seed : Run (A.onOccurrences label) source}
    (dirtyLabels : Finset Event) (counts : Event → Nat) :
    protectedCounts label seed.word dirtyLabels counts ⊆
      retainedDirty label (RunClass.ofRun seed) dirtyLabels := by
  intro name member
  obtain ⟨isDirty, kept⟩ := mem_protectedCounts.mp member
  exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (mem_firstOccurrences kept).1, isDirty⟩

theorem cut_dirty_eq_protectedCounts {seed : Run (A.onOccurrences label) source} {X : Finset Name}
    (cut : IsCut (RunClass.ofRun seed) X) (dirtyLabels : Finset Event) :
    X ∩ retainedDirty label (RunClass.ofRun seed) dirtyLabels =
      protectedCounts label seed.word dirtyLabels (rawCount label X) := by
  ext name
  rw [Finset.mem_inter, mem_protectedCounts, ← cut_label_eq_firstOccurrences cut (label name)]
  simp only [retainedDirty, Finset.mem_filter, and_true]
  exact ⟨fun ⟨member, _, isDirty⟩ => ⟨isDirty, member⟩,
    fun ⟨isDirty, member⟩ => ⟨member, cut_subset cut member, isDirty⟩⟩

private theorem rawCount_inter_retainedDirty {residual : RunClass (A.onOccurrences label) source}
    {X : Finset Name} {dirtyLabels : Finset Event} {raw : Event} (cut : IsCut residual X)
    (isDirty : raw ∈ dirtyLabels) :
    rawCount label (X ∩ retainedDirty label residual dirtyLabels) raw = rawCount label X raw := by
  unfold rawCount
  congr 1
  ext name
  simp only [Finset.mem_filter, Finset.mem_inter, retainedDirty]
  constructor
  · exact fun ⟨⟨member, _⟩, same⟩ => ⟨member, same⟩
  · exact fun ⟨member, same⟩ => ⟨⟨member, cut_subset cut member, same.symm ▸ isDirty⟩, same⟩

private theorem protectedCounts_congr {word : List Name} {dirtyLabels : Finset Event}
    {left right : Event → Nat} (same : ∀ raw ∈ dirtyLabels, left raw = right raw) :
    protectedCounts label word dirtyLabels left = protectedCounts label word dirtyLabels right := by
  ext name
  simp only [mem_protectedCounts]
  exact and_congr_right (fun isDirty => by rw [same _ isDirty])

/-- Among actual cuts of a tagged class, fixing dirty names and fixing dirty raw counts are equivalent. -/
theorem same_dirty_iff_same_counts {seed : Run (A.onOccurrences label) source} {X Y : Finset Name}
    (left : IsCut (RunClass.ofRun seed) X) (right : IsCut (RunClass.ofRun seed) Y)
    (dirtyLabels : Finset Event) :
    X ∩ retainedDirty label (RunClass.ofRun seed) dirtyLabels =
        Y ∩ retainedDirty label (RunClass.ofRun seed) dirtyLabels ↔
      ∀ raw ∈ dirtyLabels, rawCount label X raw = rawCount label Y raw := by
  constructor
  · intro same raw isDirty
    rw [← rawCount_inter_retainedDirty (label := label) left isDirty, same,
      rawCount_inter_retainedDirty right isDirty]
  · intro same
    rw [cut_dirty_eq_protectedCounts left, cut_dirty_eq_protectedCounts right]
    exact protectedCounts_congr same

private theorem rawCount_protectedCounts {word : List Name} {dirtyLabels : Finset Event}
    {counts : Event → Nat} {raw : Event} (named : word.Nodup) (isDirty : raw ∈ dirtyLabels)
    (upper : counts raw ≤ rawCount label word.toFinset raw) :
    rawCount label (protectedCounts label word dirtyLabels counts) raw = counts raw := by
  have fiber : (protectedCounts label word dirtyLabels counts).filter (fun name => label name = raw) =
      firstOccurrences label word raw (counts raw) := by
    ext name
    simp only [Finset.mem_filter, mem_protectedCounts]
    constructor
    · rintro ⟨⟨_, member⟩, rfl⟩
      exact member
    · intro member
      have same := (mem_firstOccurrences member).2
      exact ⟨⟨same.symm ▸ isDirty, by simpa only [same] using member⟩, same⟩
  rw [rawCount_toFinset label named raw] at upper
  rw [rawCount, fiber, firstOccurrences,
    List.toFinset_card_of_nodup ((List.take_sublist _ _).nodup (named.filter _)),
    List.length_take_of_le upper]

theorem cut_dirty_eq_protectedCounts_iff {seed : Run (A.onOccurrences label) source} {X : Finset Name}
    {dirtyLabels : Finset Event} {counts : Event → Nat} (named : seed.word.Nodup)
    (cut : IsCut (RunClass.ofRun seed) X)
    (bounds : ∀ raw ∈ dirtyLabels, counts raw ≤ rawCount label seed.word.toFinset raw) :
    X ∩ retainedDirty label (RunClass.ofRun seed) dirtyLabels =
        protectedCounts label seed.word dirtyLabels counts ↔
      ∀ raw ∈ dirtyLabels, rawCount label X raw = counts raw := by
  constructor
  · intro exactDirty raw isDirty
    rw [← rawCount_inter_retainedDirty (label := label) cut isDirty, exactDirty]
    exact rawCount_protectedCounts named isDirty (bounds raw isDirty)
  · intro exactCounts
    rw [cut_dirty_eq_protectedCounts cut]
    exact protectedCounts_congr exactCounts

/-- For counts within the retained multiplicities, a feasible slice exists exactly when
its closure does not exceed the requested count for any dirty raw label. -/
theorem LeastCut.count_slice_nonempty_iff_no_overshoot
    {seed : Run (A.onOccurrences label) source} {M L : Finset Name}
    {dirtyLabels : Finset Event} {counts : Event → Nat} (named : seed.word.Nodup)
    (bounds : ∀ raw ∈ dirtyLabels, counts raw ≤ rawCount label seed.word.toFinset raw)
    (closure : LeastCut (RunClass.ofRun seed) (M ∪ protectedCounts label seed.word dirtyLabels counts) L) :
    (∃ X, IsCut (RunClass.ofRun seed) X ∧ M ⊆ X ∧
      ∀ raw ∈ dirtyLabels, rawCount label X raw = counts raw) ↔
    ∀ raw ∈ dirtyLabels, rawCount label L raw ≤ counts raw := by
  calc
    _ ↔ ∃ X, DirtySlice (RunClass.ofRun seed) M (retainedDirty label (RunClass.ofRun seed) dirtyLabels)
          (protectedCounts label seed.word dirtyLabels counts) X := by
      constructor
      · rintro ⟨X, cut, above, exactCounts⟩
        exact ⟨X, cut, above, (cut_dirty_eq_protectedCounts_iff named cut bounds).mpr exactCounts⟩
      · rintro ⟨X, cut, above, exactDirty⟩
        exact ⟨X, cut, above, (cut_dirty_eq_protectedCounts_iff named cut bounds).mp exactDirty⟩
    _ ↔ L ∩ retainedDirty label (RunClass.ofRun seed) dirtyLabels =
          protectedCounts label seed.word dirtyLabels counts := closure.dirty_slice_nonempty_iff
    _ ↔ ∀ raw ∈ dirtyLabels, rawCount label L raw = counts raw :=
      cut_dirty_eq_protectedCounts_iff named closure.cut bounds
    _ ↔ _ := by
      constructor
      · exact fun equal raw isDirty => (equal raw isDirty).le
      · intro noOvershoot raw isDirty
        have protectedInClosure := Finset.subset_union_right.trans closure.contains
        exact Nat.le_antisymm (noOvershoot raw isDirty) (by
          rw [← rawCount_protectedCounts (label := label) named isDirty (bounds raw isDirty)]
          exact rawCount_mono protectedInClosure raw)

/-- Every retained copy of the hidden raw label belongs to the hidden minimum. -/
theorem retained_hidden_label_subset_minimum
    {total : RunClass (A.onOccurrences label) source} {seed : Run (A.onOccurrences label) source}
    {hidden : Name} {M : Finset Name} (distinct : Distinct total)
    (ending : Snoc (RunClass.ofRun seed) hidden total)
    (minimum : HiddenMinimum total (RunClass.ofRun seed) hidden M) :
    seed.word.toFinset.filter (fun name => label name = label hidden) ⊆ M := by
  obtain ⟨step, represents⟩ := ending.of_representative rfl
  let complete := seed.snoc hidden total.target step
  let fiber := seed.word.filter (fun name => decide (label name = label hidden))
  let count := rawCount label (insert hidden M) (label hidden)
  have word : complete.word.filter (fun name => decide (label name = label hidden)) =
      fiber ++ [hidden] := by simp [complete, fiber, Run.snoc]
  have cut : IsCut (RunClass.ofRun complete) (insert hidden M) := represents.symm ▸ minimum.presentCut
  have ordinals : (insert hidden M).filter (fun name => label name = label hidden) =
      ((fiber ++ [hidden]).take count).toFinset := by
    simpa only [firstOccurrences, word, count] using cut_label_eq_firstOccurrences cut (label hidden)
  have fresh : hidden ∉ seed.word.toFinset := snoc_fresh distinct ending
  have reachesHidden : fiber.length < count := by
    by_contra! short
    have hiddenKept : hidden ∈ ((fiber ++ [hidden]).take count).toFinset := by
      rw [← ordinals]
      simp
    rw [List.take_append_of_le_length short] at hiddenKept
    exact fresh (List.mem_toFinset.mpr (List.mem_of_mem_filter (List.mem_of_mem_take
      (List.mem_toFinset.mp hiddenKept))))
  have allOrdinals : (fiber ++ [hidden]).length ≤ count := by
    simpa using Nat.succ_le_of_lt reachesHidden
  rw [List.take_of_length_le allOrdinals] at ordinals
  intro name member
  have visible : name ≠ hidden := fun equal => fresh (equal ▸ (Finset.mem_filter.mp member).1)
  have inFiber : name ∈ fiber := by
    apply List.mem_toFinset.mp
    simpa only [fiber, toFinset_filter_label] using member
  have inPresent : name ∈ (insert hidden M).filter (fun name => label name = label hidden) := by
    rw [ordinals]
    exact List.mem_toFinset.mpr (List.mem_append_left _ inFiber)
  exact (Finset.mem_insert.mp (Finset.mem_filter.mp inPresent).1).resolve_left visible

/-- The count of the hidden raw label is fixed on every residual cut above the minimum. -/
theorem rawCount_hidden_eq_retained
    {total : RunClass (A.onOccurrences label) source} {seed : Run (A.onOccurrences label) source}
    {hidden : Name} {M X : Finset Name} (distinct : Distinct total)
    (ending : Snoc (RunClass.ofRun seed) hidden total)
    (minimum : HiddenMinimum total (RunClass.ofRun seed) hidden M)
    (cut : IsCut (RunClass.ofRun seed) X) (above : M ⊆ X) :
    rawCount label X (label hidden) = rawCount label seed.word.toFinset (label hidden) := by
  apply Nat.le_antisymm (rawCount_mono (cut_subset cut) _)
  apply Finset.card_le_card
  intro name inFiber
  exact Finset.mem_filter.mpr ⟨above (retained_hidden_label_subset_minimum distinct ending minimum inFiber),
    (Finset.mem_filter.mp inFiber).2⟩

variable [∀ state a b, Decidable (A.declared state a b)]

/-- The closure query exists for every proposed vector because it protects only
occurrences in the residual representative and the given residual cut. -/
theorem exists_count_slice_closure (inverse : InverseCube A source)
    {seed : Run (A.onOccurrences label) source} {M : Finset Name}
    (distinct : Distinct (RunClass.ofRun seed)) (base : IsCut (RunClass.ofRun seed) M)
    (dirtyLabels : Finset Event) (counts : Event → Nat) :
    ∃ L, LeastCut (RunClass.ofRun seed) (M ∪ protectedCounts label seed.word dirtyLabels counts) L := by
  letI (state : State) (a b : Name) : Decidable ((A.onOccurrences label).declared state a b) :=
    inferInstanceAs (Decidable (A.declared state (label a) (label b)))
  exact exists_least_cut (inverseCube_onOccurrences label inverse) distinct
    (Finset.union_subset (cut_subset base)
      ((protectedCounts_subset_retainedDirty dirtyLabels counts).trans (Finset.filter_subset _ _)))

/-- The least-cut test can be indexed by retained raw counts. Counts below a coordinate
of the minimum always overshoot there, since the closure contains the minimum. -/
theorem safe_iff_check_count_slice_closures (inverse : InverseCube A source)
    {total : RunClass (A.onOccurrences label) source} {seed : Run (A.onOccurrences label) source}
    {hidden : Name} {M : Finset Name} {dirtyLabels : Finset Event}
    (distinct : Distinct total) (ending : Snoc (RunClass.ofRun seed) hidden total)
    (minimum : HiddenMinimum total (RunClass.ofRun seed) hidden M)
    (lifts : CleanLifts total (RunClass.ofRun seed) hidden
      (retainedDirty label (RunClass.ofRun seed) dirtyLabels)) :
    Safe total (RunClass.ofRun seed) hidden ↔
      ∀ (counts : Event → Nat), (∀ raw ∈ dirtyLabels, counts raw ≤ rawCount label seed.word.toFinset raw) →
        ∀ ⦃L⦄, LeastCut (RunClass.ofRun seed) (M ∪ protectedCounts label seed.word dirtyLabels counts) L →
          (∀ raw ∈ dirtyLabels, rawCount label L raw ≤ counts raw) → IsCut total (insert hidden L) := by
  letI (state : State) (a b : Name) : Decidable ((A.onOccurrences label).declared state a b) :=
    inferInstanceAs (Decidable (A.declared state (label a) (label b)))
  have taggedInverse := inverseCube_onOccurrences label inverse
  have residualDistinct := distinct_of_snoc distinct ending
  have named := residualDistinct seed rfl
  rw [safe_iff_principal taggedInverse distinct ending minimum]
  constructor
  · intro principal counts _ L closure _
    exact (principal closure.cut).mpr (Finset.subset_union_left.trans closure.contains)
  · intro check X cut
    refine ⟨minimum.least cut, fun above => ?_⟩
    let counts := rawCount label X
    have bounds : ∀ raw ∈ dirtyLabels, counts raw ≤ rawCount label seed.word.toFinset raw :=
      fun raw _ => rawCount_mono (cut_subset cut) raw
    have member : DirtySlice (RunClass.ofRun seed) M (retainedDirty label (RunClass.ofRun seed) dirtyLabels)
        (protectedCounts label seed.word dirtyLabels counts) X :=
      ⟨cut, above, cut_dirty_eq_protectedCounts cut dirtyLabels⟩
    obtain ⟨L, closure⟩ := exists_count_slice_closure inverse residualDistinct minimum.residualCut
      dirtyLabels counts
    have exactDirty := closure.dirty_slice_nonempty_iff.mp ⟨X, member⟩
    have exactCounts := (cut_dirty_eq_protectedCounts_iff named closure.cut bounds).mp exactDirty
    have included := (closure.least_in_dirty_slice exactDirty).2 member
    exact lifts.along_same_dirty taggedInverse residualDistinct closure.cut cut included
      (exactDirty.trans member.exactDirty.symm) (check counts bounds closure (fun raw h => (exactCounts raw h).le))

/-- With both clean edge laws, two actual cuts above the minimum agreeing on the
retained dirty raw counts agree on whether they admit the hidden occurrence. -/
theorem same_counts_lift_iff (inverse : InverseCube A source)
    {total : RunClass (A.onOccurrences label) source} {seed : Run (A.onOccurrences label) source}
    {hidden : Name} {M X Y : Finset Name} {dirtyLabels : Finset Event}
    (distinct : Distinct (RunClass.ofRun seed))
    (lifts : CleanLifts total (RunClass.ofRun seed) hidden
      (retainedDirty label (RunClass.ofRun seed) dirtyLabels))
    (noRepair : CleanNoRepair total (RunClass.ofRun seed) hidden M
      (retainedDirty label (RunClass.ofRun seed) dirtyLabels))
    (left : IsCut (RunClass.ofRun seed) X) (right : IsCut (RunClass.ofRun seed) Y)
    (aboveLeft : M ⊆ X) (aboveRight : M ⊆ Y)
    (same : ∀ raw ∈ dirtyLabels, rawCount label X raw = rawCount label Y raw) :
    IsCut total (insert hidden X) ↔ IsCut total (insert hidden Y) := by
  letI (state : State) (a b : Name) : Decidable ((A.onOccurrences label).declared state a b) :=
    inferInstanceAs (Decidable (A.declared state (label a) (label b)))
  have exactDirty := (same_dirty_iff_same_counts left right dirtyLabels).mpr same
  exact dirty_slice_lift_iff (inverseCube_onOccurrences label inverse) distinct lifts noRepair
    ⟨left, aboveLeft, exactDirty⟩ ⟨right, aboveRight, rfl⟩

end Counts

end Minerva.Experiments.RunKoszul.EndingCells.LiveHiding

namespace Minerva.Experiments.RunKoszul.SparseHidingSliceExamples

open EndingCells EndingCells.LiveHiding

inductive Label
  | a | h | g
  deriving DecidableEq

open Label

private def guardStep (state : Bool) : Label → Option Bool
  | g => some state
  | _ => some true

private def guardDeclared (state : Bool) (x y : Label) : Prop :=
  x ≠ y ∧ (state = false ∨ (x ≠ g ∧ y ≠ g))

private def guardTable : Automaton Bool Label where
  step := guardStep
  declared := guardDeclared
  symmetric := fun ⟨different, allowed⟩ => ⟨different.symm, allowed.imp_right And.symm⟩
  irreflexive := fun _ _ declared => declared.1 rfl
  square := by
    intro state x y _
    cases x <;> cases y <;> exact ⟨_, rfl, rfl⟩

private instance guardTableDecision (state : Bool) (x y : Label) :
    Decidable (guardTable.declared state x y) :=
  inferInstanceAs (Decidable (x ≠ y ∧ (state = false ∨ (x ≠ g ∧ y ≠ g))))

private theorem guard_upper_absent (state : Bool) (x y z : Label) : ¬ UpperHalf guardTable state x y z := by
  rintro ⟨outer, ⟨leftState, leftStep, leftPair⟩, ⟨rightState, rightStep, rightPair⟩⟩
  cases state <;> cases x <;> cases y <;> cases z <;>
    simp_all [guardTable, guardStep, guardDeclared]

private theorem guard_lower_iff (state : Bool) (x y z : Label) :
    LowerHalf guardTable state x y z ↔ state = false ∧ y = g ∧ ((x = a ∧ z = h) ∨ (x = h ∧ z = a)) := by
  cases state <;> cases x <;> cases y <;> cases z <;>
    simp [LowerHalf, guardTable, guardStep, guardDeclared]

private def ga : Run guardTable false := ⟨[g, a], true, rfl⟩
private def ag : Run guardTable false := ⟨[a, g], true, rfl⟩
private def gah : Run guardTable false := ⟨[g, a, h], true, rfl⟩
private def gha : Run guardTable false := ⟨[g, h, a], true, rfl⟩
private def hga : Run guardTable false := ⟨[h, g, a], true, rfl⟩

private abbrev guardResidual := RunClass.ofRun ga
private abbrev guardTotal := RunClass.ofRun gah

private def guardWords : List (List Label) := [[g, a, h], [a, g, h], [g, h, a], [h, g, a]]

private theorem guard_flip_closed {r s : Run guardTable false} (member : r.word ∈ guardWords)
    (flip : Flip guardTable false r s) : s.word ∈ guardWords := by
  cases flip with
  | swap base x y tail declared rWord sWord =>
    have length : r.word.length = 3 := by
      simp only [guardWords, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with word | word | word | word <;> rw [word] <;> rfl
    obtain ⟨head, state, ran⟩ := base
    change guardDeclared state x y at declared
    change r.word = head ++ x :: y :: tail at rWord
    change s.word = head ++ y :: x :: tail at sWord
    have bounded : head.length ≤ 1 := by
      simp only [rWord, List.length_append, List.length_cons] at length
      omega
    rcases head with _ | ⟨prior, rest⟩
    · rw [rWord] at member
      rw [sWord]
      simp only [guardWords, List.nil_append, List.mem_cons, List.not_mem_nil, or_false,
        List.cons.injEq] at member ⊢
      rcases member with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
    · have restEmpty : rest = [] := List.length_eq_zero_iff.mp (by simpa using bounded)
      subst rest
      rw [rWord] at member
      rw [sWord]
      simp only [guardWords, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false, List.cons.injEq] at member ⊢
      rcases member with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · decide
      · have same : state = true := Option.some.inj (ran.symm.trans rfl)
        exact ((by simp [guardDeclared] : ¬ guardDeclared true g h) (same ▸ declared)).elim
      · decide
      · have same : state = true := Option.some.inj (ran.symm.trans rfl)
        exact ((by simp [guardDeclared] : ¬ guardDeclared true g a) (same ▸ declared)).elim

private theorem guard_class_words (run : Run guardTable false) (represents : RunClass.ofRun run = guardTotal) :
    run.word ∈ guardWords := by
  have path := RunClass.eq_iff_flips.mp represents.symm
  clear represents
  induction path with
  | refl => decide
  | tail _ flip ih => exact guard_flip_closed ih flip

private theorem guard_hidden_and_a_blocked : ¬ IsCut guardTotal ({h, a} : Finset Label) := by
  rintro ⟨run, initial, suffix, represents, named, names, split⟩
  have length : initial.length = 2 := by rw [← List.toFinset_card_of_nodup named, names]; decide
  have initialWord : initial = run.word.take 2 := by rw [← length, split, List.take_append_length]
  have member := guard_class_words run represents
  simp only [guardWords, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with word | word | word | word <;> rw [initialWord, word] at names
  all_goals exact (by decide : g ∉ ({h, a} : Finset Label)) (names ▸ (by decide : g ∈ _))

private theorem guard_residual_a : IsCut guardResidual ({a} : Finset Label) := by
  have flip : Flip guardTable false ag ga := .swap (Run.empty _ _) a g [] (by decide) rfl rfl
  exact ⟨ag, [a], [g], RunClass.eq_iff_flips.mpr (.single flip), by decide, by decide, rfl⟩

private theorem guard_residual_full : IsCut guardResidual ({a, g} : Finset Label) := by
  exact ⟨ga, [g, a], [], rfl, by decide, by decide, rfl⟩

private theorem guard_total_full : IsCut guardTotal ({h, a, g} : Finset Label) := by
  exact ⟨gah, [g, a, h], [], rfl, by decide, by decide, rfl⟩

private theorem gha_represents : RunClass.ofRun gha = guardTotal := by
  let base : Run guardTable false := ⟨[g], false, rfl⟩
  exact RunClass.eq_iff_flips.mpr (.single (.swap base h a [] (by decide) rfl rfl))

private theorem guard_minimum : HiddenMinimum guardTotal guardResidual h ∅ where
  residualCut := ⟨ga, [], [g, a], rfl, by decide, rfl, rfl⟩
  presentCut := by
    have same : RunClass.ofRun hga = RunClass.ofRun gha :=
      RunClass.eq_iff_flips.mpr (.single (.swap (Run.empty _ _) h g [a] (by decide) rfl rfl))
    exact ⟨hga, [h], [g, a], same.trans gha_represents, by decide, by decide, rfl⟩
  least := fun {_} _ _ => Finset.empty_subset _

/-- The guard is the sole failed middle. The table satisfies inverse admission at both states. -/
theorem guard_failure_roles : InverseCube guardTable false ∧
    ∀ state x y z, (LowerHalf guardTable state x y z ∧ ¬ UpperHalf guardTable state x y z) ↔
      state = false ∧ y = g ∧ ((x = a ∧ z = h) ∨ (x = h ∧ z = a)) :=
  ⟨fun run x y z upper => (guard_upper_absent run.target x y z upper).elim,
    fun state x y z => ⟨fun failed => (guard_lower_iff state x y z).mp failed.1,
      fun config => ⟨(guard_lower_iff state x y z).mpr config, guard_upper_absent state x y z⟩⟩⟩

/-- At concrete `{h}`, the residual append of `a` demands the absent cut `{h,a}`. -/
theorem guard_reset_obstruction : EdgeObstruction guardTotal guardResidual h ∅ a where
  visible := by decide
  residualStep := ⟨guard_minimum.residualCut, guard_residual_a, by decide, by decide⟩
  afterHidden := guard_minimum.presentCut
  blocked := guard_hidden_and_a_blocked

/-- The two actual cuts have the same outer counts above the hidden minimum. Adding the
guard restores the hidden extension, and the bad cut is the closure of the protected name. -/
theorem guard_repairs_outer_slice :
    Snoc guardResidual h guardTotal ∧ Distinct guardTotal ∧ HiddenMinimum guardTotal guardResidual h ∅ ∧
    DirtySlice guardResidual ∅ {a} {a} {a} ∧ DirtySlice guardResidual ∅ {a} {a} {a, g} ∧
    (∀ raw ∈ ({a, h} : Finset Label), rawCount id {a} raw = rawCount id {a, g} raw) ∧
    LeastCut guardResidual {a} {a} ∧ ¬ IsCut guardTotal ({h, a} : Finset Label) ∧
    IsCut guardTotal ({h, a, g} : Finset Label) := by
  refine ⟨Snoc.of_word ga gah rfl, distinct_of_word (show gah.word.Nodup by decide), guard_minimum,
    ⟨guard_residual_a, Finset.empty_subset _, by decide⟩,
    ⟨guard_residual_full, Finset.empty_subset _, by decide⟩,
    ?_, ⟨guard_residual_a, Finset.Subset.rfl, fun {_} _ included => included⟩,
    guard_hidden_and_a_blocked, guard_total_full⟩
  intro raw outer
  simp only [Finset.mem_insert, Finset.mem_singleton] at outer
  rcases outer with rfl | rfl <;> decide

/-- The weaker clean-lift premise is valid on the guard table even though the
append of the middle-only guard can repair a hidden extension. -/
theorem guard_lifts_without_noRepair : CleanLifts guardTotal guardResidual h {a} ∧
    ¬ CleanNoRepair guardTotal guardResidual h ∅ {a} := by
  constructor
  · intro event X Y clean append _
    have ambient : Y ⊆ ({a, g} : Finset Label) := (cut_subset append.target).trans (by decide)
    have added : event ∈ Y := by rw [append.added]; exact Finset.mem_insert_self _ _
    have eventGuard : event = g := Finset.mem_singleton.mp
      ((Finset.mem_insert.mp (ambient added)).resolve_left (by simpa using clean))
    have guardIn : g ∈ Y := eventGuard ▸ added
    have hiddenOut : h ∉ Y := fun member => (by decide : h ∉ ({a, g} : Finset Label)) (ambient member)
    by_cases visible : a ∈ Y
    · have full : Y = {a, g} := by ext event; cases event <;> simp [visible, guardIn, hiddenOut]
      rw [full]
      exact guard_total_full
    · have guardOnly : Y = {g} := by ext event; cases event <;> simp [visible, guardIn, hiddenOut]
      rw [guardOnly]
      exact ⟨gha, [g, h], [a], gha_represents, by decide, by decide, rfl⟩
  · intro noRepair
    have append : Append guardResidual g ({a} : Finset Label) {a, g} :=
      ⟨guard_residual_a, guard_residual_full, by decide, by decide⟩
    exact guard_hidden_and_a_blocked
      (noRepair (by decide) append (Finset.empty_subset _) guard_total_full)

end Minerva.Experiments.RunKoszul.SparseHidingSliceExamples

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.LeastCut.least_in_dirty_slice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.LeastCut.least_in_dirty_slice

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.LeastCut.dirty_slice_nonempty_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.LeastCut.dirty_slice_nonempty_iff

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.LeastCut.dirty_slice_empty_iff_overshoot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.LeastCut.dirty_slice_empty_iff_overshoot

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.clean_append_path_of_same_dirty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.clean_append_path_of_same_dirty

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.CleanLifts.along_same_dirty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.CleanLifts.along_same_dirty

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.CleanNoRepair.along_same_dirty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.CleanNoRepair.along_same_dirty

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.dirty_slice_lift_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.dirty_slice_lift_iff

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.safe_iff_check_dirty_slice_closures' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.safe_iff_check_dirty_slice_closures

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.cut_label_eq_firstOccurrences' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.cut_label_eq_firstOccurrences

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.protectedCounts_subset_retainedDirty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.protectedCounts_subset_retainedDirty

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.LeastCut.count_overshoot_below_minimum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.LeastCut.count_overshoot_below_minimum

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.same_dirty_iff_same_counts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.same_dirty_iff_same_counts

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.cut_dirty_eq_protectedCounts_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.cut_dirty_eq_protectedCounts_iff

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.LeastCut.count_slice_nonempty_iff_no_overshoot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.LeastCut.count_slice_nonempty_iff_no_overshoot

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.retained_hidden_label_subset_minimum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.retained_hidden_label_subset_minimum

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.rawCount_hidden_eq_retained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.rawCount_hidden_eq_retained

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.exists_count_slice_closure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.exists_count_slice_closure

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.safe_iff_check_count_slice_closures' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.safe_iff_check_count_slice_closures

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.same_counts_lift_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.same_counts_lift_iff

/--
info: 'Minerva.Experiments.RunKoszul.SparseHidingSliceExamples.guard_failure_roles' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.SparseHidingSliceExamples.guard_failure_roles

/--
info: 'Minerva.Experiments.RunKoszul.SparseHidingSliceExamples.guard_reset_obstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.SparseHidingSliceExamples.guard_reset_obstruction

/--
info: 'Minerva.Experiments.RunKoszul.SparseHidingSliceExamples.guard_repairs_outer_slice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.SparseHidingSliceExamples.guard_repairs_outer_slice

/--
info: 'Minerva.Experiments.RunKoszul.SparseHidingSliceExamples.guard_lifts_without_noRepair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.SparseHidingSliceExamples.guard_lifts_without_noRepair
