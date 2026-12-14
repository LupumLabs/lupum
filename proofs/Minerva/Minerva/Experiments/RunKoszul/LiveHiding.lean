import Minerva.Experiments.RunKoszul.OccurrenceCuts

/-!
# Live hiding of an endable occurrence

The graph of single-occurrence erasure compares actual cuts. Silent paths are
directional. In particular, a forward match cannot silently undo a hidden
occurrence that is already present. Named undo matches are available
independently of the forward safety condition.
-/

namespace Minerva.Experiments.RunKoszul.EndingCells.LiveHiding

universe u v w

variable {State : Type u} {Event : Type v} [DecidableEq Event]
variable {A : Automaton State Event} {source : State}

abbrev SilentAppends (total : RunClass A source) (hidden : Event) :=
  Relation.ReflTransGen (Append total hidden)

abbrev SilentUndos (total : RunClass A source) (hidden : Event) :=
  Relation.ReflTransGen (Undo total hidden)

/-- A named append with any silent appends before and after it. -/
def WeakAppend (total : RunClass A source) (hidden event : Event)
    (F G : Finset Event) : Prop :=
  ∃ before after, SilentAppends total hidden F before ∧ Append total event before after ∧
    SilentAppends total hidden after G

/-- A named undo with any silent undos before and after it. -/
def WeakUndo (total : RunClass A source) (hidden event : Event)
    (F G : Finset Event) : Prop :=
  ∃ before after, SilentUndos total hidden F before ∧ Undo total event before after ∧
    SilentUndos total hidden after G

theorem Append.erase_silent {total : RunClass A source} {hidden : Event} {F G : Finset Event}
    (step : Append total hidden F G) : G.erase hidden = F.erase hidden := by
  rw [step.added, Finset.erase_insert_eq_erase]

theorem SilentAppends.erase_eq {total : RunClass A source} {hidden : Event} {F G : Finset Event}
    (path : SilentAppends total hidden F G) : F.erase hidden = G.erase hidden := by
  induction path with
  | refl => rfl
  | tail _ step ih => exact ih.trans step.erase_silent.symm

theorem SilentUndos.erase_eq {total : RunClass A source} {hidden : Event} {F G : Finset Event}
    (path : SilentUndos total hidden F G) : F.erase hidden = G.erase hidden := by
  induction path with
  | refl => rfl
  | tail _ step ih => exact ih.trans (Append.erase_silent step)

private theorem silentAppends_eq_of_mem {total : RunClass A source} {hidden : Event}
    {F G : Finset Event} (path : SilentAppends total hidden F G) (member : hidden ∈ F) : F = G := by
  induction path with
  | refl => rfl
  | tail _ step ih => exact (step.fresh (ih ▸ member)).elim

/-- On the present side of the fiber, even a weak append has to realize the
one-name extension of the concrete cut. -/
theorem WeakAppend.required_cut {total : RunClass A source} {hidden event : Event}
    {F G : Finset Event} (path : WeakAppend total hidden event F G) (present : hidden ∈ F) :
    IsCut total (insert event F) := by
  obtain ⟨before, after, leading, visible, _⟩ := path
  have same := silentAppends_eq_of_mem leading present
  simpa [← same, visible.added] using visible.target

/-- The graph of erasing the hidden occurrence is a direction-preserving weak
bisimulation over actual cuts. Every backward challenge starts at the given
concrete cut, even if a different concrete cut has the same projection. -/
structure Safe (total residual : RunClass A source) (hidden : Event) : Prop where
  projectCut : ∀ ⦃F⦄, IsCut total F → IsCut residual (F.erase hidden)
  silentAppend : ∀ ⦃F G⦄, Append total hidden F G → F.erase hidden = G.erase hidden
  silentUndo : ∀ ⦃F G⦄, Undo total hidden F G → F.erase hidden = G.erase hidden
  projectAppend : ∀ ⦃event F G⦄, event ≠ hidden → Append total event F G →
    Append residual event (F.erase hidden) (G.erase hidden)
  projectUndo : ∀ ⦃event F G⦄, event ≠ hidden → Undo total event F G →
    Undo residual event (F.erase hidden) (G.erase hidden)
  liftAppend : ∀ ⦃F event Y⦄, IsCut total F → event ≠ hidden →
    Append residual event (F.erase hidden) Y →
    ∃ G, G.erase hidden = Y ∧ WeakAppend total hidden event F G
  liftUndo : ∀ ⦃F event Y⦄, IsCut total F → event ≠ hidden →
    Undo residual event (F.erase hidden) Y →
    ∃ G, G.erase hidden = Y ∧ WeakUndo total hidden event F G

/-- Residual cuts that admit the hidden occurrence are closed upwards among
actual residual cuts. -/
def UpwardClosed (total residual : RunClass A source) (hidden : Event) : Prop :=
  ∀ ⦃X Y⦄, IsCut residual X → IsCut residual Y → X ⊆ Y →
    IsCut total (insert hidden X) → IsCut total (insert hidden Y)

/-- The exact local failure. The starting cut already contains the hidden
occurrence, and the residual next step cannot be appended there. -/
structure EdgeObstruction (total residual : RunClass A source) (hidden : Event)
    (Y : Finset Event) (event : Event) : Prop where
  visible : event ≠ hidden
  residualStep : Append residual event Y (insert event Y)
  afterHidden : IsCut total (insert hidden Y)
  blocked : ¬ IsCut total (insert hidden (insert event Y))

theorem no_weak_append_of_obstruction {total residual : RunClass A source}
    {hidden event : Event} {Y : Finset Event}
    (obstruction : EdgeObstruction total residual hidden Y event) :
    ¬ ∃ G, G.erase hidden = insert event Y ∧ WeakAppend total hidden event (insert hidden Y) G := by
  rintro ⟨_, _, path⟩
  exact obstruction.blocked (by simpa [Finset.insert_comm] using path.required_cut (by simp))

/-- A failed lift from the present side refutes the graph condition. Residual
cuts must use the original names and exclude the hidden name. -/
theorem not_safe_of_obstruction {total residual : RunClass A source}
    {hidden event : Event} {Y : Finset Event}
    (omits : hidden ∉ Y) (obstruction : EdgeObstruction total residual hidden Y event) :
    ¬ Safe total residual hidden := by
  intro safe
  have project : (insert hidden Y).erase hidden = Y := Finset.erase_insert omits
  have challenge := safe.liftAppend obstruction.afterHidden obstruction.visible
    (show Append residual event ((insert hidden Y).erase hidden) (insert event Y) by
      rw [project]
      exact obstruction.residualStep)
  exact no_weak_append_of_obstruction obstruction challenge

variable [∀ state a b, Decidable (A.declared state a b)]

theorem project_append (inverse : InverseCube A source)
    {total residual : RunClass A source} {hidden event : Event} {F G : Finset Event}
    (distinct : Distinct total) (ending : Snoc residual hidden total)
    (visible : event ≠ hidden) (step : Append total event F G) :
    Append residual event (F.erase hidden) (G.erase hidden) :=
  ⟨erase_cut inverse distinct ending step.source, erase_cut inverse distinct ending step.target,
    fun present => step.fresh (Finset.mem_of_mem_erase present), by
      rw [step.added, Finset.erase_insert_of_ne visible]⟩

/-- A residual undo lifts either directly or by first undoing the hidden
occurrence. -/
theorem lift_undo_two_or_fewer (inverse : InverseCube A source)
    {total residual : RunClass A source} {hidden event : Event} {F Y : Finset Event}
    (distinct : Distinct total) (ending : Snoc residual hidden total)
    (cut : IsCut total F) (step : Undo residual event (F.erase hidden) Y) :
    ∃ G, G.erase hidden = Y ∧ (Undo total event F G ∨
      (Undo total hidden F (F.erase hidden) ∧ Undo total event (F.erase hidden) G)) := by
  have back := (residual_cut_iff inverse distinct ending).mp step.source
  have here := (residual_cut_iff inverse distinct ending).mp step.target
  have actual : Undo total event (F.erase hidden) Y :=
    ⟨back.1, here.1, step.fresh, step.added⟩
  refine ⟨Y, Finset.erase_eq_of_notMem back.2, ?_⟩
  by_cases present : hidden ∈ F
  · exact .inr ⟨⟨here.1, cut, here.2, (Finset.insert_erase present).symm⟩, actual⟩
  · exact .inl (Finset.erase_eq_of_notMem present ▸ actual)

theorem lift_undo (inverse : InverseCube A source)
    {total residual : RunClass A source} {hidden event : Event} {F Y : Finset Event}
    (distinct : Distinct total) (ending : Snoc residual hidden total)
    (cut : IsCut total F) (step : Undo residual event (F.erase hidden) Y) :
    ∃ G, G.erase hidden = Y ∧ WeakUndo total hidden event F G := by
  obtain ⟨G, projects, direct | ⟨silent, visible⟩⟩ :=
    lift_undo_two_or_fewer inverse distinct ending cut step
  · exact ⟨G, projects, F, G, .refl, direct, .refl⟩
  · exact ⟨G, projects, F.erase hidden, G, .single silent, visible, .refl⟩

private theorem lift_append_of_edge_guard (inverse : InverseCube A source)
    {total residual : RunClass A source} {hidden event : Event} {F Y : Finset Event}
    (distinct : Distinct total) (ending : Snoc residual hidden total)
    (guard : ∀ ⦃event X Y⦄, Append residual event X Y →
      IsCut total (insert hidden X) → IsCut total (insert hidden Y))
    (cut : IsCut total F) (visible : event ≠ hidden) (step : Append residual event (F.erase hidden) Y) :
    ∃ G, G.erase hidden = Y ∧ Append total event F G := by
  have target := (residual_cut_iff inverse distinct ending).mp step.target
  have companion : event ∉ F := by
    intro member
    exact step.fresh (Finset.mem_erase.mpr ⟨visible, member⟩)
  by_cases present : hidden ∈ F
  · have current : insert hidden (F.erase hidden) = F := Finset.insert_erase present
    have lifted := guard step (current.symm ▸ cut)
    have next : insert event F = insert hidden Y := by
      rw [← current, step.added, Finset.insert_comm event hidden]
    exact ⟨insert event F, by rw [next, Finset.erase_insert target.2],
      ⟨cut, next.symm ▸ lifted, companion, rfl⟩⟩
  · exact ⟨Y, Finset.erase_eq_of_notMem target.2, ⟨cut, target.1, companion,
      by simpa [Finset.erase_eq_of_notMem present] using step.added⟩⟩

/-- Preservation along the individual residual extensions suffices. -/
theorem safe_of_edge_guard (inverse : InverseCube A source)
    {total residual : RunClass A source} {hidden : Event}
    (distinct : Distinct total) (ending : Snoc residual hidden total)
    (guard : ∀ ⦃event X Y⦄, Append residual event X Y →
      IsCut total (insert hidden X) → IsCut total (insert hidden Y)) :
    Safe total residual hidden where
  projectCut {_} cut := erase_cut inverse distinct ending cut
  silentAppend {_ _} step := step.erase_silent.symm
  silentUndo {_ _} step := Append.erase_silent step
  projectAppend {_ _ _} visible step := project_append inverse distinct ending visible step
  projectUndo {_ _ _} visible step := project_append inverse distinct ending visible step
  liftUndo {_ _ _} cut _ step := lift_undo inverse distinct ending cut step
  liftAppend {F _ _} cut visible step := by
    obtain ⟨G, projects, actual⟩ := lift_append_of_edge_guard inverse distinct ending guard
      cut visible step
    exact ⟨G, projects, F, G, .refl, actual, .refl⟩

/-- At a cut that already contains the hidden occurrence, safety forces the
target of each residual append to admit that occurrence as well. -/
theorem edge_guard_of_safe (inverse : InverseCube A source)
    {total residual : RunClass A source} {hidden : Event}
    (distinct : Distinct total) (ending : Snoc residual hidden total)
    (safe : Safe total residual hidden) {event : Event} {X Y : Finset Event}
    (step : Append residual event X Y) (present : IsCut total (insert hidden X)) :
    IsCut total (insert hidden Y) := by
  have oldAbsent := ((residual_cut_iff inverse distinct ending).mp step.source).2
  have newAbsent := ((residual_cut_iff inverse distinct ending).mp step.target).2
  have visible : event ≠ hidden := fun equal =>
    newAbsent (by rw [step.added, equal]; exact Finset.mem_insert_self _ _)
  have challenge : Append residual event ((insert hidden X).erase hidden) Y := by
    rw [Finset.erase_insert oldAbsent]
    exact step
  obtain ⟨_, _, path⟩ := safe.liftAppend present visible challenge
  have required := path.required_cut (show hidden ∈ insert hidden X by simp)
  rw [step.added, Finset.insert_comm]
  exact required

/-- Every forward challenge in a safe instance lifts by a single concrete
append of the same occurrence. -/
theorem Safe.lift_append_direct (inverse : InverseCube A source)
    {total residual : RunClass A source} {hidden event : Event} {F Y : Finset Event}
    (distinct : Distinct total) (ending : Snoc residual hidden total)
    (safe : Safe total residual hidden) (cut : IsCut total F) (visible : event ≠ hidden)
    (step : Append residual event (F.erase hidden) Y) :
    ∃ G, G.erase hidden = Y ∧ Append total event F G :=
  lift_append_of_edge_guard inverse distinct ending
    (fun {_ _ _} edge => edge_guard_of_safe inverse distinct ending safe edge) cut visible step

/-- Exact hiding criterion for the concrete class and its actual terminal
residual. Only the inverse cube direction is assumed. -/
theorem safe_iff_upwardClosed (inverse : InverseCube A source)
    {total residual : RunClass A source} {hidden : Event}
    (distinct : Distinct total) (ending : Snoc residual hidden total) :
    Safe total residual hidden ↔ UpwardClosed total residual hidden := by
  constructor
  · intro safe X Y sourceCut targetCut included guarded
    have path := append_path_of_subset inverse (distinct_of_snoc distinct ending)
      sourceCut targetCut included
    clear sourceCut targetCut included
    induction path with
    | refl => exact guarded
    | tail _ step ih =>
      obtain ⟨_, edge⟩ := step
      exact edge_guard_of_safe inverse distinct ending safe edge ih
  · intro upward
    apply safe_of_edge_guard inverse distinct ending
    intro event X Y step guarded
    have included : X ⊆ Y := by
      rw [step.added]
      exact Finset.subset_insert _ _
    exact upward step.source step.target included guarded

/-- Unsafety has exactly the named one-step obstruction shape, with two
witnessed residual cuts and one missing concrete cut. -/
theorem not_safe_iff_obstruction (inverse : InverseCube A source)
    {total residual : RunClass A source} {hidden : Event}
    (distinct : Distinct total) (ending : Snoc residual hidden total) :
    ¬ Safe total residual hidden ↔ ∃ Y event, EdgeObstruction total residual hidden Y event := by
  constructor
  · intro failed
    classical
    by_contra noFailure
    apply failed
    apply safe_of_edge_guard inverse distinct ending
    intro event X Y step afterHidden
    by_contra blocked
    have absent := ((residual_cut_iff inverse distinct ending).mp step.target).2
    have visible : event ≠ hidden := fun equal =>
      absent (by rw [step.added, equal]; exact Finset.mem_insert_self _ _)
    obtain rfl := step.added
    exact noFailure ⟨X, event, visible, step, afterHidden, blocked⟩
  · rintro ⟨Y, event, obstruction⟩
    have omits := ((residual_cut_iff inverse distinct ending).mp obstruction.residualStep.source).2
    exact not_safe_of_obstruction omits obstruction

/-- The least visible cut that admits the hidden occurrence. -/
structure HiddenMinimum (total residual : RunClass A source) (hidden : Event)
    (M : Finset Event) : Prop where
  residualCut : IsCut residual M
  presentCut : IsCut total (insert hidden M)
  least : ∀ ⦃Y⦄, IsCut residual Y → IsCut total (insert hidden Y) → M ⊆ Y

theorem exists_hidden_minimum (inverse : InverseCube A source)
    {total residual : RunClass A source} {hidden : Event}
    (distinct : Distinct total) (ending : Snoc residual hidden total) :
    ∃ M, HiddenMinimum total residual hidden M := by
  have present : hidden ∈ occurrences total := by simp [snoc_occurrences ending]
  obtain ⟨result, minimum⟩ :=
    exists_least_cut inverse distinct (Finset.singleton_subset_iff.mpr present)
  have contains : hidden ∈ result := minimum.contains (Finset.mem_singleton_self hidden)
  refine ⟨result.erase hidden, erase_cut inverse distinct ending minimum.cut, ?_, ?_⟩
  · rw [Finset.insert_erase contains]
    exact minimum.cut
  · intro Y _ cut
    have included := minimum.least cut (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
    intro name member
    obtain ⟨different, inside⟩ := Finset.mem_erase.mp member
    exact (Finset.mem_insert.mp (included inside)).resolve_left different

/-- Safe instances are exactly those in which the least enabling cut
generates the family of residual cuts that admit the occurrence. -/
theorem safe_iff_principal (inverse : InverseCube A source)
    {total residual : RunClass A source} {hidden : Event} {M : Finset Event}
    (distinct : Distinct total) (ending : Snoc residual hidden total)
    (minimum : HiddenMinimum total residual hidden M) :
    Safe total residual hidden ↔
      ∀ ⦃Y⦄, IsCut residual Y → (IsCut total (insert hidden Y) ↔ M ⊆ Y) := by
  rw [safe_iff_upwardClosed inverse distinct ending]
  constructor
  · intro upward Y cut
    exact ⟨minimum.least cut, fun covers =>
      upward minimum.residualCut cut covers minimum.presentCut⟩
  · intro principal X Y before after included guarded
    exact (principal after).mpr (((principal before).mp guarded).trans included)

/-- A residual cut above the minimum with its hidden extension missing is
already a complete obstruction. The named failed step follows from
`not_safe_iff_obstruction`. -/
theorem not_safe_iff_cut_obstruction (inverse : InverseCube A source)
    {total residual : RunClass A source} {hidden : Event} {M : Finset Event}
    (distinct : Distinct total) (ending : Snoc residual hidden total)
    (minimum : HiddenMinimum total residual hidden M) :
    ¬ Safe total residual hidden ↔
      ∃ Y, IsCut residual Y ∧ M ⊆ Y ∧ ¬ IsCut total (insert hidden Y) := by
  rw [safe_iff_principal inverse distinct ending minimum]
  constructor
  · intro failed
    classical
    by_contra noObstruction
    apply failed
    intro Y cut
    refine ⟨minimum.least cut, ?_⟩
    intro included
    by_contra missing
    exact noObstruction ⟨Y, cut, included, missing⟩
  · rintro ⟨Y, cut, included, missing⟩ principal
    exact missing ((principal cut).mpr included)

/-- An observation must factor through the prescribed projection on all
actual concrete cuts. -/
def CompatibleObservations {Observation : Type w}
    (total : RunClass A source) (hidden : Event)
    (concrete residual : Finset Event → Observation) : Prop :=
  ∀ ⦃F⦄, IsCut total F → concrete F = residual (F.erase hidden)

/-- Compatibility is possible exactly when the concrete observation agrees
at the two members of each two-member fiber. The residual readout is the
concrete readout evaluated on the residual cuts themselves. -/
theorem exists_compatible_observations_iff (inverse : InverseCube A source)
    {total residual : RunClass A source} {hidden : Event}
    (distinct : Distinct total) (ending : Snoc residual hidden total)
    {Observation : Type w} (readConcrete : Finset Event → Observation) :
    (∃ readResidual, CompatibleObservations total hidden readConcrete readResidual) ↔
      ∀ ⦃Y⦄, IsCut residual Y → IsCut total (insert hidden Y) →
        readConcrete (insert hidden Y) = readConcrete Y := by
  constructor
  · rintro ⟨readResidual, compatible⟩ Y visible present
    obtain ⟨actual, absent⟩ := (residual_cut_iff inverse distinct ending).mp visible
    have after := compatible present
    have before := compatible actual
    rw [Finset.erase_insert absent] at after
    rw [Finset.erase_eq_of_notMem absent] at before
    exact after.trans before.symm
  · intro agrees
    refine ⟨readConcrete, ?_⟩
    intro F actual
    by_cases present : hidden ∈ F
    · have reconstruct := Finset.insert_erase present
      have projected := erase_cut inverse distinct ending actual
      have equality := agrees projected (reconstruct.symm ▸ actual)
      rw [reconstruct] at equality
      exact equality
    · rw [Finset.erase_eq_of_notMem present]

/-- The original full-cut flag observes whether the final hidden occurrence
has happened, even when all named move lifts are safe. -/
theorem full_flag_incompatible (inverse : InverseCube A source)
    {total residual : RunClass A source} {hidden : Event}
    (distinct : Distinct total) (ending : Snoc residual hidden total) :
    ¬ ∃ readResidual : Finset Event → Prop, CompatibleObservations total hidden
      (fun F => F = occurrences total) readResidual := by
  intro compatible
  have before := (Prefix.refl residual).isCut (distinct_of_snoc distinct ending)
  have after := (Prefix.refl total).isCut distinct
  have fiber := (exists_compatible_observations_iff inverse distinct ending _).mp compatible
    before (snoc_occurrences ending ▸ after)
  rw [← snoc_occurrences ending] at fiber
  have same : occurrences residual = occurrences total := fiber ▸ rfl
  have present : hidden ∈ occurrences total := by simp [snoc_occurrences ending]
  exact snoc_fresh distinct ending (same.symm ▸ present)

theorem observed_safe_iff (inverse : InverseCube A source)
    {total residual : RunClass A source} {hidden : Event}
    (distinct : Distinct total) (ending : Snoc residual hidden total)
    {Observation : Type w} {readConcrete readResidual : Finset Event → Observation} :
    (Safe total residual hidden ∧ CompatibleObservations total hidden readConcrete readResidual) ↔
      (UpwardClosed total residual hidden ∧
        CompatibleObservations total hidden readConcrete readResidual) := by
  rw [safe_iff_upwardClosed inverse distinct ending]

end Minerva.Experiments.RunKoszul.EndingCells.LiveHiding

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.Append.erase_silent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.Append.erase_silent

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.SilentAppends.erase_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.SilentAppends.erase_eq

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.SilentUndos.erase_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.SilentUndos.erase_eq

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.WeakAppend.required_cut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.WeakAppend.required_cut

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.no_weak_append_of_obstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.no_weak_append_of_obstruction

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.not_safe_of_obstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.not_safe_of_obstruction

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.project_append' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.project_append

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.lift_undo_two_or_fewer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.lift_undo_two_or_fewer

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.lift_undo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.lift_undo

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.safe_of_edge_guard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.safe_of_edge_guard

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.edge_guard_of_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.edge_guard_of_safe

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.Safe.lift_append_direct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.Safe.lift_append_direct

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.safe_iff_upwardClosed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.safe_iff_upwardClosed

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.not_safe_iff_obstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.not_safe_iff_obstruction

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.exists_hidden_minimum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.exists_hidden_minimum

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.safe_iff_principal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.safe_iff_principal

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.not_safe_iff_cut_obstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.not_safe_iff_cut_obstruction

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.exists_compatible_observations_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.exists_compatible_observations_iff

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.full_flag_incompatible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.full_flag_incompatible

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.observed_safe_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.observed_safe_iff
