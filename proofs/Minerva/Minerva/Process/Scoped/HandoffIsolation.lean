import Minerva.Process.Scoped.Handoff
import Minerva.Process.Scoped.Interleaving

/-!
# Custody in an evolving private context

An isolated frame cannot know either relay origin, including its payload.
Step decomposition is relational: frame labels may coincide with relay labels.
-/

namespace Minerva.Process.Scoped.Handoff

theorem isolated_step_iff (names : Names) (stage : Stage) {frame : State}
    (isolated : Isolated (state names stage) frame) (action : Action) (next : State) :
    Step ((state names stage).merge frame) action next ↔
      (∃ after, Advance stage action after ∧ next = (state names after).merge frame) ∨
      (∃ after, Step frame action after ∧ next = (state names stage).merge after) := by
  rw [isolated.step_iff]
  constructor
  · rintro (⟨after, stepped, rfl⟩ | other)
    · obtain ⟨afterStage, advance, rfl⟩ := (step_iff names stage action after).mp stepped
      exact Or.inl ⟨afterStage, advance, rfl⟩
    · exact Or.inr other
  · rintro (⟨after, advance, rfl⟩ | other)
    · exact Or.inl ⟨state names after, (step_iff names stage action _).mpr
        ⟨after, advance, rfl⟩, rfl⟩
    · exact Or.inr other

private theorem frame_without_owner (names : Names) (stage : Stage) {frame : State}
    (isolated : Isolated (state names stage) frame) :
    (frame.active.map Closure.offer).filter (fun offer => carrying names.owner offer = true) = 0 := by
  apply Multiset.filter_eq_nil.mpr
  intro offer member carries
  obtain ⟨closure, closureMember, rfl⟩ := Multiset.mem_map.mp member
  cases closure with
  | silent => simp [Closure.offer, carrying] at carries
  | input => simp [Closure.offer, carrying] at carries
  | output id subject payload body env =>
      have same : env payload = names.owner := by
        simpa [Closure.offer, carrying] using carries
      have inFrame : names.owner ∈ frame.originInventory :=
        Multiset.mem_add.mpr (Or.inl (same ▸ isolated.right_known _ closureMember payload))
      have inRelay : names.owner ∈ (state names stage).originInventory := by
        apply Multiset.mem_add.mpr
        exact Or.inl (by simp [allocation_history])
      exact Multiset.disjoint_left.mp isolated.origins inRelay inFrame

theorem isolated_unique_owner_offer (names : Names) (stage : Stage) {frame : State}
    (isolated : Isolated (state names stage) frame) :
    (((state names stage).merge frame).active.map Closure.offer).filter
        (fun offer => carrying names.owner offer = true) = {ownerOffer names stage} := by
  change (((state names stage).active + frame.active).map Closure.offer).filter _ = _
  rw [Multiset.map_add, Multiset.filter_add, unique_owner_offer,
    frame_without_owner names stage isolated, add_zero]

theorem isolated_path_partition (names : Names) {stage : Stage} {frame next : State}
    {word : List Action} (isolated : Isolated (state names stage) frame)
    (path : system.Path word ((state names stage).merge frame) next) :
    ∃ after afterFrame events, events.map Interleaving.action = word ∧
      Interleaving.system.Path events (state names stage, frame) (state names after, afterFrame) ∧
      Isolated (state names after) afterFrame ∧
      next = (state names after).merge afterFrame ∧
      (next.active.map Closure.offer).filter (fun offer => carrying names.owner offer = true) =
        {ownerOffer names after} := by
  obtain ⟨afterLeft, afterFrame, events, erased, projected, separate, represented⟩ :=
    isolated.path_interleaving path
  obtain ⟨after, rfl⟩ := path_state names (Interleaving.path_components projected).1
  refine ⟨after, afterFrame, events, erased, projected, separate, represented, ?_⟩
  rw [represented]
  exact isolated_unique_owner_offer names after separate

theorem isolated_path_invariant (names : Names) {stage : Stage} {frame next : State}
    {word : List Action} (isolated : Isolated (state names stage) frame)
    (path : system.Path word ((state names stage).merge frame) next) :
    ∃ after afterFrame,
      independent.Path word (state names stage, frame) (state names after, afterFrame) ∧
      system.Reach frame afterFrame ∧ Isolated (state names after) afterFrame ∧
      next = (state names after).merge afterFrame ∧
      (next.active.map Closure.offer).filter (fun offer => carrying names.owner offer = true) =
        {ownerOffer names after} := by
  obtain ⟨after, afterFrame, events, rfl, projected, separate, represented, unique⟩ :=
    isolated_path_partition names isolated path
  exact ⟨after, afterFrame, Interleaving.path_forget projected,
    system.reach_iff_path.mpr ⟨_, (Interleaving.path_components projected).2⟩,
    separate, represented, unique⟩

end Minerva.Process.Scoped.Handoff

/-- info: 'Minerva.Process.Scoped.Handoff.isolated_step_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Handoff.isolated_step_iff

/-- info: 'Minerva.Process.Scoped.Handoff.isolated_unique_owner_offer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Handoff.isolated_unique_owner_offer

/-- info: 'Minerva.Process.Scoped.Handoff.isolated_path_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Handoff.isolated_path_invariant

/-- info: 'Minerva.Process.Scoped.Handoff.isolated_path_partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Handoff.isolated_path_partition
