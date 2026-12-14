import MinervaOrder.IntuitionisticFrontier
import MinervaOrder.IntuitionisticCompletionExamples

namespace MinervaOrder.Intuitionistic.FrontierExamples

open CompletionExamples

private def isolated {Atom : Type} (facts : Atom → Bool) (closed : Bool) : Exploration Unit Atom where
  system := ⟨fun _ _ _ => False⟩
  model := SpineFrame.model ⟨fun _ _ _ => False⟩ (fun atom _ => facts atom = true)
    (fun _ _ _ _ present => present)
  closed _ := closed = true

private theorem isolated_terminal {Atom : Type} (facts : Atom → Bool) (closed : Bool) :
    Terminal (⟨()⟩ : SpineFrame.World (isolated facts closed).system) := by
  intro ⟨()⟩ _
  exact Relation.ReflTransGen.refl

theorem pending_terminal_needs_no_added_observed_path :
    (isolated (fun _ : Unit => false) false).FrontierProfile () (fun _ => false) := by
  exact (isolated (fun _ : Unit => false) false).minimal.frontier_of_terminal () ⟨()⟩
    Relation.ReflTransGen.refl (isolated_terminal (fun _ : Unit => false) false)
    (fun _ => false) (fun _ => Iff.rfl)

theorem closed_root_reaches_compatible_pending_profile :
    partialChain.closed 0 ∧ partialChain.FrontierProfile 0 (fun _ => true) := by
  refine ⟨rfl, Or.inl ⟨1, Spine.LTS.Reach.single (a := ()) rfl, ?_, fun _ _ => rfl⟩⟩
  exact Nat.one_ne_zero

theorem delayed_negation_has_three_world_countercompletion :
    ∃ (C : Completion partialChain) (finite : Fintype C.World),
      @Fintype.card C.World finite ≤ 3 ∧ ¬C.Forces 0 p.neg := by
  have witness : partialChain.ClassicalWitness 0 p :=
    ⟨fun _ => true, closed_root_reaches_compatible_pending_profile.2, rfl⟩
  simpa using witness.countercompletion

theorem fixed_nonforcing_does_not_imply_universal_negation :
    partialChain.NotForces 0 p ∧ ¬partialChain.Forces 0 p.neg := by
  refine ⟨fun C forced => ?_, ?_⟩
  · have impossible : 2 ≤ (0 : Fin 2).val := (C.atoms 0 ()).mp forced
    omega
  · apply (Exploration.not_negation_iff_classical_witness 0 p).mpr
    exact ⟨fun _ => true, closed_root_reaches_compatible_pending_profile.2, rfl⟩

theorem contradiction_is_universally_negated (P : Exploration Unit Unit) :
    P.Forces () (Formula.and p p.neg).neg := by
  apply (Exploration.negation_iff_frontier_false () _).mpr
  intro values _profile
  cases valuation : values () <;> simp [p, Formula.neg, Formula.classicalValue, valuation]

theorem unused_true_atom_constrains_sink :
    ¬Completion.Sink.Compatible (isolated (fun atom : Bool => atom) false) () (fun _ => false) := by
  intro compatible
  exact Bool.false_ne_true (compatible true rfl)

theorem sealed_profile_preserves_false_atoms :
    (isolated (fun _ : Unit => false) true).FrontierProfile () (fun _ => false) ∧
      ¬(isolated (fun _ : Unit => false) true).FrontierProfile () (fun _ => true) := by
  constructor
  · exact Or.inr ⟨(), Relation.ReflTransGen.refl, isolated_terminal _ true,
      fun _ _ => rfl, fun _ => Iff.rfl⟩
  · rintro (⟨_world, _reachable, pending, _compatible⟩ | ⟨_world, _reachable, _terminal, _closed, atoms⟩)
    · exact pending rfl
    · exact Bool.false_ne_true ((atoms ()).mpr rfl)

theorem closed_empty_row_keeps_reflexivity_separate :
    ¬(isolated (fun _ : Unit => false) true).system.step () () () ∧
      (isolated (fun _ : Unit => false) true).system.Reach () () ∧
      (isolated (fun _ : Unit => false) true).ClassicalWitness () p.neg :=
  ⟨id, Relation.ReflTransGen.refl, fun _ => false, sealed_profile_preserves_false_atoms.1, rfl⟩

theorem empty_vocabulary_top_still_has_a_sink :
    (isolated (fun atom : Empty => nomatch atom) false).ClassicalWitness () Formula.top :=
  ⟨(fun atom => nomatch atom),
    Or.inl ⟨(), Relation.ReflTransGen.refl, Bool.false_ne_true, (fun atom => nomatch atom)⟩, rfl⟩

private def pendingCycle : Exploration Bool Unit := { cycle with closed := fun _ => False }

private def cycleSink : Completion pendingCycle :=
  Completion.Sink.completion pendingCycle false id (fun _ => true) (fun _ _ => rfl)

theorem cyclic_known_identities_survive_sink_extension :
    cycleSink.embed false ≠ cycleSink.embed true ∧
      cycleSink.system.Reach (cycleSink.embed false) (cycleSink.embed true) ∧
      cycleSink.system.Reach (cycleSink.embed true) (cycleSink.embed false) :=
  ⟨fun same => Bool.false_ne_true (cycleSink.embed.injective same),
    cycleSink.reach (Spine.LTS.Reach.single (a := ()) rfl),
    cycleSink.reach (Spine.LTS.Reach.single (a := ()) rfl)⟩

private def openPoint := isolated (fun _ : Unit => false) false

private def growing := Completion.Sink.completion openPoint () Bool.false_ne_true
  (fun _ => true) (fun _ present => False.elim (Bool.false_ne_true present))

theorem sink_does_not_preserve_root_excluded_middle :
    openPoint.minimal.Forces () (.or p p.neg) ∧
      ¬growing.Forces () (.or p p.neg) ∧ growing.model.Forces ⟨none⟩ (.or p p.neg) := by
  refine ⟨Or.inr (fun _ _ impossible => Bool.false_ne_true impossible), ?_, ?_⟩
  · rintro (present | negation)
    · exact Bool.false_ne_true present
    · exact negation ⟨none⟩ (Spine.LTS.Reach.single (a := ()) rfl) rfl
  · exact Or.inl rfl

private def twoPoints : Exploration Bool Unit where
  system := ⟨fun _ _ _ => False⟩
  model := ⟨fun _ => ⊥⟩
  closed _ := False

private def knownEdge : Completion twoPoints where
  World := Bool
  system := ⟨fun w _ z => w = false ∧ z = true⟩
  model := ⟨fun _ => ⊥⟩
  embed := Function.Embedding.refl _
  steps := False.elim
  atoms _ _ := Iff.rfl
  closed _ := False.elim

theorem added_edge_can_target_an_existing_identity :
    ∃ source next, twoPoints.system.Reach false source ∧
      knownEdge.system.step (knownEdge.embed source) () next ∧
      (¬∃ knownNext, twoPoints.system.step source () knownNext ∧ knownEdge.embed knownNext = next) ∧
      knownEdge.system.Reach next (knownEdge.embed true) := by
  rcases knownEdge.reach_recorded_or_added false
    (Spine.LTS.Reach.single (a := ()) ⟨rfl, rfl⟩) with
      ⟨known, recorded, same⟩ | added
  · have identity : known = false := by
      induction recorded with
      | refl => rfl
      | tail _ move _ => exact False.elim move.choose_spec
    exact False.elim (Bool.false_ne_true (identity ▸ same))
  · exact added

end MinervaOrder.Intuitionistic.FrontierExamples

/-- info: 'MinervaOrder.Intuitionistic.FrontierExamples.pending_terminal_needs_no_added_observed_path' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.FrontierExamples.pending_terminal_needs_no_added_observed_path

/-- info: 'MinervaOrder.Intuitionistic.FrontierExamples.closed_root_reaches_compatible_pending_profile' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.FrontierExamples.closed_root_reaches_compatible_pending_profile

/-- info: 'MinervaOrder.Intuitionistic.FrontierExamples.delayed_negation_has_three_world_countercompletion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.FrontierExamples.delayed_negation_has_three_world_countercompletion

/-- info: 'MinervaOrder.Intuitionistic.FrontierExamples.fixed_nonforcing_does_not_imply_universal_negation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.FrontierExamples.fixed_nonforcing_does_not_imply_universal_negation

/-- info: 'MinervaOrder.Intuitionistic.FrontierExamples.contradiction_is_universally_negated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.FrontierExamples.contradiction_is_universally_negated

/-- info: 'MinervaOrder.Intuitionistic.FrontierExamples.unused_true_atom_constrains_sink' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.FrontierExamples.unused_true_atom_constrains_sink

/-- info: 'MinervaOrder.Intuitionistic.FrontierExamples.sealed_profile_preserves_false_atoms' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.FrontierExamples.sealed_profile_preserves_false_atoms

/-- info: 'MinervaOrder.Intuitionistic.FrontierExamples.closed_empty_row_keeps_reflexivity_separate' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.FrontierExamples.closed_empty_row_keeps_reflexivity_separate

/-- info: 'MinervaOrder.Intuitionistic.FrontierExamples.empty_vocabulary_top_still_has_a_sink' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.FrontierExamples.empty_vocabulary_top_still_has_a_sink

/-- info: 'MinervaOrder.Intuitionistic.FrontierExamples.cyclic_known_identities_survive_sink_extension' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.FrontierExamples.cyclic_known_identities_survive_sink_extension

/-- info: 'MinervaOrder.Intuitionistic.FrontierExamples.sink_does_not_preserve_root_excluded_middle' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.FrontierExamples.sink_does_not_preserve_root_excluded_middle

/-- info: 'MinervaOrder.Intuitionistic.FrontierExamples.added_edge_can_target_an_existing_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.FrontierExamples.added_edge_can_target_an_existing_identity
