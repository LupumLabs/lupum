import MinervaOrder.IntuitionisticSink

/-! Universal negation is determined by compatible pending profiles and sealed terminal cones. -/

namespace MinervaOrder.Intuitionistic

universe u v

namespace Exploration

variable {Known : Type u} {Atom : Type v}

def FrontierProfile (P : Exploration Known Atom) (root : Known) (values : Atom → Bool) : Prop :=
  (∃ source, P.system.Reach root source ∧ ¬P.closed source ∧
    Completion.Sink.Compatible P source values) ∨
  (∃ world, P.system.Reach root world ∧ Terminal (⟨world⟩ : SpineFrame.World P.system) ∧
    P.ClosedCone world ∧ ∀ atom, P.model.Forces ⟨world⟩ (.atom atom) ↔ values atom = true)

def ClassicalWitness (P : Exploration Known Atom) (root : Known) (φ : Formula Atom) : Prop :=
  ∃ values, P.FrontierProfile root values ∧ φ.classicalValue values = true

end Exploration

namespace Completion

variable {Known : Type u} {Atom : Type v} {P : Exploration Known Atom}

/-- The prefix preceding the first added edge contains only recorded steps. -/
theorem reach_recorded_or_added (C : Completion P) (root : Known) {future : C.World}
    (reachable : C.system.Reach (C.embed root) future) :
    (∃ known, P.system.Reach root known ∧ C.embed known = future) ∨
    ∃ source next, P.system.Reach root source ∧ C.system.step (C.embed source) () next ∧
      (¬∃ knownNext, P.system.step source () knownNext ∧ C.embed knownNext = next) ∧
      C.system.Reach next future := by
  classical
  induction reachable with
  | refl => exact Or.inl ⟨root, Relation.ReflTransGen.refl, rfl⟩
  | @tail previous next _ move ih =>
    obtain ⟨label, step⟩ := move
    cases label
    rcases ih with ⟨known, recorded, rfl⟩ | ⟨source, first, recorded, added, unmatched, path⟩
    · by_cases matched : ∃ knownNext, P.system.step known () knownNext ∧ C.embed knownNext = next
      · obtain ⟨knownNext, edge, rfl⟩ := matched
        exact Or.inl ⟨knownNext, Spine.LTS.Reach.tail recorded edge, rfl⟩
      · exact Or.inr ⟨known, next, recorded, step, matched, Relation.ReflTransGen.refl⟩
    · exact Or.inr ⟨source, first, recorded, added, unmatched, Spine.LTS.Reach.tail path step⟩

theorem reach_recorded_or_pending (C : Completion P) (root : Known) {future : C.World}
    (reachable : C.system.Reach (C.embed root) future) :
    (∃ known, P.system.Reach root known ∧ C.embed known = future) ∨
    ∃ source, P.system.Reach root source ∧ ¬P.closed source ∧
      C.system.Reach (C.embed source) future := by
  rcases C.reach_recorded_or_added root reachable with recorded |
    ⟨source, next, recorded, added, unmatched, suffix⟩
  · exact Or.inl recorded
  · exact Or.inr ⟨source, recorded, fun closed => unmatched (C.closed source closed next added),
      Spine.LTS.Reach.head added suffix⟩

theorem frontier_of_terminal [Finite Known] (C : Completion P) (root : Known)
    (future : SpineFrame.World C.system) (reachable : (⟨C.embed root⟩ : SpineFrame.World C.system) ≤ future)
    (terminal : Terminal future) (values : Atom → Bool)
    (atoms : ∀ atom, C.model.Forces future (.atom atom) ↔ values atom = true) :
    P.FrontierProfile root values := by
  classical
  letI : Finite (SpineFrame.World P.system) :=
    Finite.of_injective SpineFrame.World.state (fun ⟨_⟩ ⟨_⟩ same => by cases same; rfl)
  rcases C.reach_recorded_or_pending root reachable with
    ⟨known, recorded, same⟩ | ⟨source, recorded, pending, path⟩
  · obtain ⟨⟨last⟩, extension, lastTerminal⟩ :=
      exists_terminal_future (⟨known⟩ : SpineFrame.World P.system)
    have onward : future ≤ (⟨C.embed last⟩ : SpineFrame.World C.system) := by
      change C.system.Reach future.state (C.embed last)
      rw [← same]
      exact C.reach extension
    by_cases closed : P.ClosedCone last
    · exact Or.inr ⟨last, recorded.trans extension, lastTerminal, closed, fun atom =>
        (C.atoms last atom).symm.trans
          ((C.model.forces_iff_of_mutual (.atom atom) (terminal _ onward) onward).trans (atoms atom))⟩
    · simp only [Exploration.ClosedCone, not_forall] at closed
      obtain ⟨source, path, pending⟩ := closed
      have toSource : future ≤ (⟨C.embed source⟩ : SpineFrame.World C.system) :=
        onward.trans (C.reach path)
      exact Or.inl ⟨source, recorded.trans (extension.trans path), pending, fun atom present =>
        (atoms atom).mp (C.model.forces_mono (.atom atom) (terminal _ toSource)
          ((C.atoms source atom).mpr present))⟩
  · exact Or.inl ⟨source, recorded, pending, fun atom present =>
      (atoms atom).mp (C.model.forces_mono (.atom atom) path ((C.atoms source atom).mpr present))⟩

end Completion

namespace Exploration

variable {Known : Type u} {Atom : Type v} {P : Exploration Known Atom}

theorem ClassicalWitness.countercompletion [Fintype Known] {root : Known} {φ : Formula Atom}
    (witness : P.ClassicalWitness root φ) :
    ∃ (C : Completion P) (finite : Fintype C.World),
      @Fintype.card C.World finite ≤ Fintype.card Known + 1 ∧ ¬C.Forces root φ.neg := by
  obtain ⟨values, profile, satisfied⟩ := witness
  rcases profile with ⟨source, reachable, pending, compatible⟩ |
    ⟨world, reachable, terminal, _closed, atoms⟩
  · refine ⟨Completion.Sink.completion P source pending values compatible,
      Completion.Sink.finite P source pending values compatible, ?_, ?_⟩
    · exact le_of_eq (Completion.Sink.cardinal P source pending values compatible)
    · exact Completion.Sink.refutes_negation P source root reachable pending values compatible φ satisfied
  · refine ⟨P.minimal, inferInstanceAs (Fintype Known), Nat.le_succ _, ?_⟩
    intro negation
    exact negation ⟨world⟩ reachable
      ((P.model.forces_iff_classical ⟨world⟩ terminal values atoms φ).mpr satisfied)

theorem not_negation_iff_classical_witness [Fintype Known] [Fintype Atom] [DecidableEq Atom]
    (root : Known) (φ : Formula Atom) : ¬P.Forces root φ.neg ↔ P.ClassicalWitness root φ := by
  constructor
  · intro failure
    obtain ⟨C, _finite, _bounded, future, values, reachable, terminal, atoms, satisfied⟩ :=
      (Completion.Filtration.not_negation_iff_terminal_classical root φ).mp failure
    exact ⟨values, C.frontier_of_terminal root future reachable terminal values atoms, satisfied⟩
  · intro witness universal
    obtain ⟨C, _finite, _bounded, failure⟩ := witness.countercompletion
    exact failure (universal C)

theorem negation_iff_frontier_false [Fintype Known] [Fintype Atom] [DecidableEq Atom]
    (root : Known) (φ : Formula Atom) :
    P.Forces root φ.neg ↔ ∀ values, P.FrontierProfile root values → φ.classicalValue values = false := by
  classical
  have characterization := not_negation_iff_classical_witness (P := P) root φ
  constructor
  · intro universal values profile
    apply Bool.eq_false_iff.mpr
    intro satisfied
    exact characterization.mpr ⟨values, profile, satisfied⟩ universal
  · intro absent
    by_contra failure
    obtain ⟨values, profile, satisfied⟩ := characterization.mp failure
    exact Bool.false_ne_true ((absent values profile).symm.trans satisfied)

theorem not_negation_iff_small_countercompletion [Fintype Known] [Fintype Atom] [DecidableEq Atom]
    (root : Known) (φ : Formula Atom) :
    ¬P.Forces root φ.neg ↔ ∃ (C : Completion P) (finite : Fintype C.World),
      @Fintype.card C.World finite ≤ Fintype.card Known + 1 ∧ ¬C.Forces root φ.neg := by
  constructor
  · intro failure
    exact ((not_negation_iff_classical_witness root φ).mp failure).countercompletion
  · rintro ⟨C, _finite, _bounded, failure⟩ universal
    exact failure (universal C)

end Exploration

end MinervaOrder.Intuitionistic

/-- info: 'MinervaOrder.Intuitionistic.Exploration.FrontierProfile' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Exploration.FrontierProfile

/-- info: 'MinervaOrder.Intuitionistic.Exploration.ClassicalWitness' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Exploration.ClassicalWitness

/-- info: 'MinervaOrder.Intuitionistic.Completion.reach_recorded_or_added' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Completion.reach_recorded_or_added

/-- info: 'MinervaOrder.Intuitionistic.Completion.reach_recorded_or_pending' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Completion.reach_recorded_or_pending

/-- info: 'MinervaOrder.Intuitionistic.Completion.frontier_of_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Completion.frontier_of_terminal

/-- info: 'MinervaOrder.Intuitionistic.Exploration.ClassicalWitness.countercompletion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Exploration.ClassicalWitness.countercompletion

/-- info: 'MinervaOrder.Intuitionistic.Exploration.not_negation_iff_classical_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Exploration.not_negation_iff_classical_witness

/-- info: 'MinervaOrder.Intuitionistic.Exploration.negation_iff_frontier_false' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Exploration.negation_iff_frontier_false

/-- info: 'MinervaOrder.Intuitionistic.Exploration.not_negation_iff_small_countercompletion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Exploration.not_negation_iff_small_countercompletion
