import MinervaOrder.IntuitionisticTerminalCompletion
import MinervaOrder.IntuitionisticExamples
import MinervaOrder.IntuitionisticCompletionExamples

namespace MinervaOrder.Intuitionistic.TerminalExamples

open Finite

private def cycle : Frame 2 where
  access _ _ := true
  refl _ := rfl
  trans _ _ := rfl

private def cycleModel (value : Bool) : Finite.Model cycle Unit where
  value _ _ := value
  persistent _ {_ _} _ before := before

theorem cyclic_worlds_remain_distinct :
    (⟨0⟩ : World cycle) ≠ ⟨1⟩ ∧ Terminal (⟨0⟩ : World cycle) ∧ Terminal (⟨1⟩ : World cycle) := by
  refine ⟨?_, fun _ _ => rfl, fun _ _ => rfl⟩
  intro same
  have indices := congrArg World.index same
  exact (by decide : (0 : Fin 2) ≠ 1) indices

theorem cyclic_classical_evaluation (value : Bool) (φ : Formula Unit) :
    (cycleModel value).evaluate φ 0 = φ.classicalValue (fun _ => value) ∧
      (cycleModel value).evaluate φ 1 = φ.classicalValue (fun _ => value) :=
  ⟨(cycleModel value).evaluate_terminal 0 cyclic_worlds_remain_distinct.2.1 φ,
    (cycleModel value).evaluate_terminal 1 cyclic_worlds_remain_distinct.2.2 φ⟩

theorem fixed_false_atom_is_classically_negated :
    (cycleModel false).evaluate (.atom ()) 0 = false ∧
      (cycleModel false).evaluate (Formula.atom ()).neg 0 = true := by decide

theorem incompatible_profile_cannot_override_fixed_atom :
    ¬∃ values : Unit → Bool,
      (∀ atom, (cycleModel false).semantic.Forces ⟨0⟩ (.atom atom) ↔ values atom = true) ∧
      (Formula.atom ()).classicalValue values = true := by
  rintro ⟨values, atoms, present⟩
  have forced := (atoms ()).mpr present
  exact Bool.false_ne_true forced

theorem terminal_nested_double_negation_elimination (value : Bool) :
    (cycleModel value).evaluate (.imp (Formula.atom ()).neg.neg (.atom ())) 0 = true := by
  rw [(cyclic_classical_evaluation value _).1]
  cases value <;> rfl

theorem future_growth_prevents_terminal_classification :
    ¬Terminal false ∧ Terminal true ∧
      ¬Examples.delayed.Forces false (.or Examples.p Examples.p.neg) ∧
      (Formula.or Examples.p Examples.p.neg).classicalValue (fun _ => false) = true := by
  refine ⟨?_, ?_, Examples.excluded_middle_fails, rfl⟩
  · intro terminal
    exact (by decide : ¬true ≤ false) (terminal true (by decide))
  · intro future _
    cases future <;> decide

theorem terminal_future_witnesses_failed_negation :
    ∃ future : Bool, false ≤ future ∧ Terminal future ∧ Examples.delayed.Forces future Examples.p :=
  (Examples.delayed.not_forces_neg_iff_terminal false Examples.p).mp (Examples.no_negation false)

theorem empty_world_type_has_no_terminal_witness : ¬∃ world : Fin 0, Terminal world := by
  rintro ⟨world, _⟩
  exact Fin.elim0 world

theorem infinite_chain_has_no_terminal_witness : ¬∃ world : ℕ, Terminal world := by
  rintro ⟨world, terminal⟩
  exact Nat.not_succ_le_self world (terminal (world + 1) (Nat.le_succ world))

theorem primitive_top_remains_true (value : Unit → Bool) :
    (Formula.top : Formula Unit).classicalValue value = true := Formula.classicalValue_top value

private def sealedCycle (value : Bool) : Exploration Bool Unit where
  system := Examples.cycle
  model := SpineFrame.model Examples.cycle (fun _ _ => value = true) (fun _ _ _ _ present => present)
  closed _ := True

private theorem observed_cycle_terminal (world : Bool) :
    Terminal (⟨world⟩ : SpineFrame.World Examples.cycle) := by
  intro ⟨future⟩ _
  cases world <;> cases future <;>
    first | exact Relation.ReflTransGen.refl | exact Spine.LTS.Reach.single (a := ()) rfl

theorem sealed_cycle_stays_terminal (value : Bool) (C : Completion (sealedCycle value)) (world : Bool) :
    Terminal (⟨C.embed world⟩ : SpineFrame.World C.system) :=
  C.terminal_of_closed_cone world (observed_cycle_terminal world) (fun _ _ => trivial)

theorem sealed_cycle_preserves_classical_forcing (value : Bool)
    (C : Completion (sealedCycle value)) (world : Bool) (φ : Formula Unit) :
    C.Forces world φ ↔ φ.classicalValue (fun _ => value) = true :=
  C.forces_iff_classical_of_closed_terminal world (observed_cycle_terminal world)
    (fun _ _ => trivial) (fun _ => value) (fun _ => Iff.rfl) φ

theorem delayed_completion_has_classical_terminal_witness :
    ∃ (C : Completion CompletionExamples.partialChain) (finite : Fintype C.World),
      @Fintype.card C.World finite ≤ Completion.Filtration.bound (Known := Fin 2) CompletionExamples.p ∧
      ∃ (future : SpineFrame.World C.system) (values : Unit → Bool),
        (⟨C.embed 0⟩ : SpineFrame.World C.system) ≤ future ∧ Terminal future ∧
        (∀ atom, C.model.Forces future (.atom atom) ↔ values atom = true) ∧
        CompletionExamples.p.classicalValue values = true := by
  apply (Completion.Filtration.not_negation_iff_terminal_classical 0 CompletionExamples.p).mp
  exact fun universal => CompletionExamples.closed_root_disagrees_on_negation.2.2
    (universal CompletionExamples.extended)

end MinervaOrder.Intuitionistic.TerminalExamples

/-- info: 'MinervaOrder.Intuitionistic.TerminalExamples.cyclic_worlds_remain_distinct' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.TerminalExamples.cyclic_worlds_remain_distinct

/-- info: 'MinervaOrder.Intuitionistic.TerminalExamples.cyclic_classical_evaluation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.TerminalExamples.cyclic_classical_evaluation

/-- info: 'MinervaOrder.Intuitionistic.TerminalExamples.fixed_false_atom_is_classically_negated' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.TerminalExamples.fixed_false_atom_is_classically_negated

/-- info: 'MinervaOrder.Intuitionistic.TerminalExamples.incompatible_profile_cannot_override_fixed_atom' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.TerminalExamples.incompatible_profile_cannot_override_fixed_atom

/-- info: 'MinervaOrder.Intuitionistic.TerminalExamples.terminal_nested_double_negation_elimination' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.TerminalExamples.terminal_nested_double_negation_elimination

/-- info: 'MinervaOrder.Intuitionistic.TerminalExamples.future_growth_prevents_terminal_classification' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.TerminalExamples.future_growth_prevents_terminal_classification

/-- info: 'MinervaOrder.Intuitionistic.TerminalExamples.terminal_future_witnesses_failed_negation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.TerminalExamples.terminal_future_witnesses_failed_negation

/-- info: 'MinervaOrder.Intuitionistic.TerminalExamples.empty_world_type_has_no_terminal_witness' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.TerminalExamples.empty_world_type_has_no_terminal_witness

/-- info: 'MinervaOrder.Intuitionistic.TerminalExamples.infinite_chain_has_no_terminal_witness' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.TerminalExamples.infinite_chain_has_no_terminal_witness

/-- info: 'MinervaOrder.Intuitionistic.TerminalExamples.primitive_top_remains_true' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.TerminalExamples.primitive_top_remains_true

/-- info: 'MinervaOrder.Intuitionistic.TerminalExamples.sealed_cycle_stays_terminal' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.TerminalExamples.sealed_cycle_stays_terminal

/-- info: 'MinervaOrder.Intuitionistic.TerminalExamples.sealed_cycle_preserves_classical_forcing' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.TerminalExamples.sealed_cycle_preserves_classical_forcing

/-- info: 'MinervaOrder.Intuitionistic.TerminalExamples.delayed_completion_has_classical_terminal_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.TerminalExamples.delayed_completion_has_classical_terminal_witness
