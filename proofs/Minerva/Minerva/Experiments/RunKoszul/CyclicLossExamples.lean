import Minerva.Experiments.RunKoszul.CyclicLoss

/-!
# A completion observer of the zero translation

The hidden name acts by zero on the six-state action. Erasure preserves all
named moves and the final state. The original completion flag still
distinguishes the two actual cuts over the final residual cut.
-/

namespace Minerva.Experiments.RunKoszul.CyclicLossExamples

open EndingCells EndingCells.LiveHiding

private def weight (event : Fin 2) : ZMod 6 :=
  if event = 0 then 1 else 0

def automaton : Automaton (ZMod 6) (Fin 2) where
  step state event := some (state + weight event)
  declared _ a b := a ≠ b
  symmetric different := different.symm
  irreflexive _ _ different := different rfl
  square := by
    intro state a b _
    refine ⟨state + weight a + weight b, rfl, ?_⟩
    change some (state + weight b + weight a) = some (state + weight a + weight b)
    rw [add_assoc, add_comm (weight b) (weight a), ← add_assoc]

instance declarationDecision (state : ZMod 6) (a b : Fin 2) :
    Decidable (automaton.declared state a b) :=
  inferInstanceAs (Decidable (a ≠ b))

private theorem translation : ActsByTranslations automaton weight := fun _ _ => rfl

private theorem admitted_at (state : ZMod 6) : InverseCubeAt automaton state := by
  intro a b c upper
  obtain ⟨outer, ⟨_, _, right⟩, ⟨_, _, left⟩⟩ := upper
  exact ⟨left, right, state + weight b, rfl, outer⟩

theorem inverse : InverseCube automaton 0 := fun witness => admitted_at witness.target

private def run (word : List (Fin 2)) : Run automaton 0 :=
  ⟨word, (word.map weight).sum, by
    simpa only [zero_add] using execute_of_translations translation 0 word⟩

theorem all_states_reachable (state : ZMod 6) :
    ∃ witness : Run automaton 0, witness.target = state := by
  refine ⟨run (List.replicate state.val 0), ?_⟩
  simp [run, weight, List.map_replicate, List.sum_replicate, nsmul_eq_mul]

def total : RunClass automaton 0 := RunClass.ofRun (run [0, 1])
def residual : RunClass automaton 0 := RunClass.ofRun (run [0])

theorem terminal : Snoc residual 1 total := Snoc.of_word (run [0]) (run [0, 1]) rfl

theorem distinct : Distinct total := distinct_of_word (run := run [0, 1]) (by decide)

theorem residual_occurrences : occurrences residual = {0} := by
  rw [residual, occurrences_ofRun]
  rfl

theorem total_occurrences : occurrences total = {0, 1} := by
  rw [total, occurrences_ofRun]
  rfl

theorem empty_prefix : Prefix residual (RunClass.ofRun (Run.empty automaton 0)) :=
  ⟨run [0], Run.empty automaton 0, [0], rfl, rfl, rfl⟩

private theorem hidden_zero : weight 1 = 0 := by decide

/-- Even agreement of the completed endpoints and all named moves does
not give compatibility of the original completion flag. -/
theorem identity_safe_and_completion_observed :
    Safe total residual 1 ∧ total.target = residual.target ∧
      ¬ ∃ readResidual : Finset (Fin 2) → Prop,
        CompatibleObservations total 1 (fun cut => cut = occurrences total) readResidual := by
  refine ⟨safe_of_zero_translation translation inverse distinct terminal hidden_zero, ?_, ?_⟩
  · simpa only [hidden_zero, add_zero] using target_eq_add_of_snoc translation terminal
  · exact full_flag_incompatible inverse distinct terminal

end Minerva.Experiments.RunKoszul.CyclicLossExamples

/-- info: 'Minerva.Experiments.RunKoszul.CyclicLossExamples.inverse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.CyclicLossExamples.inverse

/-- info: 'Minerva.Experiments.RunKoszul.CyclicLossExamples.terminal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.CyclicLossExamples.terminal

/-- info: 'Minerva.Experiments.RunKoszul.CyclicLossExamples.distinct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.CyclicLossExamples.distinct

/--
info: 'Minerva.Experiments.RunKoszul.CyclicLossExamples.residual_occurrences' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.CyclicLossExamples.residual_occurrences

/--
info: 'Minerva.Experiments.RunKoszul.CyclicLossExamples.total_occurrences' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.CyclicLossExamples.total_occurrences

/-- info: 'Minerva.Experiments.RunKoszul.CyclicLossExamples.empty_prefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.CyclicLossExamples.empty_prefix

/--
info: 'Minerva.Experiments.RunKoszul.CyclicLossExamples.all_states_reachable' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.CyclicLossExamples.all_states_reachable

/--
info: 'Minerva.Experiments.RunKoszul.CyclicLossExamples.identity_safe_and_completion_observed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.CyclicLossExamples.identity_safe_and_completion_observed
