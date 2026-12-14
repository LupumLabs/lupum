import Minerva.Experiments.RunKoszul.MinimalLossExamples
import Minerva.Experiments.RunKoszul.PairFaceEnvelope
import Minerva.Experiments.RunKoszul.PrefixReachabilityTargets
import Mathlib.Tactic.FinCases

/-!
# Four generators for a prescribed unit-shift loss

Shift the states of the seven-occurrence marker example by two. The fixed
pair consists of the last visible unit and the marker. Checked swap traces
witness every subset of the four other units as a feasible context.
-/

namespace Minerva.Experiments.RunKoszul.PrescribedUnitLossExamples

open EndingCells EndingCells.LiveHiding EndingCells.PrefixReachability
open MinimalLossExamples (marker weight)
open scoped BigOperators

abbrev State := MinimalLossExamples.State
abbrev Event := MinimalLossExamples.Event

abbrev hidden : Event := MinimalLossExamples.hidden

def pairUnit : Event := 4

/-- The marker example read from source two, with the same translations. -/
def automaton : Automaton State Event where
  step := MinimalLossExamples.automaton.step
  declared state a b := MinimalLossExamples.automaton.declared (state - 2) a b
  symmetric := fun h => MinimalLossExamples.automaton.symmetric h
  irreflexive state event := MinimalLossExamples.automaton.irreflexive (state - 2) event
  square := by
    intro state a b _
    refine ⟨state + weight a + weight b, rfl, ?_⟩
    change some (state + weight b + weight a) = some (state + weight a + weight b)
    rw [add_right_comm state (weight b) (weight a)]

instance declarationDecision (state : State) (a b : Event) :
    Decidable (automaton.declared state a b) :=
  MinimalLossExamples.declarationDecision (state - 2) a b

theorem translation : ActsByTranslations automaton weight := fun _ _ => rfl

theorem hidden_weight : weight hidden = 1 := by decide

theorem prescribed_mask : ∀ state : State, automaton.declared state pairUnit marker ↔ state ≠ 1 :=
  by decide

private theorem sub_after_add (state amount : State) : state + amount - 2 = state - 2 + amount := by
  simp only [sub_eq_add_neg, add_right_comm state amount]

/-- Shifting the base and its three one-step states preserves inverse admission. -/
theorem inverse_at (state : State) : InverseCubeAt automaton state := by
  intro a middle b upper
  obtain ⟨outer, ⟨afterA, stepA, faceA⟩, ⟨afterB, stepB, faceB⟩⟩ := upper
  have inherited {event x y : Event} {next : State}
      (step : automaton.step state event = some next) (face : automaton.declared next x y) :
      MinimalLossExamples.automaton.declared (state - 2 + weight event) x y := by
    have target := Option.some.inj ((translation state event).symm.trans step)
    change MinimalLossExamples.automaton.declared (next - 2) x y at face
    rwa [← target, sub_after_add] at face
  have oldUpper : UpperHalf MinimalLossExamples.automaton (state - 2) a middle b :=
    ⟨outer, ⟨_, rfl, inherited stepA faceA⟩, ⟨_, rfl, inherited stepB faceB⟩⟩
  obtain ⟨left, right, after, step, shifted⟩ :=
    MinimalLossExamples.inverse_at (state - 2) a middle b oldUpper
  have target : state - 2 + weight middle = after := Option.some.inj step
  refine ⟨left, right, state + weight middle, translation state middle, ?_⟩
  change MinimalLossExamples.automaton.declared (state + weight middle - 2) a b
  rwa [sub_after_add, target]

theorem inverse : InverseCube automaton 2 := fun run => inverse_at run.target

private def runOf (word : List Event) : Run automaton 2 :=
  ⟨word, 2 + (word.map weight).sum, execute_of_translations translation 2 word⟩

theorem all_states_reachable (state : State) : ∃ run : Run automaton 2, run.target = state := by
  refine ⟨runOf (List.replicate (state - 2).val pairUnit), ?_⟩
  change 2 + (List.map weight (List.replicate (state - 2).val pairUnit)).sum = state
  have unit : weight pairUnit = 1 := by decide
  rw [List.map_replicate, List.sum_replicate, unit, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val,
    add_comm (2 : State), sub_add_cancel]

private def residualSeed : Run automaton 2 := runOf [0, 1, 2, 3, pairUnit, marker]
private def seed : Run automaton 2 := runOf (residualSeed.word ++ [hidden])

def residual : RunClass automaton 2 := RunClass.ofRun residualSeed
def total : RunClass automaton 2 := RunClass.ofRun seed

theorem terminal : Snoc residual hidden total := Snoc.of_word residualSeed seed rfl

theorem distinct : Distinct total := distinct_of_word (run := seed) (by decide)

def reference : Finset Event := MinimalLossExamples.sharpBase

theorem reference_card : reference.card = 4 := by decide

private theorem residual_cut {K : Finset Event} (trace : List Nat)
    (checked : checkTrace residualSeed (distinctPrefixTest K) trace = true) :
    IsCut residual K :=
  (hasTarget_distinctPrefix_iff residualSeed K).mp (checkTrace_sound checked)

private theorem concrete_cut {K : Finset Event} (trace : List Nat)
    (checked : checkTrace seed (distinctPrefixTest K) trace = true) :
    IsCut total K :=
  (hasTarget_distinctPrefix_iff seed K).mp (checkTrace_sound checked)

private theorem reference_square : ActualSquare residual reference pairUnit marker where
  distinct := by decide
  leftFresh := by decide
  rightFresh := by decide
  base := residual_cut [] (by decide)
  left := residual_cut [] (by decide)
  right := residual_cut [4] (by decide)
  top := residual_cut [] (by decide)

-- Move the pair unit behind the marker, and cross the hidden unit over both.
private def raisedTrace : List Nat := [4, 5, 4]

private theorem reference_raised : IsCut total (insert hidden reference) :=
  concrete_cut raisedTrace (by decide)

theorem reference_feasible : FeasibleContext total residual hidden reference pairUnit marker :=
  (PairFaceEnvelope.feasible_iff inverse distinct terminal reference_square Finset.Subset.rfl).mpr
    ⟨⟨Finset.Subset.rfl, reference_square.top⟩, reference_raised⟩

-- Move the omitted unit past the marker in the residual run and past the
-- hidden unit in the raised run.
private theorem erase_feasible {x : Event} (inside : x ∈ reference) :
    FeasibleContext total residual hidden (reference.erase x) pairUnit marker := by
  have included := Finset.erase_subset x reference
  apply (PairFaceEnvelope.feasible_iff inverse distinct terminal reference_square included).mpr
  fin_cases x
  · exact ⟨⟨included, residual_cut [0, 1, 2, 3, 4] (by decide)⟩,
      concrete_cut (raisedTrace ++ [0, 1, 2, 3]) (by decide)⟩
  · exact ⟨⟨included, residual_cut [1, 2, 3, 4] (by decide)⟩,
      concrete_cut (raisedTrace ++ [1, 2, 3]) (by decide)⟩
  · exact ⟨⟨included, residual_cut [2, 3, 4] (by decide)⟩,
      concrete_cut (raisedTrace ++ [2, 3]) (by decide)⟩
  · exact ⟨⟨included, residual_cut [3, 4] (by decide)⟩,
      concrete_cut (raisedTrace ++ [3]) (by decide)⟩
  · exact ((by decide : (4 : Event) ∉ reference) inside).elim
  · exact ((by decide : (5 : Event) ∉ reference) inside).elim
  · exact ((by decide : (6 : Event) ∉ reference) inside).elim

/-- Intersections of the one-name deletions give every subset as an actual
feasible context for the same pair. -/
theorem feasible_of_subset {K : Finset Event} (included : K ⊆ reference) :
    FeasibleContext total residual hidden K pairUnit marker := by
  have removable : reference ⊆ contextExtremes total residual hidden reference pairUnit marker :=
    fun _ inside => mem_contextExtremes.mpr ⟨inside, erase_feasible inside⟩
  have cut := reference_feasible.sdiff_extremes inverse distinct terminal
    ((Finset.sdiff_subset : reference \ K ⊆ reference).trans removable)
  rwa [Finset.sdiff_sdiff_eq_self included] at cut

private theorem context_state {K : Finset Event} (included : K ⊆ reference) :
    (2 : State) + (∑ x ∈ K, weight x) = 2 + (K.card : State) := by
  have unit : ∀ x ∈ reference, weight x = 1 := by decide
  rw [Finset.sum_congr rfl (fun x inside => unit x (included inside))]
  simp [nsmul_eq_mul]

theorem zero_state_iff {K : Finset Event} (included : K ⊆ reference) :
    (2 : State) + (∑ x ∈ K, weight x) = 0 ↔ K = reference := by
  rw [context_state included]
  have residue : ∀ n : Fin 5, (2 : State) + (n.val : State) = 0 ↔ n.val = 4 := by decide
  have card := Finset.card_le_card included
  rw [reference_card] at card
  rw [residue ⟨K.card, Nat.lt_succ_of_le card⟩]
  constructor
  · intro full
    change K.card = 4 at full
    exact Finset.eq_of_subset_of_card_le included (by rw [reference_card, full])
  · intro same
    simpa only [same] using reference_card

theorem lost_iff_reference {K : Finset Event} {raised : RunClass automaton 2}
    (included : K ⊆ reference) (context : SquareContext total residual hidden K pairUnit marker raised) :
    ¬ automaton.declared raised.target pairUnit marker ↔ K = reference := by
  obtain ⟨_, before, names, append⟩ := context.base_ending inverse distinct terminal
  have target : raised.target = (2 : State) + (∑ x ∈ K, weight x) + 1 := by
    rw [target_eq_add_of_snoc translation append, target_eq_sum_of_translations translation
      (before.distinct (distinct_of_snoc distinct terminal)), names, hidden_weight]
  rw [prescribed_mask, not_ne_iff, target]
  constructor
  · intro loses
    exact (zero_state_iff included).mp (add_right_cancel (loses.trans (zero_add _).symm))
  · intro same
    rw [(zero_state_iff included).mpr same, zero_add]

theorem reference_lost :
    ∃ raised, SquareContext total residual hidden reference pairUnit marker raised ∧
      ¬ automaton.declared raised.target pairUnit marker := by
  obtain ⟨raised, context⟩ := reference_feasible
  exact ⟨raised, context, (lost_iff_reference Finset.Subset.rfl context).mpr rfl⟩

/-- Even with closure taken over the whole feasible family, the reference
can only be generated by the full four-name seed. -/
theorem closure_to_reference {X : Finset Event} :
    ContextClosure total residual hidden pairUnit marker X reference ↔ X = reference := by
  constructor
  · intro closure
    exact Finset.Subset.antisymm closure.contains
      (closure.least (feasible_of_subset closure.contains) Finset.Subset.rfl)
  · rintro rfl
    exact ⟨reference_feasible, Finset.Subset.rfl, fun _ _ covers => covers⟩

/-- Below this reference, every losing closure for the prescribed pair
requires four generating names. -/
theorem every_losing_closure_requires_four {X K : Finset Event} {raised : RunClass automaton 2}
    (included : K ⊆ reference)
    (context : SquareContext total residual hidden K pairUnit marker raised)
    (lost : ¬ automaton.declared raised.target pairUnit marker)
    (closure : ContextClosure total residual hidden pairUnit marker X K) :
    X.card = 4 := by
  have same := (lost_iff_reference included context).mp lost
  have atReference : ContextClosure total residual hidden pairUnit marker X reference :=
    same ▸ closure
  rw [closure_to_reference.mp atReference, reference_card]

-- The all-unit cut would leave only the marker. Moving the marker right
-- would exchange it with the hidden name at the omitted declaration.
private theorem no_raised_unit : ¬ IsCut total (insert hidden (insert pairUnit reference)) := by
  intro cut
  have names : occurrences total = insert marker (insert hidden (insert pairUnit reference)) :=
    by decide
  have step : Append total marker (insert hidden (insert pairUnit reference)) (occurrences total) :=
    ⟨cut, (Prefix.refl total).isCut distinct, by decide, names⟩
  obtain ⟨before, after, _, afterPrefix, _, afterNames, append⟩ := step.snoc inverse distinct
  have same := Prefix.eq_of_occurrences inverse distinct afterPrefix (Prefix.refl total) afterNames
  have markerTerminal : Snoc before marker total := same ▸ append
  let base := runOf [0, 1, 2, 3, pairUnit]
  have split : seed.word = base.word ++ marker :: [hidden] := rfl
  have blocked : terminalSweep automaton marker base.target [hidden] = none := by decide
  exact (terminalSweep_eq_none_iff inverse split).mp blocked
    ((occurrenceEndable_iff_ending split).mpr ⟨by decide, before, markerTerminal⟩)

/-- Appending the prescribed unit has an actual residual target and an
absent concrete target when the source already carries the hidden unit. -/
theorem pair_unit_obstruction : EdgeObstruction total residual hidden reference pairUnit :=
  ⟨by decide, ⟨reference_square.base, reference_square.left, reference_square.leftFresh, rfl⟩,
    reference_raised, no_raised_unit⟩

end Minerva.Experiments.RunKoszul.PrescribedUnitLossExamples

/--
info: 'Minerva.Experiments.RunKoszul.PrescribedUnitLossExamples.translation' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.PrescribedUnitLossExamples.translation

/--
info: 'Minerva.Experiments.RunKoszul.PrescribedUnitLossExamples.hidden_weight' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.PrescribedUnitLossExamples.hidden_weight

/--
info: 'Minerva.Experiments.RunKoszul.PrescribedUnitLossExamples.prescribed_mask' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.PrescribedUnitLossExamples.prescribed_mask

/--
info: 'Minerva.Experiments.RunKoszul.PrescribedUnitLossExamples.inverse_at' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.PrescribedUnitLossExamples.inverse_at

/--
info: 'Minerva.Experiments.RunKoszul.PrescribedUnitLossExamples.inverse' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.PrescribedUnitLossExamples.inverse

/--
info: 'Minerva.Experiments.RunKoszul.PrescribedUnitLossExamples.all_states_reachable' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.PrescribedUnitLossExamples.all_states_reachable

/--
info: 'Minerva.Experiments.RunKoszul.PrescribedUnitLossExamples.terminal' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.PrescribedUnitLossExamples.terminal

/--
info: 'Minerva.Experiments.RunKoszul.PrescribedUnitLossExamples.distinct' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.PrescribedUnitLossExamples.distinct

/--
info: 'Minerva.Experiments.RunKoszul.PrescribedUnitLossExamples.reference_card' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.PrescribedUnitLossExamples.reference_card

/--
info: 'Minerva.Experiments.RunKoszul.PrescribedUnitLossExamples.reference_feasible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.PrescribedUnitLossExamples.reference_feasible

/--
info: 'Minerva.Experiments.RunKoszul.PrescribedUnitLossExamples.feasible_of_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.PrescribedUnitLossExamples.feasible_of_subset

/--
info: 'Minerva.Experiments.RunKoszul.PrescribedUnitLossExamples.zero_state_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.PrescribedUnitLossExamples.zero_state_iff

/--
info: 'Minerva.Experiments.RunKoszul.PrescribedUnitLossExamples.lost_iff_reference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.PrescribedUnitLossExamples.lost_iff_reference

/--
info: 'Minerva.Experiments.RunKoszul.PrescribedUnitLossExamples.reference_lost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.PrescribedUnitLossExamples.reference_lost

/--
info: 'Minerva.Experiments.RunKoszul.PrescribedUnitLossExamples.closure_to_reference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.PrescribedUnitLossExamples.closure_to_reference

/--
info: 'Minerva.Experiments.RunKoszul.PrescribedUnitLossExamples.every_losing_closure_requires_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.PrescribedUnitLossExamples.every_losing_closure_requires_four

/--
info: 'Minerva.Experiments.RunKoszul.PrescribedUnitLossExamples.pair_unit_obstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.PrescribedUnitLossExamples.pair_unit_obstruction
