import Minerva.Experiments.RunKoszul.PairFaceEnvelope
import Minerva.Experiments.RunKoszul.PrefixReachabilityTargets
import Mathlib.Tactic.FinCases

/-!
# Sharpness for a prescribed lost pair

From source three, four unit translations precede an identity marker and the
hidden translation by two. The prescribed pair is the first unit and the
marker. All subsets of the other three unit names are feasible. Only the full
reference loses the declaration of the prescribed pair.
-/

namespace Minerva.Experiments.RunKoszul.PrescribedLossSharpness

open EndingCells EndingCells.LiveHiding EndingCells.PrefixReachability
open scoped BigOperators

abbrev State := ZMod 6
abbrev Event := Fin 6

def firstUnit : Event := 0
def marker : Event := 4
def hidden : Event := 5

private def increment (event : Event) : Nat :=
  if event = marker then 0 else if event = hidden then 2 else 1

def weight (event : Event) : State := increment event

private def declares (state : State) (a b : Event) : Prop :=
  a ≠ b ∧ (state - 3).val + max (increment a) (increment b) < 6

/-- The pair can cross exactly when its greater increment is unwrapped in
coordinates relative to the source. -/
def automaton : Automaton State Event where
  step state event := some (state + weight event)
  declared := declares
  symmetric := fun h => ⟨h.1.symm, by simpa only [max_comm] using h.2⟩
  irreflexive := fun _ _ h => h.1 rfl
  square := by
    intro state a b _
    refine ⟨state + weight a + weight b, rfl, ?_⟩
    change some (state + weight b + weight a) = some (state + weight a + weight b)
    rw [add_right_comm state (weight b) (weight a)]

instance declarationDecision (state : State) (a b : Event) :
    Decidable (automaton.declared state a b) :=
  inferInstanceAs (Decidable (a ≠ b ∧ (state - 3).val + max (increment a) (increment b) < 6))

theorem translation : ActsByTranslations automaton weight := fun _ _ => rfl

theorem hidden_weight : weight hidden = 2 := by decide

theorem prescribed_mask : ∀ state : State,
    automaton.declared state firstUnit marker ↔ state ≠ 2 := by decide

-- Check every state and every ordered choice of the three raw labels.
set_option maxRecDepth 4096 in
private theorem inverse_declarations (state : State) :
    ∀ x y z : Event, automaton.declared state x z →
      automaton.declared (state + weight x) y z →
      automaton.declared (state + weight z) x y →
      automaton.declared state x y ∧ automaton.declared state y z ∧
        automaton.declared (state + weight y) x z := by
  fin_cases state <;> decide

theorem inverse_at (state : State) : InverseCubeAt automaton state := by
  intro x y z upper
  obtain ⟨outer, ⟨afterX, stepX, right⟩, ⟨afterZ, stepZ, left⟩⟩ := upper
  have equalX := Option.some.inj ((translation state x).symm.trans stepX)
  have equalZ := Option.some.inj ((translation state z).symm.trans stepZ)
  obtain ⟨lowerLeft, lowerRight, shifted⟩ :=
    inverse_declarations state x y z outer (equalX.symm ▸ right) (equalZ.symm ▸ left)
  exact ⟨lowerLeft, lowerRight, state + weight y, translation state y, shifted⟩

theorem inverse : InverseCube automaton 3 := fun run => inverse_at run.target

private def runOf (word : List Event) : Run automaton 3 :=
  ⟨word, 3 + (word.map weight).sum, execute_of_translations translation 3 word⟩

theorem all_states_reachable (state : State) : ∃ run : Run automaton 3, run.target = state := by
  refine ⟨runOf (List.replicate (state - 3).val firstUnit), ?_⟩
  change 3 + (List.map weight (List.replicate (state - 3).val firstUnit)).sum = state
  have unit : weight firstUnit = 1 := by decide
  rw [List.map_replicate, List.sum_replicate, unit, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val,
    add_comm (3 : State), sub_add_cancel]

private def residualSeed : Run automaton 3 := runOf [firstUnit, 1, 2, 3, marker]
private def seed : Run automaton 3 := runOf (residualSeed.word ++ [hidden])

def residual : RunClass automaton 3 := RunClass.ofRun residualSeed
def total : RunClass automaton 3 := RunClass.ofRun seed

theorem terminal : Snoc residual hidden total := Snoc.of_word residualSeed seed rfl

theorem distinct : Distinct total := distinct_of_word (run := seed) (by decide)

def reference : Finset Event := {1, 2, 3}

theorem reference_card : reference.card = 3 := by decide

private theorem residual_cut {K : Finset Event} (trace : List Nat)
    (checked : checkTrace residualSeed (distinctPrefixTest K) trace = true) :
    IsCut residual K :=
  (hasTarget_distinctPrefix_iff residualSeed K).mp (checkTrace_sound checked)

private theorem concrete_cut {K : Finset Event} (trace : List Nat)
    (checked : checkTrace seed (distinctPrefixTest K) trace = true) :
    IsCut total K :=
  (hasTarget_distinctPrefix_iff seed K).mp (checkTrace_sound checked)

private theorem reference_square : ActualSquare residual reference firstUnit marker where
  distinct := by decide
  leftFresh := by decide
  rightFresh := by decide
  base := residual_cut [0, 1, 2, 3] (by decide)
  left := residual_cut [] (by decide)
  right := residual_cut [0, 1, 2, 3] (by decide)
  top := residual_cut [] (by decide)

-- Move the first unit to the right of the marker, then cross the hidden
-- occurrence over both to expose the reference with the hidden occurrence.
private def raisedTrace : List Nat := [0, 1, 2, 3, 4, 3]

private theorem reference_raised : IsCut total (insert hidden reference) :=
  concrete_cut raisedTrace (by decide)

theorem reference_feasible : FeasibleContext total residual hidden reference firstUnit marker :=
  (PairFaceEnvelope.feasible_iff inverse distinct terminal reference_square Finset.Subset.rfl).mpr
    ⟨⟨Finset.Subset.rfl, reference_square.top⟩, reference_raised⟩

-- To omit one contextual unit, move it behind the marker in the residual
-- word, and behind the hidden occurrence in the concrete word.
private theorem erase_feasible {x : Event} (inside : x ∈ reference) :
    FeasibleContext total residual hidden (reference.erase x) firstUnit marker := by
  have included := Finset.erase_subset x reference
  apply (PairFaceEnvelope.feasible_iff inverse distinct terminal reference_square included).mpr
  fin_cases x
  · exact ((by decide : (0 : Event) ∉ reference) inside).elim
  · exact ⟨⟨included, residual_cut [1, 2, 3] (by decide)⟩,
      concrete_cut (raisedTrace ++ [0, 1, 2]) (by decide)⟩
  · exact ⟨⟨included, residual_cut [2, 3] (by decide)⟩,
      concrete_cut (raisedTrace ++ [1, 2]) (by decide)⟩
  · exact ⟨⟨included, residual_cut [3] (by decide)⟩,
      concrete_cut (raisedTrace ++ [2]) (by decide)⟩
  · exact ((by decide : (4 : Event) ∉ reference) inside).elim
  · exact ((by decide : (5 : Event) ∉ reference) inside).elim

/-- The one-name deletions suffice to witness every subset of the reference
by intersection of actual faces. -/
theorem feasible_of_subset {K : Finset Event} (included : K ⊆ reference) :
    FeasibleContext total residual hidden K firstUnit marker := by
  have removable : reference ⊆ contextExtremes total residual hidden reference firstUnit marker :=
    fun _ inside => mem_contextExtremes.mpr ⟨inside, erase_feasible inside⟩
  have cut := reference_feasible.sdiff_extremes inverse distinct terminal
    ((Finset.sdiff_subset : reference \ K ⊆ reference).trans removable)
  rwa [Finset.sdiff_sdiff_eq_self included] at cut

private theorem context_state {K : Finset Event} (included : K ⊆ reference) :
    (3 : State) + (∑ x ∈ K, weight x) = 3 + (K.card : State) := by
  have unit {x : Event} (inside : x ∈ K) : weight x = 1 := by
    have notMarker : x ≠ marker := fun equal =>
      (by decide : marker ∉ reference) (equal ▸ included inside)
    have notHidden : x ≠ hidden := fun equal =>
      (by decide : hidden ∉ reference) (equal ▸ included inside)
    simp [weight, increment, notMarker, notHidden]
  rw [Finset.sum_congr rfl (fun _ inside => unit inside)]
  simp [nsmul_eq_mul]

/-- The reference is the only context at base residue zero among its subsets. -/
theorem zero_state_iff {K : Finset Event} (included : K ⊆ reference) :
    (3 : State) + (∑ x ∈ K, weight x) = 0 ↔ K = reference := by
  rw [context_state included]
  have residue : ∀ n : Fin 4, (3 : State) + (n.val : State) = 0 ↔ n.val = 3 := by decide
  have card := Finset.card_le_card included
  rw [reference_card] at card
  rw [residue ⟨K.card, by omega⟩]
  constructor
  · intro full
    change K.card = 3 at full
    exact Finset.eq_of_subset_of_card_le included (by rw [reference_card, full])
  · intro same
    simpa only [same] using reference_card

private theorem raised_state {K : Finset Event} {raised : RunClass automaton 3}
    (context : SquareContext total residual hidden K firstUnit marker raised) :
    raised.target = (3 : State) + (∑ x ∈ K, weight x) + 2 := by
  obtain ⟨_, before, names, append⟩ := context.base_ending inverse distinct terminal
  rw [target_eq_add_of_snoc translation append, target_eq_sum_of_translations translation
    (before.distinct (distinct_of_snoc distinct terminal)), names, hidden_weight]

theorem lost_iff_reference {K : Finset Event} {raised : RunClass automaton 3}
    (included : K ⊆ reference)
    (context : SquareContext total residual hidden K firstUnit marker raised) :
    ¬ automaton.declared raised.target firstUnit marker ↔ K = reference := by
  rw [prescribed_mask, not_ne_iff, raised_state context]
  constructor
  · intro loss
    exact (zero_state_iff included).mp (add_right_cancel (loss.trans (zero_add _).symm))
  · intro same
    rw [(zero_state_iff included).mpr same, zero_add]

theorem reference_lost :
    ∃ raised, SquareContext total residual hidden reference firstUnit marker raised ∧
      ¬ automaton.declared raised.target firstUnit marker := by
  obtain ⟨raised, context⟩ := reference_feasible
  exact ⟨raised, context, (lost_iff_reference Finset.Subset.rfl context).mpr rfl⟩

/-- Any seed generates itself within the reference, so reaching the full
reference by least feasible closure requires all three names. -/
theorem closure_to_reference {X : Finset Event} :
    ContextClosure total residual hidden firstUnit marker X reference ↔ X = reference := by
  constructor
  · intro closure
    exact Finset.Subset.antisymm closure.contains
      (closure.least (feasible_of_subset closure.contains) Finset.Subset.rfl)
  · rintro rfl
    exact ⟨reference_feasible, Finset.Subset.rfl, fun _ _ covers => covers⟩

theorem every_losing_closure_requires_three {X K : Finset Event} {raised : RunClass automaton 3}
    (included : K ⊆ reference)
    (context : SquareContext total residual hidden K firstUnit marker raised)
    (lost : ¬ automaton.declared raised.target firstUnit marker)
    (closure : ContextClosure total residual hidden firstUnit marker X K) :
    X.card = 3 := by
  have same := (lost_iff_reference included context).mp lost
  have atReference : ContextClosure total residual hidden firstUnit marker X reference :=
    same ▸ closure
  rw [closure_to_reference.mp atReference, reference_card]

-- If the raised first-unit side were a cut, the only remaining occurrence
-- would be the marker. Its final swap with the hidden name is forbidden.
private theorem no_raised_left : ¬ IsCut total (insert hidden (insert firstUnit reference)) := by
  intro cut
  have names : occurrences total = insert marker (insert hidden (insert firstUnit reference)) :=
    by decide
  have step : Append total marker (insert hidden (insert firstUnit reference)) (occurrences total) :=
    ⟨cut, (Prefix.refl total).isCut distinct, by decide, names⟩
  obtain ⟨before, after, _, afterPrefix, _, afterNames, append⟩ := step.snoc inverse distinct
  have same := Prefix.eq_of_occurrences inverse distinct afterPrefix (Prefix.refl total) afterNames
  have markerTerminal : Snoc before marker total := same ▸ append
  let base := runOf [firstUnit, 1, 2, 3]
  have split : seed.word = base.word ++ marker :: [hidden] := rfl
  have blocked : terminalSweep automaton marker base.target [hidden] = none := by decide
  exact (terminalSweep_eq_none_iff inverse split).mp blocked
    ((occurrenceEndable_iff_ending split).mpr ⟨by decide, before, markerTerminal⟩)

/-- The particular failed append adds the first unit to the reference from
the original cut that already carries the hidden occurrence. -/
theorem first_unit_obstruction : EdgeObstruction total residual hidden reference firstUnit :=
  ⟨by decide, ⟨reference_square.base, reference_square.left, reference_square.leftFresh, rfl⟩,
    reference_raised, no_raised_left⟩

end Minerva.Experiments.RunKoszul.PrescribedLossSharpness

/--
info: 'Minerva.Experiments.RunKoszul.PrescribedLossSharpness.prescribed_mask' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.PrescribedLossSharpness.prescribed_mask

/--
info: 'Minerva.Experiments.RunKoszul.PrescribedLossSharpness.inverse_at' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.PrescribedLossSharpness.inverse_at

/-- info: 'Minerva.Experiments.RunKoszul.PrescribedLossSharpness.all_states_reachable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.PrescribedLossSharpness.all_states_reachable

/--
info: 'Minerva.Experiments.RunKoszul.PrescribedLossSharpness.reference_feasible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.PrescribedLossSharpness.reference_feasible

/--
info: 'Minerva.Experiments.RunKoszul.PrescribedLossSharpness.feasible_of_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.PrescribedLossSharpness.feasible_of_subset

/-- info: 'Minerva.Experiments.RunKoszul.PrescribedLossSharpness.zero_state_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.PrescribedLossSharpness.zero_state_iff

/--
info: 'Minerva.Experiments.RunKoszul.PrescribedLossSharpness.lost_iff_reference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.PrescribedLossSharpness.lost_iff_reference

/--
info: 'Minerva.Experiments.RunKoszul.PrescribedLossSharpness.reference_lost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.PrescribedLossSharpness.reference_lost

/--
info: 'Minerva.Experiments.RunKoszul.PrescribedLossSharpness.closure_to_reference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.PrescribedLossSharpness.closure_to_reference

/--
info: 'Minerva.Experiments.RunKoszul.PrescribedLossSharpness.every_losing_closure_requires_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.PrescribedLossSharpness.every_losing_closure_requires_three

/--
info: 'Minerva.Experiments.RunKoszul.PrescribedLossSharpness.first_unit_obstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.PrescribedLossSharpness.first_unit_obstruction
