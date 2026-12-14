import Minerva.Experiments.RunKoszul.PrefixReachabilityTargets
import Minerva.Experiments.RunKoszul.PrescribedLoss

/-!
# Boundary checks for prescribed losses in six states

The arithmetic controls check the dimension threshold, the forbidden state,
and multiplicity of equally weighted names. The five-name history has the
exact mask and a gap between its feasible contexts for the prescribed pair.
-/

namespace Minerva.Experiments.RunKoszul.PrescribedLossExamples

open scoped BigOperators
open SixStateParity (zeroIndicator)

theorem dimension_three_can_be_odd :
    let axes : Finset (Fin 3) := Finset.univ
    (∀ S ∈ axes.powerset, (0 : ZMod 6) - (∑ _ ∈ S, 1) ≠ 2) ∧
      (∑ S ∈ axes.powerset, zeroIndicator (0 - (∑ _ ∈ S, 1))) = 1 := by
  exact ⟨by decide, by decide⟩

theorem dimension_four_can_be_odd_when_two_occurs :
    let axes : Finset (Fin 4) := Finset.univ
    (∃ S ∈ axes.powerset, (0 : ZMod 6) - (∑ _ ∈ S, 1) = 2) ∧
      (∑ S ∈ axes.powerset, zeroIndicator (0 - (∑ _ ∈ S, 1))) = 1 := by
  exact ⟨⟨Finset.univ, by simp, by decide⟩, by decide⟩

theorem four_zero_vertices_with_repeated_weights :
    let axes : Finset (Fin 4) := Finset.univ
    let weight : Fin 4 → ZMod 6 := fun x => if x = 3 then 5 else 1
    (axes.powerset.filter fun S => (0 : ZMod 6) - (∑ x ∈ S, weight x) = 0).card = 4 ∧
      (∑ S ∈ axes.powerset, zeroIndicator (0 - (∑ x ∈ S, weight x))) = 0 := by
  intro axes weight
  have avoids : ∀ S ∈ axes.powerset, (0 : ZMod 6) - (∑ x ∈ S, weight x) ≠ 2 := by
    dsimp only [axes, weight]
    decide
  exact ⟨by dsimp only [axes, weight]; decide,
    SixStateParity.sum_zeroIndicator_sub_eq_zero 0 weight axes (by dsimp only [axes]; decide)
      (fun S sub => avoids S (Finset.mem_powerset.mpr sub))⟩

namespace ExactMaskGap

open EndingCells EndingCells.LiveHiding EndingCells.PrefixReachability

abbrev State := ZMod 6
abbrev Event := Fin 5

def a : Event := 0
def b : Event := 1
def e : Event := 2
def x : Event := 3
def y : Event := 4

def weight (event : Event) : State :=
  if event = a then 4 else if event = b then 0 else if event = x then 3 else 2

private def row (r : State) : List (Event × Event) :=
  match r.val with
  | 0 => [(a, b), (a, e), (b, e)]
  | 1 => [(a, b), (a, x), (b, e), (b, x), (b, y), (e, y), (x, y)]
  | 2 => [(b, y)]
  | 3 => [(a, b), (b, e), (b, x), (b, y), (e, x)]
  | 4 => [(a, b), (a, y), (b, y)]
  | _ => [(a, b), (b, x)]

private def declares (r : State) (l m : Event) : Prop :=
  l ≠ m ∧ ((l, m) ∈ row r ∨ (m, l) ∈ row r)

def automaton : Automaton State Event where
  step r event := some (r + weight event)
  declared := declares
  symmetric h := ⟨h.1.symm, h.2.symm⟩
  irreflexive _ _ h := h.1 rfl
  square := by
    intro r l m _
    refine ⟨r + weight l + weight m, rfl, ?_⟩
    change some (r + weight m + weight l) = some (r + weight l + weight m)
    rw [add_right_comm r]

instance (r : State) (l m : Event) : Decidable (automaton.declared r l m) := by
  change Decidable (l ≠ m ∧ ((l, m) ∈ row r ∨ (m, l) ∈ row r))
  infer_instance

theorem translation : ActsByTranslations automaton weight := fun _ _ => rfl

theorem hidden_two : weight e = 2 := by decide

theorem mask : ∀ r : State, automaton.declared r a b ↔ r ≠ 2 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_inverse (r : State) :
    ∀ l m n : Event,
      (automaton.declared r l n ∧ automaton.declared (r + weight l) m n ∧
        automaton.declared (r + weight n) l m) →
      (automaton.declared r l m ∧ automaton.declared r m n ∧
        automaton.declared (r + weight m) l n) := by
  fin_cases r <;> decide

theorem inverse_at (r : State) : InverseCubeAt automaton r := by
  rintro l m n ⟨outer, ⟨afterL, stepL, left⟩, ⟨afterR, stepR, right⟩⟩
  change some (r + weight l) = some afterL at stepL
  change some (r + weight n) = some afterR at stepR
  cases Option.some.inj stepL
  cases Option.some.inj stepR
  obtain ⟨baseL, baseR, shifted⟩ := table_inverse r l m n ⟨outer, left, right⟩
  exact ⟨baseL, baseR, r + weight m, rfl, shifted⟩

theorem inverse : InverseCube automaton 1 := fun run => inverse_at run.target

private def runOf (word : List Event) : Run automaton 1 :=
  ⟨word, 1 + (word.map weight).sum, execute_of_translations translation 1 word⟩

theorem all_states_reachable (r : State) : ∃ run : Run automaton 1, run.target = r := by
  fin_cases r
  · exact ⟨runOf [x, e], by decide⟩
  · exact ⟨runOf [], by decide⟩
  · exact ⟨runOf [x, e, y], by decide⟩
  · exact ⟨runOf [e], by decide⟩
  · exact ⟨runOf [x], by decide⟩
  · exact ⟨runOf [a], by decide⟩

private def visibleSeed : Run automaton 1 := runOf [a, b, x, y]
private def seed : Run automaton 1 := runOf [a, b, x, y, e]

def residual : RunClass automaton 1 := RunClass.ofRun visibleSeed
def total : RunClass automaton 1 := RunClass.ofRun seed
def reference : Finset Event := {x, y}

theorem ending : Snoc residual e total := Snoc.of_word visibleSeed seed rfl

theorem distinct : Distinct total := distinct_of_word (by decide)

private theorem trace_cut {S : Finset Event} (start : Run automaton 1) (trace : List Nat)
    (checked : checkTrace start (distinctPrefixTest S) trace = true) :
    IsCut (RunClass.ofRun start) S :=
  (hasTarget_distinctPrefix_iff start S).mp (checkTrace_sound checked)

-- The closed region certifies absence of the missing faces from the entire
-- component. Positive faces use separate replayable swap traces.
private def region : List (List Event) := [
  [a, b, x, y, e], [a, x, b, y, e], [a, x, y, b, e], [b, a, x, y, e],
  [b, e, y, x, a], [b, x, a, y, e], [b, x, y, a, e], [b, x, y, e, a],
  [b, y, e, x, a], [b, y, x, a, e], [b, y, x, e, a], [e, b, y, x, a],
  [e, y, b, x, a], [e, y, x, b, a], [x, a, b, y, e], [x, a, y, b, e],
  [x, b, a, y, e], [x, b, y, a, e], [x, b, y, e, a], [x, y, a, b, e],
  [x, y, b, a, e], [x, y, b, e, a], [x, y, e, b, a], [y, b, e, x, a],
  [y, b, x, a, e], [y, b, x, e, a], [y, e, b, x, a], [y, e, x, b, a],
  [y, x, a, b, e], [y, x, b, a, e], [y, x, b, e, a], [y, x, e, b, a]]

private theorem missing_cut {S : Finset Event}
    (checked : checkRegionWords seed (distinctPrefixTest S) region = true) :
    ¬ IsCut total S :=
  fun cut => checkRegionWords_sound checked ((hasTarget_distinctPrefix_iff seed S).mpr cut)

private theorem reference_square : ActualSquare residual reference a b :=
  ⟨by decide, by decide, by decide,
    trace_cut visibleSeed [1, 0, 2, 1] (by decide),
    trace_cut visibleSeed [1, 2] (by decide),
    trace_cut visibleSeed [0, 1, 2] (by decide),
    trace_cut visibleSeed [] (by decide)⟩

private theorem reference_hidden : IsCut total (insert e reference) :=
  trace_cut seed [0, 1, 0, 2, 1, 3, 2] (by decide)

theorem reference_feasible : FeasibleContext total residual e reference a b := by
  obtain ⟨_, before, names⟩ := exists_prefix_of_cut reference_hidden
  exact ⟨_, ⟨reference_square, before, names⟩⟩

theorem reference_zero : (1 : State) + (∑ event ∈ reference, weight event) = 0 := by decide

theorem empty_feasible : FeasibleContext total residual e ∅ a b :=
  (PairFaceEnvelope.feasible_iff inverse distinct ending reference_square
    (Finset.empty_subset reference)).mpr
    ⟨⟨Finset.empty_subset reference, trace_cut visibleSeed [] (by decide)⟩,
      trace_cut seed [0, 1, 2, 1, 3, 2, 1, 0] (by decide)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem x_only_in_envelope :
    PairFaceEnvelope residual reference a b {x} ∧ ¬ FeasibleContext total residual e {x} a b := by
  have below : ({x} : Finset Event) ⊆ reference := by decide
  refine ⟨⟨below, trace_cut visibleSeed [] (by decide)⟩, fun feasible => ?_⟩
  exact missing_cut (S := insert e {x}) (by decide)
    ((PairFaceEnvelope.feasible_iff inverse distinct ending reference_square below).mp feasible).2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem y_not_feasible : ¬ FeasibleContext total residual e {y} a b := by
  rintro ⟨_, context⟩
  exact missing_cut (S := insert b (insert a {y})) (by decide) (context.square.top.of_snoc ending)

/-- The two feasible bases are separated by a two-name gap inside the
reference, though the pair-face envelope has an intermediate base. -/
theorem feasible_below_reference {J : Finset Event} (below : J ⊆ reference) :
    FeasibleContext total residual e J a b ↔ J = ∅ ∨ J = reference := by
  have cases : ∀ S ∈ reference.powerset, S = ∅ ∨ S = {x} ∨ S = {y} ∨ S = reference := by
    decide
  rcases cases J (Finset.mem_powerset.mpr below) with rfl | rfl | rfl | rfl
  · simp [empty_feasible]
  · simp [x_only_in_envelope.2, show ({x} : Finset Event) ≠ reference by decide]
  · simp [y_not_feasible, show ({y} : Finset Event) ≠ reference by decide]
  · simp [reference_feasible]

/-- The missing singleton is a legitimate seed for the two-name context. -/
theorem singleton_closes_reference : ContextClosure total residual e a b {x} reference := by
  have xBelow : ({x} : Finset Event) ⊆ reference := by decide
  refine ⟨reference_feasible, xBelow, ?_⟩
  intro other feasible contains
  have intersection := feasible.inter inverse distinct ending reference_feasible
  rcases (feasible_below_reference Finset.inter_subset_right).mp intersection with empty | full
  · have inBoth : x ∈ other ∩ reference := Finset.mem_inter.mpr
      ⟨contains (Finset.mem_singleton_self x), xBelow (Finset.mem_singleton_self x)⟩
    exact ((Finset.notMem_empty x) (empty ▸ inBoth)).elim
  · exact full ▸ Finset.inter_subset_left

theorem empty_does_not_close_reference : ¬ ContextClosure total residual e a b ∅ reference := by
  intro closure
  exact Finset.notMem_empty x (closure.least empty_feasible (Finset.Subset.rfl)
    (by decide : x ∈ reference))

/-- The prescribed diagnostic returns the full reference in this history.
Its least generator count is one. -/
theorem bounded_diagnostic :
    ∃ X raised, X.Nonempty ∧ X.card ≤ 3 ∧ ContextClosure total residual e a b X reference ∧
      SquareContext total residual e reference a b raised ∧ ¬ automaton.declared raised.target a b := by
  obtain ⟨K, X, raised, below, small, closure, zero, context, lost, _⟩ :=
    exists_bounded_prescribed_loss translation inverse distinct ending hidden_two mask
      reference_feasible reference_zero
  have full : K = reference := by
    rcases (feasible_below_reference below).mp closure.feasible with empty | full
    · subst K
      exact ((by decide : (1 : State) + (∑ event ∈ (∅ : Finset Event), weight event) ≠ 0) zero).elim
    · exact full
  subst K
  have nonempty : X.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    exact empty_does_not_close_reference closure
  exact ⟨X, raised, nonempty, small, closure, context, lost⟩

/-- The raised prefix already contains a loss at the other retained pair. -/
theorem earlier_loss_at_other_pair :
    ∃ raised base localRaised, SquareContext total residual e reference a b raised ∧
      Snoc base e raised ∧ SquareContext raised base e ∅ x y localRaised ∧
      ¬ automaton.declared localRaised.target x y := by
  obtain ⟨raised, context⟩ := reference_feasible
  obtain ⟨base, before, names, raise⟩ := context.base_ending inverse distinct ending
  have localCut {S : Finset Event} (cut : IsCut residual S) (sub : S ⊆ reference) :
      IsCut base S :=
    (before.cut_iff inverse (distinct_of_snoc distinct ending)).mpr ⟨cut, names.symm ▸ sub⟩
  have localSquare : ActualSquare base ∅ x y :=
    ⟨by decide, by decide, by decide,
      localCut (trace_cut visibleSeed [] (by decide)) (by decide),
      localCut (trace_cut visibleSeed [1, 0] (by decide)) (by decide),
      localCut (trace_cut visibleSeed [0, 1, 2, 1, 0] (by decide)) (by decide),
      localCut (trace_cut visibleSeed [1, 0, 2, 1] (by decide)) (by decide)⟩
  have hiddenOnly : IsCut raised (insert e ∅) :=
    (context.raisedPrefix.cut_iff inverse distinct).mpr
      ⟨trace_cut seed [0, 1, 2, 1, 3, 2, 1, 0] (by decide),
        context.raisedNames.symm ▸ (by decide : insert e ∅ ⊆ insert e reference)⟩
  obtain ⟨localRaised, localPrefix, localNames⟩ := exists_prefix_of_cut hiddenOnly
  have target := target_eq_sum_of_translations translation
    (localPrefix.distinct (context.raisedPrefix.distinct distinct))
  rw [localNames] at target
  exact ⟨raised, base, localRaised, context, raise, ⟨localSquare, localPrefix, localNames⟩,
    target.symm ▸ (by decide : ¬ automaton.declared (1 + ∑ event ∈ insert e ∅, weight event) x y)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem named_edge : EdgeObstruction total residual e reference a :=
  ⟨by decide, ⟨reference_square.base, reference_square.left, by decide, rfl⟩,
    reference_hidden, missing_cut (S := insert e (insert a reference)) (by decide)⟩

end ExactMaskGap

/--
info: 'Minerva.Experiments.RunKoszul.PrescribedLossExamples.dimension_three_can_be_odd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dimension_three_can_be_odd

/--
info: 'Minerva.Experiments.RunKoszul.PrescribedLossExamples.dimension_four_can_be_odd_when_two_occurs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dimension_four_can_be_odd_when_two_occurs

/--
info: 'Minerva.Experiments.RunKoszul.PrescribedLossExamples.four_zero_vertices_with_repeated_weights' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms four_zero_vertices_with_repeated_weights

/--
info: 'Minerva.Experiments.RunKoszul.PrescribedLossExamples.ExactMaskGap.feasible_below_reference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ExactMaskGap.feasible_below_reference

/--
info: 'Minerva.Experiments.RunKoszul.PrescribedLossExamples.ExactMaskGap.bounded_diagnostic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ExactMaskGap.bounded_diagnostic

/--
info: 'Minerva.Experiments.RunKoszul.PrescribedLossExamples.ExactMaskGap.earlier_loss_at_other_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ExactMaskGap.earlier_loss_at_other_pair

/--
info: 'Minerva.Experiments.RunKoszul.PrescribedLossExamples.ExactMaskGap.named_edge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ExactMaskGap.named_edge

end Minerva.Experiments.RunKoszul.PrescribedLossExamples
