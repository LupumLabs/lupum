import Minerva.Experiments.RunKoszul.ChargedSchedules
import Mathlib.Data.List.ProdSigma

/-!
# The sixteen-event charged schedule fixture

The two specified orders have exact minimum capacity five. At capacity four
the A:2 marker cannot leave its initial context. Every cross-chain named pair
has a complete exchange elsewhere at that same capacity.
-/

namespace Minerva.Experiments.RunKoszul.ChargedSchedulesExamples

open ChargedSchedules EndingCells

def profiles : Profiles
  | .a => [1, 1, -1, -1]
  | .b | .c => [1, 1, -1, 1, -1, -1]

private def a (ordinal : Nat) : Event := ⟨.a, ordinal⟩
private def b (ordinal : Nat) : Event := ⟨.b, ordinal⟩
private def c (ordinal : Nat) : Event := ⟨.c, ordinal⟩

/-- CCCBBBAAACCCBBBA -/
def source : List Event :=
  [c 1, c 2, c 3, b 1, b 2, b 3, a 1, a 2, a 3, c 4, c 5, c 6, b 4, b 5, b 6, a 4]

/-- CCCCCCBBBBBBAAAA -/
def target : List Event :=
  [c 1, c 2, c 3, c 4, c 5, c 6, b 1, b 2, b 3, b 4, b 5, b 6, a 1, a 2, a 3, a 4]

theorem endpoint_peaks :
    (Complete profiles 4 source ∧ ¬ Complete profiles 3 source) ∧
      (Complete profiles 2 target ∧ ¬ Complete profiles 1 target) := by
  decide

theorem marker_contexts :
    Marker.context (automaton profiles 4) (a 2) .origin source = some ⟨1, 3, 3⟩ ∧
      Marker.context (automaton profiles 4) (a 2) .origin target = some ⟨1, 6, 6⟩ := by
  decide

theorem marker_checked : checkMarker profiles 4 source target (a 2) [⟨1, 3, 3⟩] = true := by
  decide

theorem separated_at_four : ¬ Connected profiles 4 source target :=
  (checkMarker_sound profiles 4 marker_checked).2.2

/-- The expanded upper certificate with zero-based positions and named anchors. -/
def route : List SwapEdit :=
  [⟨14, b 6, a 4⟩, ⟨13, b 5, a 4⟩, ⟨12, b 4, a 4⟩, ⟨11, c 6, a 4⟩,
    ⟨10, c 5, a 4⟩, ⟨9, c 4, a 4⟩, ⟨9, a 4, c 4⟩, ⟨8, a 3, c 4⟩,
    ⟨7, a 2, c 4⟩, ⟨6, a 1, c 4⟩, ⟨10, a 4, c 5⟩, ⟨9, a 3, c 5⟩,
    ⟨8, a 2, c 5⟩, ⟨7, a 1, c 5⟩, ⟨11, a 4, c 6⟩, ⟨10, a 3, c 6⟩,
    ⟨9, a 2, c 6⟩, ⟨8, a 1, c 6⟩, ⟨12, a 4, b 4⟩, ⟨11, a 3, b 4⟩,
    ⟨10, a 2, b 4⟩, ⟨9, a 1, b 4⟩, ⟨13, a 4, b 5⟩, ⟨12, a 3, b 5⟩,
    ⟨11, a 2, b 5⟩, ⟨10, a 1, b 5⟩, ⟨14, a 4, b 6⟩, ⟨13, a 3, b 6⟩,
    ⟨12, a 2, b 6⟩, ⟨11, a 1, b 6⟩, ⟨5, b 3, c 4⟩, ⟨4, b 2, c 4⟩,
    ⟨3, b 1, c 4⟩, ⟨6, b 3, c 5⟩, ⟨5, b 2, c 5⟩, ⟨4, b 1, c 5⟩,
    ⟨7, b 3, c 6⟩, ⟨6, b 2, c 6⟩, ⟨5, b 1, c 6⟩]

theorem route_checked :
    route.length = 39 ∧ checkAnchoredRoute profiles 5 source target route = true := by
  decide

theorem exact_minimum :
    Connected profiles 5 source target ∧
      ∀ cap, Connected profiles cap source target → 5 ≤ cap := by
  refine ⟨checkAnchoredRoute_sound profiles 5 route_checked.2, ?_⟩
  intro cap connected
  exact Nat.le_of_not_lt fun tooSmall =>
    separated_at_four (connected_mono (Nat.le_of_lt_succ tooSmall) connected)

def events (chain : Chain) : List Event :=
  (List.range (profiles chain).length).map fun index => ⟨chain, index + 1⟩

/-- Each unordered cross-chain named pair in A/B, A/C, B/C order. -/
def namedPairs : List (Event × Event) :=
  (events .a).product (events .b ++ events .c) ++ (events .b).product (events .c)

theorem mem_namedPairs_iff {x y : Event} :
    (x, y) ∈ namedPairs ↔
      (x ∈ events .a ∧ (y ∈ events .b ∨ y ∈ events .c)) ∨
      (x ∈ events .b ∧ y ∈ events .c) := by
  simp [namedPairs]

theorem named_pair_covered {x y : Event}
    (xNamed : x ∈ events x.chain) (yNamed : y ∈ events y.chain) (distinct : x.chain ≠ y.chain) :
    (x, y) ∈ namedPairs ∨ (y, x) ∈ namedPairs := by
  cases hx : x.chain <;> cases hy : y.chain <;> simp_all [mem_namedPairs_iff]

private def pairPrefix (pair : Event × Event) : List Event :=
  (events pair.1.chain).take (pair.1.ordinal - 1) ++
    (events pair.2.chain).take (pair.2.ordinal - 1)

private def pairSuffix (pair : Event × Event) : List Event :=
  (events pair.1.chain).drop pair.1.ordinal ++ (events pair.2.chain).drop pair.2.ordinal ++
    (Chain.all.filter fun chain => decide (chain ≠ pair.1.chain ∧ chain ≠ pair.2.chain)).flatMap events

private def checkPair (pair : Event × Event) : Bool :=
  let left := pairPrefix pair ++ pair.1 :: pair.2 :: pairSuffix pair
  let right := pairPrefix pair ++ pair.2 :: pair.1 :: pairSuffix pair
  decide (Complete profiles 4 left ∧
    PrefixReachability.swapAt (automaton profiles 4) .origin (pairPrefix pair).length left = some right)

private theorem pairsChecked : namedPairs.all checkPair = true := by
  decide

theorem all_84_pairs_exchangeable : namedPairs.length = 84 ∧ namedPairs.Nodup ∧
    ∀ pair ∈ namedPairs, ∃ (head tail : List Event) (left right : CompleteRun profiles 4),
      left.val.word = head ++ pair.1 :: pair.2 :: tail ∧
      right.val.word = head ++ pair.2 :: pair.1 :: tail ∧
      Flip (automaton profiles 4) .origin left.val right.val := by
  refine ⟨by decide, by decide, ?_⟩
  intro pair member
  have accepted : checkPair pair = true := List.all_eq_true.mp pairsChecked pair member
  obtain ⟨leftLegal, ran⟩ := of_decide_eq_true accepted
  have rightLegal : Complete profiles 4 (pairPrefix pair ++ pair.2 :: pair.1 :: pairSuffix pair) :=
    (PrefixReachability.execute_swapAt (automaton profiles 4) ran).trans leftLegal
  let left := Complete.toRun profiles 4 leftLegal
  let right := Complete.toRun profiles 4 rightLegal
  obtain ⟨other, same, flip⟩ := PrefixReachability.swapAt_sound (run := left.val) ran
  have equal : other = right.val := Run.eq_of_word same
  exact ⟨pairPrefix pair, pairSuffix pair, left, right, rfl, rfl, equal ▸ flip⟩

private def cornerPrefix : List Event := [a 1, a 2, b 1, b 2]

private def cornerOrder : List Event :=
  cornerPrefix ++ [a 3, c 1, a 4, b 3, b 4, b 5, b 6, c 2, c 3, c 4, c 5, c 6]

/-- The base and top both have charge four. Advancing C first reaches charge five. -/
theorem missing_middle_rejected :
    charge profiles ⟨2, 2, 0⟩ = 4 ∧ charge profiles ⟨3, 2, 1⟩ = 4 ∧
      charge profiles ⟨2, 2, 1⟩ = 5 ∧ Complete profiles 4 cornerOrder ∧
      PrefixReachability.swapAt (automaton profiles 4) .origin cornerPrefix.length cornerOrder = none ∧
      (PrefixReachability.swapAt (automaton profiles 5) .origin cornerPrefix.length cornerOrder).isSome =
        true := by
  decide

theorem malformed_endpoints_rejected :
    ¬ Complete profiles 5 (c 2 :: source.drop 1) ∧ ¬ Complete profiles 5 (source.take 15) := by
  decide

theorem malformed_certificates_rejected :
    checkRoute profiles 5 source target [15] = false ∧
      checkAnchoredRoute profiles 5 source target (⟨14, b 5, a 4⟩ :: route.drop 1) = false ∧
      checkAnchoredRoute profiles 5 source source route = false ∧
      checkMarker profiles 4 source source (a 2) [⟨1, 3, 3⟩] = false ∧
      checkMarker profiles 4 source target (a 1) [⟨1, 3, 3⟩] = false ∧
      checkMarker profiles 4 source target (a 1) [⟨0, 3, 3⟩] = false ∧
      checkMarker profiles 4 source target (a 2) [⟨1, 3, 3⟩, ⟨1, 3, 3⟩] = false := by
  decide

end Minerva.Experiments.RunKoszul.ChargedSchedulesExamples

/--
info: 'Minerva.Experiments.RunKoszul.ChargedSchedulesExamples.endpoint_peaks' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.ChargedSchedulesExamples.endpoint_peaks

/--
info: 'Minerva.Experiments.RunKoszul.ChargedSchedulesExamples.separated_at_four' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.ChargedSchedulesExamples.separated_at_four

/--
info: 'Minerva.Experiments.RunKoszul.ChargedSchedulesExamples.route_checked' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.ChargedSchedulesExamples.route_checked

/--
info: 'Minerva.Experiments.RunKoszul.ChargedSchedulesExamples.exact_minimum' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.ChargedSchedulesExamples.exact_minimum

/--
info: 'Minerva.Experiments.RunKoszul.ChargedSchedulesExamples.named_pair_covered' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.ChargedSchedulesExamples.named_pair_covered

/--
info: 'Minerva.Experiments.RunKoszul.ChargedSchedulesExamples.all_84_pairs_exchangeable' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.ChargedSchedulesExamples.all_84_pairs_exchangeable

/--
info: 'Minerva.Experiments.RunKoszul.ChargedSchedulesExamples.missing_middle_rejected' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.ChargedSchedulesExamples.missing_middle_rejected

/--
info: 'Minerva.Experiments.RunKoszul.ChargedSchedulesExamples.malformed_endpoints_rejected' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.ChargedSchedulesExamples.malformed_endpoints_rejected

/--
info: 'Minerva.Experiments.RunKoszul.ChargedSchedulesExamples.malformed_certificates_rejected' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.ChargedSchedulesExamples.malformed_certificates_rejected
