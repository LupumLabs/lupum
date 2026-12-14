import Minerva.Experiments.RunKoszul.PrefixReachabilityTargets

/-!
# Prefix search outside inverse cube admission

The sparse cube gives a blocked sweep with a three-swap detour and a second
seed with a genuine absence. The cube missing its `b` singleton shows that
saturation and partial injectivity still allow a supported inverse failure.
-/

namespace Minerva.Experiments.RunKoszul.EndingCells.PrefixReachabilityExamples

open PrefixReachability

inductive Event where
  | a | b | c
  deriving DecidableEq

instance : Ord Event where
  compare := compareOn Event.ctorIdx

instance : Std.TransOrd Event :=
  inferInstanceAs (Std.TransCmp (compareOn Event.ctorIdx))

instance : Std.LawfulEqOrd Event where
  compare_self := by
    intro event
    cases event <;> rfl
  eq_of_compare := by
    intro first second
    cases first <;> cases second <;> decide

open Event

private def pairStep {State : Type} (step : State → Event → Option State)
    (state : State) (x y : Event) : Option State :=
  step state x >>= fun next => step next y

private def withAllSquares {State : Type} (step : State → Event → Option State) :
    Automaton State Event where
  step := step
  declared state x y := x ≠ y ∧ (pairStep step state x y).isSome = true ∧
    pairStep step state x y = pairStep step state y x
  symmetric := by
    rintro _ _ _ ⟨different, defined, same⟩
    exact ⟨different.symm, same ▸ defined, same.symm⟩
  irreflexive _ _ declared := declared.1 rfl
  square := by
    rintro state x y ⟨_, defined, same⟩
    cases ran : pairStep step state x y with
    | none => simp [ran] at defined
    | some target => exact ⟨target, ran, same.symm.trans ran⟩

private instance {State : Type} [DecidableEq State] (step : State → Event → Option State)
    (state : State) (x y : Event) : Decidable ((withAllSquares step).declared state x y) := by
  change Decidable (x ≠ y ∧ (pairStep step state x y).isSome = true ∧
    pairStep step state x y = pairStep step state y x)
  infer_instance

namespace SparseCube

inductive State where
  | empty | a | b | c | ab | ac | bc | abc
  deriving DecidableEq

private def step : State → Event → Option State
  | .empty, a => some .a
  | .empty, b => some .b
  | .empty, c => some .c
  | .a, b | .b, a => some .ab
  | .a, c | .c, a => some .ac
  | .b, c | .c, b => some .bc
  | .ab, c | .ac, b | .bc, a => some .abc
  | _, _ => none

private def declaration : State → Event → Event → Bool
  | .empty, a, b | .empty, b, a | .empty, a, c | .empty, c, a => true
  | .a, b, c | .a, c, b | .c, a, b | .c, b, a => true
  | _, _, _ => false

def automaton : Automaton State Event where
  step := step
  declared state x y := declaration state x y = true
  symmetric := by
    intro state x y
    cases state <;> cases x <;> cases y <;> decide
  irreflexive := by
    intro state event
    cases state <;> cases event <;> decide
  square := by
    intro state x y declared
    cases state <;> cases x <;> cases y <;> first
    | exact ⟨.ab, rfl, rfl⟩
    | exact ⟨.ac, rfl, rfl⟩
    | exact ⟨.abc, rfl, rfl⟩
    | cases declared

instance (state : State) (x y : Event) : Decidable (automaton.declared state x y) :=
  inferInstanceAs (Decidable (declaration state x y = true))

def detourSeed : Run automaton .empty := ⟨[c, b, a], .abc, rfl⟩

theorem candidate_coherent : automaton.CoherentAt .empty ({a, b} : Finset Event) := by
  intro initial distinct support
  have contained : initial.toFinset ⊆ ({a, b} : Finset Event) :=
    fun event member => support event (List.mem_toFinset.mp member)
  have short := Finset.card_le_card contained
  rw [List.toFinset_card_of_nodup distinct, show ({a, b} : Finset Event).card = 2 by decide] at short
  cases initial with
  | nil =>
    refine ⟨.empty, rfl, ?_⟩
    intro x hx y hy different _ _
    cases x <;> cases y <;> simp_all [automaton, declaration]
  | cons x tail =>
    have allowedX : x = a ∨ x = b := by simpa using support x (by simp)
    suffices ∃ target, automaton.execute .empty (x :: tail) = some target by
      obtain ⟨target, ran⟩ := this
      refine ⟨target, ran, ?_⟩
      intro first hfirst second hsecond different unseenFirst unseenSecond
      rcases allowedX with rfl | rfl <;> cases first <;> cases second <;> simp_all
    cases tail with
    | nil =>
      rcases allowedX with rfl | rfl
      · exact ⟨.a, rfl⟩
      · exact ⟨.b, rfl⟩
    | cons y tail =>
      have allowedY : y = a ∨ y = b := by simpa using support y (by simp)
      cases tail with
      | nil =>
        rcases allowedX with rfl | rfl <;> rcases allowedY with rfl | rfl
        · simp at distinct
        · exact ⟨.ab, rfl⟩
        · exact ⟨.ab, rfl⟩
        · simp at distinct
      | cons z tail =>
        simp only [List.length_cons] at short
        omega

theorem blocked_sweep : terminalSweep automaton c .empty [b, a] = none := by decide

theorem inverse_fails : ¬ InverseCube automaton .empty := by
  intro inverse
  have upper : UpperHalf automaton .empty a b c :=
    ⟨by decide, ⟨.a, rfl, by decide⟩, ⟨.c, rfl, by decide⟩⟩
  exact (by decide : ¬ automaton.declared .empty b c)
    (inverse (Run.empty automaton .empty) a b c upper).2.1

theorem detour_trace : checkTrace detourSeed (distinctPrefixTest {a, b}) [1, 0, 1] = true := by
  decide

theorem detour_search :
    search detourSeed (distinctPrefixTest {a, b}) 2 = .inconclusive ∧
    search detourSeed (distinctPrefixTest {a, b}) 3 = .present := by
  decide

theorem detour_prefix : (RunClass.ofRun detourSeed).HasDistinctPrefix {a, b} :=
  (hasTarget_distinctPrefix_iff _ _).mp (checkTrace_sound detour_trace)

theorem detour_needs_three_swaps (trace : List Nat)
    (accepted : checkTrace detourSeed (distinctPrefixTest {a, b}) trace = true) :
    3 ≤ trace.length := by
  by_contra short
  have found := (search_present_iff_bounded_trace detourSeed (distinctPrefixTest {a, b}) 2).mpr
    ⟨trace, by omega, accepted⟩
  rw [detour_search.1] at found
  cases found

def absentSeed : Run automaton .empty := ⟨[b, c, a], .abc, rfl⟩

theorem swap_before_unexecutable_suffix :
    automaton.execute .empty [a, b, a] = none ∧
    neighbors automaton .empty [a, b, a] = [[b, a, a]] := by
  decide

theorem absent_closed_region :
    checkClosedRegion absentSeed (literalPrefixTest [a]) {[b, c, a]} = true := by
  decide

theorem enabled_but_absent :
    automaton.step .empty a = some .a ∧ ¬ HasTarget absentSeed (literalPrefixTest [a]) :=
  ⟨rfl, checkClosedRegion_sound absent_closed_region⟩

theorem saturation_changes_answer :
    let fullSeed : Run (withAllSquares step) .empty := ⟨[b, c, a], .abc, rfl⟩
    checkTrace fullSeed (literalPrefixTest [a]) [1, 0] = true := by
  decide

end SparseCube

namespace MissingSingleton

inductive State where
  | empty | a | c | ab | ac | bc | abc
  deriving DecidableEq

private def step : State → Event → Option State
  | .empty, a => some .a
  | .empty, c => some .c
  | .a, b => some .ab
  | .a, c | .c, a => some .ac
  | .c, b => some .bc
  | .ab, c | .ac, b | .bc, a => some .abc
  | _, _ => none

def automaton : Automaton State Event := withAllSquares step

instance (state : State) (x y : Event) : Decidable (automaton.declared state x y) :=
  inferInstanceAs (Decidable ((withAllSquares step).declared state x y))

theorem saturated (state : State) {x y : Event} {target : State} (different : x ≠ y)
    (first : (automaton.step state x >>= fun next => automaton.step next y) = some target)
    (second : (automaton.step state y >>= fun next => automaton.step next x) = some target) :
    automaton.declared state x y := by
  refine ⟨different, ?_, first.trans second.symm⟩
  change (pairStep automaton.step state x y).isSome = true
  rw [show pairStep automaton.step state x y = some target from first]
  rfl

theorem step_partial_injective (event : Event) {first second target : State}
    (left : automaton.step first event = some target)
    (right : automaton.step second event = some target) : first = second := by
  have same := left.trans right.symm
  cases event <;> cases first <;> cases second <;>
    simp [automaton, withAllSquares, step] at same left ⊢

def seed : Run automaton .empty := ⟨[a, b, c], .abc, rfl⟩

theorem supported_inverse_failure :
    a ∈ seed.word ∧ b ∈ seed.word ∧ c ∈ seed.word ∧
      UpperHalf automaton .empty a b c ∧ ¬ LowerHalf automaton .empty a b c := by
  refine ⟨by decide, by decide, by decide, ⟨by decide, ⟨.a, rfl, by decide⟩,
    ⟨.c, rfl, by decide⟩⟩, ?_⟩
  intro lower
  exact (by decide : ¬ automaton.declared .empty a b) lower.1

theorem inverse_fails : ¬ InverseCube automaton .empty := by
  intro inverse
  obtain ⟨_, _, _, upper, noLower⟩ := supported_inverse_failure
  exact noLower (inverse (Run.empty automaton .empty) a b c upper)

theorem four_word_component :
    reached seed (exhaustiveFuel seed) = {[a, b, c], [a, c, b], [c, a, b], [c, b, a]} := by
  decide

theorem class_eq_iff_four_words (run : Run automaton .empty) :
    RunClass.ofRun run = RunClass.ofRun seed ↔
      run.word ∈ ({[a, b, c], [a, c, b], [c, a, b], [c, b, a]} : Finset (List Event)) := by
  rw [← four_word_component]
  exact (mem_reached_iff_class_eq (Nat.le_refl _)).symm

end MissingSingleton

namespace RepeatedLabels

private def step (state : Nat × Nat) : Event → Option (Nat × Nat)
  | a => some (state.1 + 1, state.2)
  | b => some (state.1, state.2 + 1)
  | c => none

private def declared (state : Nat × Nat) (x y : Event) : Prop :=
  state = (0, 0) ∧ ((x = a ∧ y = b) ∨ (x = b ∧ y = a))

def automaton : Automaton (Nat × Nat) Event where
  step := step
  declared := declared
  symmetric := by
    rintro _ _ _ ⟨same, ⟨first, second⟩ | ⟨first, second⟩⟩
    · exact ⟨same, .inr ⟨second, first⟩⟩
    · exact ⟨same, .inl ⟨second, first⟩⟩
  irreflexive := by
    intro state event impossible
    cases event <;> simp [declared] at impossible
  square := by
    rintro _ _ _ ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> exact ⟨(1, 1), rfl, rfl⟩

instance (state : Nat × Nat) (x y : Event) : Decidable (automaton.declared state x y) := by
  unfold automaton declared
  infer_instance

def blocked : Run automaton (0, 0) := ⟨[a, a, b], (2, 1), rfl⟩
def movable : Run automaton (0, 0) := ⟨[a, b, a], (2, 1), rfl⟩

theorem same_counts_and_endpoint_different_prefix :
    blocked.target = movable.target ∧ blocked.word.Perm movable.word ∧
    ¬ (RunClass.ofRun blocked).HasDistinctPrefix {a, b} ∧
    (RunClass.ofRun movable).HasDistinctPrefix {a, b} := by
  refine ⟨rfl, by decide, ?_, ?_⟩
  · intro claimed
    have absent : search blocked (distinctPrefixTest {a, b}) 0 = .absent := by decide
    exact search_absent_sound absent ((hasTarget_distinctPrefix_iff _ _).mpr claimed)
  · have present : search movable (distinctPrefixTest {a, b}) 0 = .present := by decide
    exact (hasTarget_distinctPrefix_iff _ _).mp (search_present_sound present)

theorem b_starts_only_movable :
    search blocked (literalPrefixTest [b]) 0 = .absent ∧
    checkTrace movable (literalPrefixTest [b]) [0] = true := by decide

theorem unavailable_prefix_blocks_later_swap :
    neighbors automaton (0, 0) [c, a, b] = [] := by decide

theorem closed_region_rejects_unexecutable_word :
    checkClosedRegion blocked (literalPrefixTest [b]) {blocked.word, [c]} = false := by
  decide

end RepeatedLabels

namespace FreelyCommuting

def automaton : Automaton Unit (Fin 10) where
  step _ _ := some ()
  declared _ x y := x ≠ y
  symmetric := fun declared => Ne.symm declared
  irreflexive _ _ := fun declared => declared rfl
  square _ := ⟨(), rfl, rfl⟩

instance (state : Unit) (x y : Fin 10) : Decidable (automaton.declared state x y) :=
  inferInstanceAs (Decidable (x ≠ y))

def seed : Run automaton () := ⟨[0, 1, 2, 3, 4, 5, 6, 7, 8, 9], (), rfl⟩

-- Keep evaluation in a small fixed budget even with an exhaustive swap radius.
set_option maxHeartbeats 20000 in
theorem seed_hit_returns_early :
    search seed (literalPrefixTest seed.word) (exhaustiveFuel seed) = .present := by
  decide

set_option maxHeartbeats 20000 in
theorem first_frontier_hit_returns_early :
    search seed (literalPrefixTest [1, 0]) (exhaustiveFuel seed) = .present := by
  decide

theorem zero_radius_checks_closure :
    search seed (literalPrefixTest [1, 0]) 0 = .inconclusive := by
  decide

def sevenLabelSeed : Run automaton () := ⟨[0, 1, 2, 3, 4, 5, 6], (), rfl⟩

/-- The target is absent from all 5,040 permutations of the seven seed labels. -/
def sevenLabelExhaustiveMiss : Verdict :=
  search sevenLabelSeed (literalPrefixTest [9]) (exhaustiveFuel sevenLabelSeed)

#guard sevenLabelExhaustiveMiss = .absent

def sevenLabelRegion : Finset (List (Fin 10)) :=
  ⟨sevenLabelSeed.word.permutations,
    Multiset.coe_nodup.mpr (List.nodup_permutations _ (by decide))⟩

#guard sevenLabelRegion.card = 5040 ∧
  checkClosedRegion sevenLabelSeed (literalPrefixTest [9]) sevenLabelRegion = true

def extraLabelSeed : Run automaton () := ⟨[0], (), rfl⟩

theorem closed_region_accepts_extra_component :
    checkClosedRegion extraLabelSeed (literalPrefixTest [9]) {[0], [7, 8], [8, 7]} = true := by
  decide

theorem closed_region_rejects_missing_extra_neighbor :
    checkClosedRegion extraLabelSeed (literalPrefixTest [9]) {[0], [7, 8]} = false := by
  decide

theorem closed_region_rejects_target_in_extra_component :
    checkClosedRegion extraLabelSeed (literalPrefixTest [8]) {[0], [7, 8], [8, 7]} = false := by
  decide

theorem duplicate_words_replay_same_certificate :
    let words : List (List (Fin 10)) := [[0], [7, 8], [8, 7], [7, 8]]
    checkRegionWords extraLabelSeed (literalPrefixTest [9]) words = true ∧
      checkRegionWords extraLabelSeed (literalPrefixTest [9]) words =
        checkClosedRegion extraLabelSeed (literalPrefixTest [9]) words.toFinset := by
  decide

private theorem executes (word : List (Fin 10)) : automaton.execute () word = some () := by
  induction word with
  | nil => rfl
  | cons _ _ ih => exact ih

def longSeed : Run automaton () := ⟨(List.replicate 1024 [0, 1]).flatten, (), executes _⟩

-- Both verdicts can stop at the first swap of a word with 2,047 declared positions.
set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000 in
theorem long_zero_radius_stops_at_unseen_neighbor :
    search longSeed (literalPrefixTest [1, 0]) 0 = .inconclusive := by
  decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000 in
theorem long_one_swap_hit_stops_before_later_neighbors :
    search longSeed (literalPrefixTest [1, 0]) 1 = .present := by
  decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000 in
theorem long_certificate_stops_at_missing_neighbor :
    checkClosedRegion longSeed (literalPrefixTest [1, 0]) {longSeed.word} = false := by
  decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000 in
theorem long_certificate_rejects_target_before_closure :
    checkClosedRegion longSeed (literalPrefixTest [0, 1]) {longSeed.word} = false := by
  decide

end FreelyCommuting

namespace DisconnectedPairs

def automaton : Automaton Unit Nat where
  step _ _ := some ()
  declared _ x y := x ≠ y ∧ x / 2 = y / 2
  symmetric := fun same => ⟨Ne.symm same.1, same.2.symm⟩
  irreflexive _ _ := fun same => same.1 rfl
  square _ := ⟨(), rfl, rfl⟩

instance (state : Unit) (x y : Nat) : Decidable (automaton.declared state x y) :=
  inferInstanceAs (Decidable (x ≠ y ∧ x / 2 = y / 2))

def seed : Run automaton () := ⟨[0, 1], (), rfl⟩

private def pairWord (label : Nat) : List Nat :=
  [label, if label % 2 = 0 then label + 1 else label - 1]

private theorem pairWord_injective : Function.Injective pairWord := fun _ _ same =>
  (List.cons.inj same).1

/-- Each pair contributes both orders. The first label distinguishes all the words. -/
def region (pairs : Nat) : Finset (List Nat) :=
  ⟨(List.range (2 * pairs)).map pairWord,
    Multiset.coe_nodup.mpr (List.nodup_range.map pairWord_injective)⟩

#guard (region 2500).card = 5000 ∧ checkClosedRegion seed (literalPrefixTest [5000]) (region 2500) = true

end DisconnectedPairs

namespace NoSquares

def automaton {Label : Type} : Automaton Unit Label where
  step _ _ := some ()
  declared _ _ _ := False
  symmetric := False.elim
  irreflexive _ _ := id
  square := False.elim

instance {Label : Type} (state : Unit) (x y : Label) : Decidable (automaton.declared state x y) :=
  inferInstanceAs (Decidable False)

private theorem executes {Label : Type} (word : List Label) : automaton.execute () word = some () := by
  induction word with
  | nil => rfl
  | cons _ _ ih => exact ih

def longSeed : Run (automaton (Label := Event)) () := ⟨(List.replicate 1024 [a, b]).flatten, (), executes _⟩

-- A radius-zero miss still scans the entire word to check closure.
set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000 in
theorem long_seed_closed : search longSeed (literalPrefixTest [b]) 0 = .absent := by
  decide

def distinctLongSeed : Run (automaton (Label := Nat)) () :=
  ⟨List.range 10000, (), executes _⟩

#guard search distinctLongSeed (literalPrefixTest [10000]) 0 = .absent
#guard checkClosedRegion distinctLongSeed (literalPrefixTest [10000]) {distinctLongSeed.word} = true

end NoSquares

end Minerva.Experiments.RunKoszul.EndingCells.PrefixReachabilityExamples

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.PrefixReachabilityExamples.SparseCube.detour_needs_three_swaps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.PrefixReachabilityExamples.SparseCube.detour_needs_three_swaps

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.PrefixReachabilityExamples.SparseCube.enabled_but_absent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.PrefixReachabilityExamples.SparseCube.enabled_but_absent

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.PrefixReachabilityExamples.MissingSingleton.step_partial_injective' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.PrefixReachabilityExamples.MissingSingleton.step_partial_injective

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.PrefixReachabilityExamples.MissingSingleton.supported_inverse_failure' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.PrefixReachabilityExamples.MissingSingleton.supported_inverse_failure

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.PrefixReachabilityExamples.MissingSingleton.class_eq_iff_four_words' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.PrefixReachabilityExamples.MissingSingleton.class_eq_iff_four_words

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.PrefixReachabilityExamples.RepeatedLabels.same_counts_and_endpoint_different_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.PrefixReachabilityExamples.RepeatedLabels.same_counts_and_endpoint_different_prefix
