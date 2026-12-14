import Minerva.Transition.Composition
import Minerva.Transition.Examples

/-! Empty and invisible fragments, resumed suffixes and recorded intermediate targets. -/

namespace Minerva.Transition.CompositionExamples

open MinervaOrder.Spine
open Examples

private def first : FragmentSelector (Nat × Nat) ConcreteEvent (Nat × Bool) AbstractEvent Nat where
  reply _ state memory event _ := match event with
    | .silent => ⟨[], memory + 1⟩
    | .publish => ⟨[(.prepare, (state.1, true)), (.commit, (state.1 + 1, false))], memory + 1⟩

private inductive MiddleEvent where
  | stage
  | send

private inductive MiddleStep : (Nat × Bool) → MiddleEvent → (Nat × Bool) → Prop where
  | stage (count : Nat) : MiddleStep (count, false) .stage (count, true)
  | send (count : Nat) : MiddleStep (count, true) .send (count + 1, false)

private def middle : LTS (Nat × Bool) MiddleEvent := ⟨MiddleStep⟩

private def second :
    FragmentSelector (Nat × Bool) AbstractEvent (Nat × Bool) MiddleEvent (Nat × Bool) where
  reply _ _ memory event _ := match event with
    | .prepare => ⟨[], (memory.1, true)⟩
    | .commit =>
        ⟨[(.stage, (memory.1, true)), (.send, (memory.1 + 1, false))],
          (memory.1 + 1, false)⟩

private def relatedSecond (source state memory : Nat × Bool) : Prop :=
  state = (source.1, false) ∧ memory = source

private def observeMiddle : MiddleEvent → List Unit
  | .stage => []
  | .send => [()]

private inductive FinalEvent where
  | deliver

private def finalSystem : LTS Nat FinalEvent where
  step source _ target := target = source + 1

private structure ThirdMemory where
  current : Nat × Bool
  targets : List (Nat × Bool)

private def third : FragmentSelector (Nat × Bool) MiddleEvent Nat FinalEvent ThirdMemory where
  reply _ _ memory event target := match event with
    | .stage => ⟨[], ⟨target, memory.targets ++ [target]⟩⟩
    | .send => ⟨[(.deliver, target.1)], ⟨target, memory.targets ++ [target]⟩⟩

private def relatedThird (source : Nat × Bool) (state : Nat) (memory : ThirdMemory) : Prop :=
  state = source.1 ∧ memory.current = source

private def observeFinal : FinalEvent → List Unit
  | .deliver => [()]

private theorem first_lawful :
    first.Lawful concrete abstract related observeConcrete observeAbstract := by
  constructor
  · intro source target state memory event initial _
    rcases initial with ⟨rfl, rfl⟩
    cases event with
    | silent => exact True.intro
    | publish => exact ⟨.prepare _, ⟨.commit _, True.intro⟩⟩
  · constructor
    intro source target state memory initial event legal
    rcases initial with ⟨rfl, rfl⟩
    cases event with
    | silent =>
        change target = (source.1, source.2 + 1) at legal
        subst target
        exact ⟨.nil _, ⟨rfl, rfl⟩, rfl⟩
    | publish =>
        change target = (source.1 + 1, source.2 + 1) at legal
        subst target
        exact ⟨.cons (.prepare _) (.cons (.commit _) (.nil _)), ⟨rfl, rfl⟩, rfl⟩

private theorem second_lawful :
    second.Lawful abstract middle relatedSecond observeAbstract observeMiddle := by
  constructor
  · intro source target state memory event initial legal
    change AbstractStep source event target at legal
    cases legal with
    | prepare count =>
        rcases initial with ⟨rfl, rfl⟩
        exact True.intro
    | commit count =>
        rcases initial with ⟨rfl, rfl⟩
        exact ⟨.stage _, ⟨.send _, True.intro⟩⟩
  · constructor
    intro source target state memory initial event legal
    change AbstractStep source event target at legal
    cases legal with
    | prepare count =>
        rcases initial with ⟨rfl, rfl⟩
        exact ⟨.nil _, ⟨rfl, rfl⟩, rfl⟩
    | commit count =>
        rcases initial with ⟨rfl, rfl⟩
        exact ⟨.cons (.stage _) (.cons (.send _) (.nil _)), ⟨rfl, rfl⟩, rfl⟩

private theorem third_lawful :
    third.Lawful middle finalSystem relatedThird observeMiddle observeFinal := by
  constructor
  · intro source target state memory event initial legal
    change MiddleStep source event target at legal
    cases legal with
    | stage count => exact True.intro
    | send count =>
        rcases initial with ⟨rfl, _⟩
        exact ⟨rfl, True.intro⟩
  · constructor
    intro source target state memory initial event legal
    change MiddleStep source event target at legal
    cases legal with
    | stage count =>
        rcases initial with ⟨rfl, _⟩
        exact ⟨.nil _, ⟨rfl, rfl⟩, rfl⟩
    | send count =>
        rcases initial with ⟨rfl, _⟩
        exact ⟨.cons rfl (.nil _), ⟨rfl, rfl⟩, rfl⟩

private abbrev TwoMemory := CompositionMemory (Nat × Bool) Nat (Nat × Bool)
private abbrev ThreeMemory := CompositionMemory (Nat × Bool) TwoMemory ThirdMemory

private def composed := (first.compose second).compose third
private def relatedComposite :=
  CompositionMemory.Related (CompositionMemory.Related related relatedSecond) relatedThird

private theorem composed_lawful :
    composed.Lawful concrete finalSystem relatedComposite observeConcrete observeFinal :=
  (first_lawful.compose second_lawful).compose third_lawful

private def initial : ThreeMemory :=
  ⟨(0, false), ⟨(0, false), 0, (0, false)⟩, ⟨(0, false), []⟩⟩

private def reached : ThreeMemory :=
  ⟨(1, false), ⟨(1, false), 1, (1, false)⟩, ⟨(1, false), [(0, true), (1, false)]⟩⟩

private def extended : ThreeMemory :=
  ⟨(2, false), ⟨(2, false), 2, (2, false)⟩,
    ⟨(2, false), [(0, true), (1, false), (1, true), (2, false)]⟩⟩

private def silent : Execution concrete (0, 0) (0, 1) := .cons .silent rfl (.nil _)
private def publication : Execution concrete (0, 0) (1, 1) := .cons .publish rfl (.nil _)
private def suffix : Execution concrete (1, 1) (2, 2) := .cons .publish rfl (.nil _)

/-- Each layer has a separate lawfulness witness, and the closed composite inherits one. -/
theorem layers_and_composite_lawful :
    first.Lawful concrete abstract related observeConcrete observeAbstract ∧
      second.Lawful abstract middle relatedSecond observeAbstract observeMiddle ∧
      third.Lawful middle finalSystem relatedThird observeMiddle observeFinal ∧
      composed.Lawful concrete finalSystem relatedComposite observeConcrete observeFinal :=
  ⟨first_lawful, second_lawful, third_lawful, composed_lawful⟩

/-- An empty second-layer reply advances memory; both later stored targets reach layer three. -/
theorem three_layers_process_each_target :
    (first.reply (0, 0) (0, false) 0 .publish (1, 1)).edges =
        [(.prepare, (0, true)), (.commit, (1, false))] ∧
      second.reply (0, false) (0, false) (0, false) .prepare (0, true) =
        ⟨[], (0, true)⟩ ∧
      (second.reply (0, true) (0, false) (0, true) .commit (1, false)).edges =
        [(.stage, (0, true)), (.send, (1, false))] ∧
      composed.run publication 0 initial = ⟨[(.deliver, 1)], reached⟩ ∧
      (composed.run publication 0 initial).memory.second.targets = [(0, true), (1, false)] :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- An empty first fragment retains every downstream state and memory. -/
theorem empty_first_fragment_advances_only_first_memory :
    (first.run silent (0, false) 0).edges = [] ∧
      composed.run silent 0 initial =
        ⟨[], ⟨initial.middle,
          ⟨initial.first.middle, 1, initial.first.second⟩, initial.second⟩⟩ :=
  ⟨rfl, rfl⟩

/-- A legal, nonempty invisible fragment still invokes the final selector on its stored target. -/
theorem invisible_intermediate_work_reaches_memory :
    RecordedEdges.Valid middle (0, false) [(MiddleEvent.stage, (0, true))] ∧
      (RecordedEdges.word [(MiddleEvent.stage, (0, true))]).flatMap observeMiddle = [] ∧
      third.runEdges (0, false) [(MiddleEvent.stage, (0, true))] 0 initial.second =
        ⟨[], ⟨(0, true), [(0, true)]⟩⟩ :=
  ⟨⟨.stage _, True.intro⟩, rfl, rfl⟩

/-- An actual suffix resumes the reached final state, both intermediate states and all memories. -/
theorem appended_suffix_resumes_reached_data :
    composed.run (publication.append suffix) 0 initial =
        (composed.run publication 0 initial).append
          (composed.run suffix
            (RecordedEdges.finish 0 (composed.run publication 0 initial).edges)
            (composed.run publication 0 initial).memory) ∧
      composed.run suffix 1 reached = ⟨[(.deliver, 2)], extended⟩ ∧
      composed.run (publication.append suffix) 0 initial =
        ⟨[(.deliver, 1), (.deliver, 2)], extended⟩ :=
  ⟨composed.run_append publication suffix 0 initial, rfl, rfl⟩

private def resetSecond : ThreeMemory :=
  ⟨reached.middle, ⟨reached.first.middle, reached.first.first, (0, false)⟩, reached.second⟩

/-- Retaining endpoints while resetting a reached component memory produces an invalid suffix. -/
theorem resetting_component_memory_is_rejected :
    ¬ relatedComposite (1, 1) 1 resetSecond ∧
      (composed.run suffix 1 resetSecond).edges = [(FinalEvent.deliver, 1)] ∧
      ¬ relatedComposite (2, 2)
        (RecordedEdges.finish 1 (composed.run suffix 1 resetSecond).edges)
        (composed.run suffix 1 resetSecond).memory := by
  refine ⟨?_, rfl, ?_⟩
  · intro impossible
    exact Nat.zero_ne_one (congrArg Prod.fst impossible.1.2.2)
  · intro impossible
    have bad : (1 : Nat) = 2 := congrArg Prod.fst impossible.1.2.1
    exact Nat.noConfusion (Nat.succ.inj bad)

/-- The general lawfulness theorem certifies the recorded composite run and its observations. -/
theorem composed_execution_certified :
    RecordedEdges.Valid finalSystem 0 [(FinalEvent.deliver, 1), (.deliver, 2)] ∧
      relatedComposite (2, 2) 2 extended ∧
      [ConcreteEvent.publish, .publish].flatMap observeConcrete =
        [FinalEvent.deliver, .deliver].flatMap observeFinal :=
  composed_lawful.run (publication.append suffix) (state := 0) (memory := initial)
    ⟨⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩, ⟨rfl, rfl⟩⟩

/-- Projection keeps the established matching fold, including its reached memory. -/
theorem composed_run_projects_to_existing_selector :
    (composed.run (publication.append suffix) 0 initial).toReply 0 =
      composed.toSelector.run (publication.append suffix) 0 initial :=
  composed.run_toSelector (publication.append suffix) 0 initial

/-- Three-layer composition is pointwise associative after the explicit memory reassociation. -/
theorem three_layer_composition_assoc (source target : Nat × Nat) (state : Nat)
    (memory : ThreeMemory) (event : ConcreteEvent) :
    FragmentReply.mapMemory CompositionMemory.reassociate
        (((first.compose second).compose third).reply source state memory event target) =
      (first.compose (second.compose third)).reply source state
        (CompositionMemory.reassociate memory) event target :=
  first.compose_assoc second third source state memory event target

private def branching : LTS Nat Unit where
  step source _ target :=
    (source = 0 ∧ (target = 1 ∨ target = 2)) ∨
      ((source = 1 ∨ source = 2) ∧ target = 3)

private def targetTrace : LTS (List Nat) Nat where
  step source event target := target = source ++ [event]

private def targetSelector : FragmentSelector Nat Unit (List Nat) Nat Unit where
  reply _ state memory _ target := ⟨[(target, state ++ [target])], memory⟩

private def oneRoute : RecordedEdges Nat Unit := [((), 1), ((), 3)]
private def twoRoute : RecordedEdges Nat Unit := [((), 2), ((), 3)]

private theorem oneRoute_legal : RecordedEdges.Valid branching 0 oneRoute :=
  ⟨Or.inl ⟨rfl, Or.inl rfl⟩, ⟨Or.inr ⟨Or.inl rfl, rfl⟩, True.intro⟩⟩

private theorem twoRoute_legal : RecordedEdges.Valid branching 0 twoRoute :=
  ⟨Or.inl ⟨rfl, Or.inr rfl⟩, ⟨Or.inr ⟨Or.inr rfl, rfl⟩, True.intro⟩⟩

private theorem target_selector_lawful :
    targetSelector.Lawful branching targetTrace (fun _ _ _ => True)
      (fun _ => ([] : List Unit)) (fun _ => []) := by
  constructor
  · intro _ _ _ _ _ _ _
    exact ⟨rfl, True.intro⟩
  · constructor
    intro _ _ _ _ _ _ _
    exact ⟨.cons rfl (.nil _), True.intro, rfl⟩

private theorem different_target_replies :
    targetSelector.runEdges 0 oneRoute [] () ≠ targetSelector.runEdges 0 twoRoute [] () := by
  intro equal
  have bad : (1 : Nat) = 2 :=
    congrArg (fun reply : FragmentReply (List Nat) Nat Unit =>
      (RecordedEdges.word reply.edges).headD 0) equal
  exact Nat.noConfusion (Nat.succ.inj bad)

/-- Equal words and final endpoints can hide legal intermediate targets that change selection. -/
theorem equal_words_and_endpoints_select_differently :
    targetSelector.Lawful branching targetTrace (fun _ _ _ => True)
        (fun _ => ([] : List Unit)) (fun _ => []) ∧
      RecordedEdges.Valid branching 0 oneRoute ∧
      RecordedEdges.Valid branching 0 twoRoute ∧
      RecordedEdges.word oneRoute = RecordedEdges.word twoRoute ∧
      RecordedEdges.finish 0 oneRoute = RecordedEdges.finish 0 twoRoute ∧
      targetSelector.runEdges 0 oneRoute [] () ≠ targetSelector.runEdges 0 twoRoute [] () :=
  ⟨target_selector_lawful, oneRoute_legal, twoRoute_legal, rfl, rfl, different_target_replies⟩

/-- Even for legal fragments, the erased word and endpoint cannot reconstruct the selected reply. -/
theorem word_and_endpoint_cannot_recover_selected_reply :
    ¬ ∃ recover : List Unit → Nat → FragmentReply (List Nat) Nat Unit,
      ∀ edges : RecordedEdges Nat Unit, RecordedEdges.Valid branching 0 edges →
        recover (RecordedEdges.word edges) (RecordedEdges.finish 0 edges) =
          targetSelector.runEdges 0 edges [] () := by
  rintro ⟨recover, computes⟩
  have one := computes oneRoute oneRoute_legal
  have two := computes twoRoute twoRoute_legal
  exact different_target_replies (one.symm.trans two)

end Minerva.Transition.CompositionExamples

/-- info: 'Minerva.Transition.CompositionExamples.layers_and_composite_lawful' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.CompositionExamples.layers_and_composite_lawful

/-- info: 'Minerva.Transition.CompositionExamples.three_layers_process_each_target' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.CompositionExamples.three_layers_process_each_target

/-- info: 'Minerva.Transition.CompositionExamples.empty_first_fragment_advances_only_first_memory' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.CompositionExamples.empty_first_fragment_advances_only_first_memory

/-- info: 'Minerva.Transition.CompositionExamples.invisible_intermediate_work_reaches_memory' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.CompositionExamples.invisible_intermediate_work_reaches_memory

/-- info: 'Minerva.Transition.CompositionExamples.appended_suffix_resumes_reached_data' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.CompositionExamples.appended_suffix_resumes_reached_data

/-- info: 'Minerva.Transition.CompositionExamples.resetting_component_memory_is_rejected' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.CompositionExamples.resetting_component_memory_is_rejected

/-- info: 'Minerva.Transition.CompositionExamples.composed_execution_certified' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.CompositionExamples.composed_execution_certified

/-- info: 'Minerva.Transition.CompositionExamples.composed_run_projects_to_existing_selector' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.CompositionExamples.composed_run_projects_to_existing_selector

/-- info: 'Minerva.Transition.CompositionExamples.three_layer_composition_assoc' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.CompositionExamples.three_layer_composition_assoc

/-- info: 'Minerva.Transition.CompositionExamples.equal_words_and_endpoints_select_differently' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.CompositionExamples.equal_words_and_endpoints_select_differently

/-- info: 'Minerva.Transition.CompositionExamples.word_and_endpoint_cannot_recover_selected_reply' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.CompositionExamples.word_and_endpoint_cannot_recover_selected_reply
