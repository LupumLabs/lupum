import Minerva.Process.Scoped.Concurrency
import Minerva.Process.Scoped.Offers

/-!
# Closed source regressions

The receiver discloses the received origin after allocating a fresh local name.
The two names remain distinct even though both occupy binder zero when created.
-/

namespace Minerva.Process.Scoped.Examples

def channel : Origin := ⟨0⟩
def sent : Origin := ⟨1⟩
def fresh : Origin := ⟨2⟩

def receiver : Process 2 := .restrict fresh (.output ⟨1⟩ 1 0 .zero)

def extrusion : Source where
  process := .restrict channel
    (.parallel (.restrict sent (.output ⟨0⟩ 1 0 .zero)) (.input ⟨0⟩ 0 receiver))
  prefixes_unique := by simp [Process.prefixes, receiver, Prefix.output.injEq]
  origins_unique := by simp [Process.origins, receiver, channel, sent, fresh]

def outer : Environment 2 := Environment.extend (Environment.extend Fin.elim0 channel) sent

def listener : Environment 1 := Environment.extend Fin.elim0 channel

def retained : State := ⟨0, {channel, sent}⟩

def delivered : State := (expose receiver (listener.extend sent)).merge retained

theorem extrusion_step : Step extrusion.initial (.communicate ⟨0⟩ ⟨0⟩) delivered := by
  convert Step.communicate ⟨0⟩ ⟨0⟩ (1 : Fin 2) 0 (0 : Fin 1) .zero receiver
    outer listener retained rfl using 1 <;>
    simp [extrusion, Source.initial, expose, State.merge, State.pending,
      delivered, retained, outer, listener, Environment.extend]

theorem payload_initially_private : ∀ i, listener i ≠ sent := by
  intro i
  fin_cases i
  decide

theorem extrusion_subject_and_payload :
    let env := (listener.extend sent).extend fresh
    env (1 : Fin 3) = sent ∧ env 0 = fresh ∧ env 1 ≠ env 0 := by decide

theorem extrusion_frontier :
    delivered.active = {Closure.output ⟨1⟩ (1 : Fin 3) 0 .zero
      ((listener.extend sent).extend fresh)} := by
  simp [delivered, receiver, expose, State.merge, State.pending, retained]

theorem extrusion_allocation_history : delivered.allocated = {fresh, channel, sent} := by
  simp [delivered, receiver, expose, State.merge, State.pending, retained, Multiset.cons_swap]

theorem extrusion_known : delivered.Known := extrusion_step.known extrusion.initial_known

theorem extrusion_atomic_replacement :
    Prefix.output ⟨0⟩ ∉ delivered.frontier ∧ Prefix.input ⟨0⟩ ∉ delivered.frontier ∧
      Prefix.output ⟨1⟩ ∈ delivered.frontier := by
  simp [State.frontier, extrusion_frontier, Closure.head]

def delayed : Source where
  process := .silent ⟨0⟩ (.restrict channel (.silent ⟨1⟩ .zero))
  prefixes_unique := by simp [Process.prefixes]
  origins_unique := by simp [Process.origins]

theorem delayed_allocation : delayed.initial.allocated = 0 ∧
    (expose (.restrict channel (.silent ⟨1⟩ .zero)) Fin.elim0).allocated = {channel} := by
  simp [delayed, Source.initial, expose, State.pending]

theorem silent_guard_required : ¬ ∃ state, Step delayed.initial (.silent ⟨1⟩) state := by
  rintro ⟨state, step⟩
  have member : Prefix.silent ⟨1⟩ ∈ delayed.initial.frontier :=
    step.consumed_active (by simp [Action.consumed])
  simp [delayed, Source.initial, expose, State.frontier, State.pending, Closure.head] at member

def allocationOrder : Source where
  process := .parallel (.silent ⟨0⟩ (.restrict channel (.silent ⟨2⟩ .zero)))
    (.silent ⟨1⟩ (.restrict sent (.silent ⟨3⟩ .zero)))
  prefixes_unique := by simp [Process.prefixes]
  origins_unique := by simp [Process.origins, channel, sent]

theorem allocation_orders : ∃ state,
    system.Path [.silent ⟨0⟩, .silent ⟨1⟩] allocationOrder.initial state ∧
      system.Path [.silent ⟨1⟩, .silent ⟨0⟩] allocationOrder.initial state ∧
      state.allocated = {channel, sent} := by
  let left : Process 0 := .restrict channel (.silent ⟨2⟩ .zero)
  let right : Process 0 := .restrict sent (.silent ⟨3⟩ .zero)
  let empty : State := ⟨0, 0⟩
  have paths := separated_paths (Step.silent ⟨0⟩ left Fin.elim0 empty)
    (Step.silent ⟨1⟩ right Fin.elim0 empty) empty
  refine ⟨(expose left Fin.elim0).merge (expose right Fin.elim0), ?_, ?_, ?_⟩
  · simpa [left, right, empty, allocationOrder, Source.initial, expose, State.pending, State.merge]
      using paths.1
  · simpa [left, right, empty, allocationOrder, Source.initial, expose, State.pending, State.merge]
      using paths.2
  · simp [left, right, expose, State.pending, State.merge]

def disclosureReceiver (id : OutputId) : Process 3 := .output id 0 0 .zero

def disclosures : Source where
  process := .restrict channel (.restrict sent
    (.parallel
      (.parallel (.output ⟨0⟩ 1 0 .zero) (.input ⟨0⟩ 1 (disclosureReceiver ⟨2⟩)))
      (.parallel (.output ⟨1⟩ 1 0 .zero) (.input ⟨1⟩ 1 (disclosureReceiver ⟨3⟩)))))
  prefixes_unique := by
    simp [Process.prefixes, disclosureReceiver]
  origins_unique := by simp [Process.origins, disclosureReceiver, channel, sent]

def disclosed : State :=
  ⟨{Closure.output ⟨2⟩ (0 : Fin 3) 0 .zero (outer.extend sent),
    Closure.output ⟨3⟩ (0 : Fin 3) 0 .zero (outer.extend sent)}, {channel, sent}⟩

theorem correlated_disclosure :
    system.Path [.communicate ⟨0⟩ ⟨0⟩, .communicate ⟨1⟩ ⟨1⟩] disclosures.initial disclosed ∧
      system.Path [.communicate ⟨1⟩ ⟨1⟩, .communicate ⟨0⟩ ⟨0⟩] disclosures.initial disclosed ∧
      (outer.extend sent) 0 = sent := by
  let empty : State := ⟨0, 0⟩
  have first := Step.communicate ⟨0⟩ ⟨0⟩ (1 : Fin 2) 0 (1 : Fin 2) .zero
    (disclosureReceiver ⟨2⟩) outer outer empty rfl
  have second := Step.communicate ⟨1⟩ ⟨1⟩ (1 : Fin 2) 0 (1 : Fin 2) .zero
    (disclosureReceiver ⟨3⟩) outer outer empty rfl
  have paths := separated_paths first second retained
  refine ⟨?_, ?_, rfl⟩
  · simpa [empty, disclosures, disclosed, disclosureReceiver, retained, Source.initial,
      expose, State.pending, State.merge, outer, Environment.extend] using paths.1
  · simpa [empty, disclosures, disclosed, disclosureReceiver, retained, Source.initial,
      expose, State.pending, State.merge, outer, Environment.extend] using paths.2

def guardedPair : Source where
  process := .restrict channel (.input ⟨0⟩ 0 (.output ⟨0⟩ 1 0 .zero))
  prefixes_unique := by simp [Process.prefixes]
  origins_unique := by simp [Process.origins]

theorem guarded_pair_blocked : guardedPair.initial.readiness = .blocked := by decide

def distinctChannels : Source where
  process := .parallel (.restrict channel (.output ⟨0⟩ 0 0 .zero))
    (.restrict sent (.input ⟨0⟩ 0 .zero))
  prefixes_unique := by simp [Process.prefixes]
  origins_unique := by simp [Process.origins, channel, sent]

theorem distinct_channels_blocked : distinctChannels.initial.readiness = .blocked := by decide

def senderOnly : State := expose (.output ⟨0⟩ 0 0 .zero : Process 1) listener

def receiverOnly : State := expose (.input ⟨0⟩ 0 .zero : Process 1) listener

theorem complementary_components :
    senderOnly.readiness = .blocked ∧ receiverOnly.readiness = .blocked ∧
      (senderOnly.merge receiverOnly).readiness = .enabled := by decide

theorem duplicate_offer_readiness :
    (senderOnly.merge senderOnly).offers = senderOnly.offers ∧
      (senderOnly.merge senderOnly).readiness = .blocked := by decide

def matchedPair : Source where
  process := .restrict channel
    (.parallel (.output ⟨0⟩ 0 0 .zero) (.input ⟨0⟩ 0 .zero))
  prefixes_unique := by simp [Process.prefixes]
  origins_unique := by simp [Process.origins]

def waitingPair : Source where
  process := .restrict channel
    (.parallel (.output ⟨0⟩ 0 0 .zero) (.input ⟨0⟩ 0 (.input ⟨1⟩ 0 .zero)))
  prefixes_unique := by simp [Process.prefixes]
  origins_unique := by simp [Process.origins]

def completed : State := ⟨0, {channel}⟩

def waiting : State :=
  (expose (.input ⟨1⟩ 0 .zero : Process 2) (listener.extend channel)).merge completed

theorem matched_pair_step : Step matchedPair.initial (.communicate ⟨0⟩ ⟨0⟩) completed := by
  convert Step.communicate ⟨0⟩ ⟨0⟩ (0 : Fin 1) 0 (0 : Fin 1) .zero .zero
    listener listener completed rfl using 1 <;>
    simp [matchedPair, Source.initial, expose, State.merge, State.pending, listener, completed]

theorem waiting_pair_step : Step waitingPair.initial (.communicate ⟨0⟩ ⟨0⟩) waiting := by
  convert Step.communicate ⟨0⟩ ⟨0⟩ (0 : Fin 1) 0 (0 : Fin 1) .zero (.input ⟨1⟩ 0 .zero)
    listener listener completed rfl using 1 <;>
    simp [waitingPair, Source.initial, expose, State.merge, State.pending, listener,
      Environment.extend, completed, waiting]

/-- Equal current offers cannot determine the continuation's progress. -/
theorem offers_do_not_determine_next_readiness :
    matchedPair.initial.offers = waitingPair.initial.offers ∧
      completed.readiness = .finished ∧ waiting.readiness = .blocked := by decide

end Minerva.Process.Scoped.Examples

/-- info: 'Minerva.Process.Scoped.Examples.extrusion_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Examples.extrusion_step

/-- info: 'Minerva.Process.Scoped.Examples.extrusion_subject_and_payload' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Examples.extrusion_subject_and_payload

/-- info: 'Minerva.Process.Scoped.Examples.extrusion_frontier' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Examples.extrusion_frontier

/-- info: 'Minerva.Process.Scoped.Examples.extrusion_allocation_history' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Examples.extrusion_allocation_history

/-- info: 'Minerva.Process.Scoped.Examples.extrusion_known' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Examples.extrusion_known

/-- info: 'Minerva.Process.Scoped.Examples.extrusion_atomic_replacement' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Examples.extrusion_atomic_replacement

/-- info: 'Minerva.Process.Scoped.Examples.delayed_allocation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Examples.delayed_allocation

/-- info: 'Minerva.Process.Scoped.Examples.silent_guard_required' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Examples.silent_guard_required

/-- info: 'Minerva.Process.Scoped.Examples.allocation_orders' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Examples.allocation_orders

/-- info: 'Minerva.Process.Scoped.Examples.correlated_disclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Examples.correlated_disclosure

/-- info: 'Minerva.Process.Scoped.Examples.payload_initially_private' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Examples.payload_initially_private

/-- info: 'Minerva.Process.Scoped.Examples.guarded_pair_blocked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Examples.guarded_pair_blocked

/-- info: 'Minerva.Process.Scoped.Examples.distinct_channels_blocked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Examples.distinct_channels_blocked

/-- info: 'Minerva.Process.Scoped.Examples.complementary_components' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Examples.complementary_components

/-- info: 'Minerva.Process.Scoped.Examples.duplicate_offer_readiness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Examples.duplicate_offer_readiness

/-- info: 'Minerva.Process.Scoped.Examples.matched_pair_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Examples.matched_pair_step

/-- info: 'Minerva.Process.Scoped.Examples.waiting_pair_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Examples.waiting_pair_step

/--
info: 'Minerva.Process.Scoped.Examples.offers_do_not_determine_next_readiness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Examples.offers_do_not_determine_next_readiness
