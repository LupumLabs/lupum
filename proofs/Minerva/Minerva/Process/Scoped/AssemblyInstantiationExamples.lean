import Minerva.Process.Scoped.AssemblyInstantiation

/-!
# Canonical interface instantiation regressions

Different formal arities share aliased public parameters. Two cross events expose
private restrictions and forward a newly received private origin without capture.
Controls retain omitted public allocations, reject dormant collisions, and keep
origin identification and unused environment knowledge outside correspondence.
-/

namespace Minerva.Process.Scoped.AssemblyInstantiationExamples

private def channel : Origin := ⟨0⟩
private def payload : Origin := ⟨1⟩
private def componentFresh : Origin := ⟨2⟩
private def peerFresh : Origin := ⟨3⟩
private def dormantFresh : Origin := ⟨4⟩
private def unusedPublic : Origin := ⟨5⟩
private def unknown : Origin := ⟨6⟩

private def pub : Environment 2 :=
  (Environment.extend Fin.elim0 payload).extend channel

private theorem public_inventory : Assembly.publicOrigins pub = {channel, payload} := rfl

private def componentMap : Fin 3 → Fin 2 :=
  Fin.cases 0 (Fin.cases 1 (Fin.cases 0 Fin.elim0))

private def peerMap : Fin 1 → Fin 2 := fun _ => 0

private def componentEnvironment : Environment 3 := pub ∘ componentMap
private def peerEnvironment : Environment 1 := pub ∘ peerMap

private def componentReply : Process 5 :=
  .restrict dormantFresh (.output ⟨2⟩ 3 1 .zero)

private def componentContinuation : Process 3 :=
  .restrict componentFresh (.input ⟨1⟩ 2 componentReply)

private def peerContinuation : Process 2 :=
  .restrict peerFresh (.output ⟨1⟩ 1 0 .zero)

private def component : Process 3 := .output ⟨0⟩ 2 1 componentContinuation
private def peer : Process 1 := .input ⟨0⟩ 0 peerContinuation

private theorem admitted :
    Assembly.Valid pub (component.substitute componentMap) (peer.substitute peerMap) := by decide

private def assembled : Source :=
  Assembly.source pub (component.substitute componentMap) (peer.substitute peerMap) admitted

private def initial : Zipper.Cut :=
  AssemblyInstantiation.initialCut pub component peer componentMap peerMap

private def delivered : Zipper.Cut where
  component := (expose componentContinuation componentEnvironment).active
  peer := (expose peerContinuation (peerEnvironment.extend payload)).active
  allocated := (expose componentContinuation componentEnvironment).allocated +
    (expose peerContinuation (peerEnvironment.extend payload)).allocated + initial.allocated

private def relayed : Zipper.Cut where
  component := (expose componentReply
    ((componentEnvironment.extend componentFresh).extend peerFresh)).active
  peer := 0
  allocated := (expose componentReply
    ((componentEnvironment.extend componentFresh).extend peerFresh)).allocated + delivered.allocated

private def events : List Zipper.Event :=
  [.send ⟨0⟩ ⟨0⟩ channel payload, .receive ⟨1⟩ ⟨1⟩ payload peerFresh]

private theorem first_step :
    Zipper.Step initial (.send ⟨0⟩ ⟨0⟩ channel payload) delivered := by
  have subject : pub (componentMap (2 : Fin 3)) = channel := rfl
  have value : pub (componentMap (1 : Fin 3)) = payload := rfl
  simpa [initial, AssemblyInstantiation.initialCut, component, peer, delivered,
    componentEnvironment, peerEnvironment, expose, State.pending, subject, value] using
    Zipper.Step.send ⟨0⟩ ⟨0⟩ (2 : Fin 3) 1 (0 : Fin 1)
      componentContinuation peerContinuation componentEnvironment peerEnvironment
      0 0 (Assembly.publicOrigins pub) rfl

private theorem second_step :
    Zipper.Step delivered (.receive ⟨1⟩ ⟨1⟩ payload peerFresh) relayed := by
  have subject : ((peerEnvironment.extend payload).extend peerFresh) (1 : Fin 3) = payload := rfl
  have value : ((peerEnvironment.extend payload).extend peerFresh) (0 : Fin 3) = peerFresh := rfl
  simpa [delivered, relayed, componentContinuation, peerContinuation, expose,
    State.pending, subject, value] using
    Zipper.Step.receive ⟨1⟩ ⟨1⟩ (1 : Fin 3) 0 (2 : Fin 4) .zero componentReply
      ((peerEnvironment.extend payload).extend peerFresh)
      (componentEnvironment.extend componentFresh) 0 0 delivered.allocated rfl

private theorem exchange_path : Zipper.system.Path events initial relayed :=
  .cons first_step (.cons second_step (.nil _))

private theorem delivered_inventory :
    delivered.allocated = {channel, payload, componentFresh, peerFresh} := by
  simp only [delivered, initial, AssemblyInstantiation.initialCut, component, peer,
    componentContinuation, peerContinuation, expose, State.pending, public_inventory,
    ← Multiset.singleton_add, add_zero]
  decide

private theorem relayed_inventory :
    relayed.allocated = {channel, payload, componentFresh, peerFresh, dormantFresh} := by
  simp only [relayed, componentReply, expose, State.pending, delivered_inventory,
    ← Multiset.singleton_add, add_zero]
  decide

private def omittedPub : Environment 3 :=
  ((Environment.extend Fin.elim0 unusedPublic).extend payload).extend channel

private def omittedMap : Fin 1 → Fin 3 := fun _ => 0
private def omittedComponent : Process 1 := .silent ⟨10⟩ .zero
private def omittedPeer : Process 1 := .input ⟨10⟩ 0 .zero

private theorem omitted_admitted : Assembly.Valid omittedPub
    (omittedComponent.substitute omittedMap) (omittedPeer.substitute omittedMap) := by decide

private def omittedInitial : Zipper.Cut :=
  AssemblyInstantiation.initialCut omittedPub omittedComponent omittedPeer omittedMap omittedMap

private def omittedSource : Source := Assembly.source omittedPub
  (omittedComponent.substitute omittedMap) (omittedPeer.substitute omittedMap) omitted_admitted

private def emptyComponent : Process 0 := .silent ⟨12⟩ .zero
private def emptyPeer : Process 0 := .zero
private def emptyMap : Fin 0 → Fin 0 := Fin.elim0
private def emptyPublic : Environment 0 := Fin.elim0

private def emptyInitial : Zipper.Cut :=
  AssemblyInstantiation.initialCut emptyPublic emptyComponent emptyPeer emptyMap emptyMap

private def pair : Process 2 :=
  .parallel (.output ⟨20⟩ 0 1 .zero) (.input ⟨20⟩ 1 .zero)
private def collapse : Fin 2 → Fin 1 := fun _ => 0
private def mergedPublic : Environment 1 := Environment.extend Fin.elim0 channel

private def unknownEnvironment : Environment 1 := Environment.extend Fin.elim0 unknown

private def knownCut : Zipper.Cut :=
  ⟨{.silent ⟨30⟩ (.zero : Process 0) Fin.elim0}, 0, {channel}⟩

private def unknownCut : Zipper.Cut :=
  ⟨{.silent ⟨30⟩ (.zero : Process 1) unknownEnvironment}, 0, {channel}⟩

theorem aliased_parameters_with_different_arities_admitted :
    ¬Function.Injective componentMap ∧
      componentMap (0 : Fin 3) = componentMap 2 ∧ (0 : Fin 3) ≠ 2 ∧
      componentEnvironment (0 : Fin 3) = componentEnvironment 2 ∧
      Assembly.Valid pub (component.substitute componentMap) (peer.substitute peerMap) :=
  ⟨by decide, rfl, by decide, rfl, admitted⟩

theorem first_exchange_allocates_both_private_continuations :
    Zipper.Step initial (.send ⟨0⟩ ⟨0⟩ channel payload) delivered ∧
      delivered.allocated = {channel, payload, componentFresh, peerFresh} ∧
      delivered.allocated.card = 4 := by
  refine ⟨first_step, delivered_inventory, ?_⟩
  rw [delivered_inventory]
  rfl

theorem two_events_forward_public_then_private_payloads :
    Zipper.system.Path
      [.send ⟨0⟩ ⟨0⟩ channel payload, .receive ⟨1⟩ ⟨1⟩ payload peerFresh]
      initial relayed := exchange_path

theorem private_reply_scope_indices_avoid_capture :
    relayed.component = {.output ⟨2⟩ (3 : Fin 6) 1 .zero
      (((componentEnvironment.extend componentFresh).extend peerFresh).extend dormantFresh)} ∧
      relayed.peer = 0 ∧
      (componentEnvironment.extend componentFresh) (2 : Fin 4) = payload ∧
      ((peerEnvironment.extend payload).extend peerFresh) (1 : Fin 3) = payload ∧
      ((peerEnvironment.extend payload).extend peerFresh) (0 : Fin 3) = peerFresh ∧
      (((componentEnvironment.extend componentFresh).extend peerFresh).extend dormantFresh)
        (0 : Fin 6) = dormantFresh ∧
      (((componentEnvironment.extend componentFresh).extend peerFresh).extend dormantFresh)
        (1 : Fin 6) = peerFresh ∧
      (((componentEnvironment.extend componentFresh).extend peerFresh).extend dormantFresh)
        (2 : Fin 6) = componentFresh ∧
      (((componentEnvironment.extend componentFresh).extend peerFresh).extend dormantFresh)
        (3 : Fin 6) = channel ∧
      (((componentEnvironment.extend componentFresh).extend peerFresh).extend dormantFresh)
        (4 : Fin 6) = payload ∧
      (((componentEnvironment.extend componentFresh).extend peerFresh).extend dormantFresh)
        (5 : Fin 6) = channel :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem two_exchange_history_counts_each_origin_once :
    relayed.allocated = {channel, payload, componentFresh, peerFresh, dormantFresh} ∧
      relayed.allocated.card = 5 ∧ relayed.allocated.Nodup := by
  refine ⟨relayed_inventory, ?_, AssemblyInstantiation.run_allocated_unique admitted exchange_path⟩
  rw [relayed_inventory]
  rfl

theorem normalized_history_preserves_direction_and_payloads :
    ∃ next, Zipper.system.Path events
      (Assembly.initialCut pub (component.substitute componentMap) (peer.substitute peerMap)) next ∧
      Zipper.Cut.Corresponds relayed next ∧
      next.allocated = {channel, payload, componentFresh, peerFresh, dormantFresh} := by
  obtain ⟨next, path, related⟩ :=
    (AssemblyInstantiation.initial_corresponds pub component peer componentMap peerMap).path exchange_path
  refine ⟨next, path, related, ?_⟩
  rw [← related.2.2]
  exact relayed_inventory

theorem source_and_original_runs_establish_knowledge :
    relayed.erase.Known ∧
      ∃ next : Zipper.Cut, system.Path (events.map Zipper.Event.action) assembled.initial next.erase ∧
        next.erase.Known ∧ State.Corresponds relayed.erase next.erase ∧ next.allocated.Nodup := by
  obtain ⟨next, path, related⟩ :=
    AssemblyInstantiation.path_to_source pub component peer componentMap peerMap admitted exchange_path
  refine ⟨AssemblyInstantiation.run_known exchange_path, next, path,
    assembled.run_known path, related.erase, ?_⟩
  exact (assembled.run_invariants path).2.2.2.2.1

theorem omitted_public_entries_allocated_and_known_once :
    omittedInitial.allocated = {channel, payload, unusedPublic} ∧
      omittedInitial.allocated.card = 3 ∧ omittedInitial.erase.Known ∧
      omittedSource.initial.Known :=
  ⟨rfl, rfl, AssemblyInstantiation.initial_known omittedPub omittedComponent omittedPeer
    omittedMap omittedMap, omittedSource.initial_known⟩

theorem collision_with_omitted_public_origin_refused :
    ¬Assembly.Valid omittedPub
      ((.silent ⟨11⟩ (.restrict unusedPublic .zero) : Process 1).substitute omittedMap)
      ((.zero : Process 1).substitute omittedMap) := by decide

theorem zero_formal_interfaces_have_no_spurious_allocations :
    emptyInitial.allocated = 0 ∧ emptyInitial.erase.Known ∧
      Zipper.Step emptyInitial (.component (.silent ⟨12⟩)) ⟨0, 0, 0⟩ ∧
      Assembly.Valid emptyPublic (emptyComponent.substitute emptyMap)
        (emptyPeer.substitute emptyMap) := by
  refine ⟨rfl, AssemblyInstantiation.initial_known emptyPublic emptyComponent emptyPeer
    emptyMap emptyMap, ?_, by decide⟩
  have step : Step ⟨emptyInitial.component, emptyInitial.allocated⟩ (.silent ⟨12⟩) ⟨0, 0⟩ := by
    simpa [emptyInitial, AssemblyInstantiation.initialCut, emptyComponent, emptyPeer,
      expose, State.pending, State.merge, Assembly.publicOrigins, emptyPublic] using
      Step.silent ⟨12⟩ (.zero : Process 0) (emptyPublic ∘ emptyMap) ⟨0, 0⟩
  exact Zipper.Step.component (before := emptyInitial) (next := ⟨0, 0⟩) step

theorem arbitrary_origin_identification_changes_readiness :
    (expose pair pub).readiness = .blocked ∧
      (expose (pair.substitute collapse) mergedPublic).readiness = .enabled ∧
      ¬State.Corresponds (expose pair pub) (expose (pair.substitute collapse) mergedPublic) := by
  have blocked : (expose pair pub).readiness = .blocked := by decide
  have enabled : (expose (pair.substitute collapse) mergedPublic).readiness = .enabled := by decide
  refine ⟨blocked, enabled, ?_⟩
  intro related
  have equal := related.readiness
  rw [blocked, enabled] at equal
  cases equal

theorem correspondence_does_not_transport_unused_environment_knowledge :
    Zipper.Cut.Corresponds knownCut unknownCut ∧ knownCut.erase.Known ∧
      ¬unknownCut.erase.Known := by
  refine ⟨⟨Multiset.Rel.cons (.silent ⟨30⟩ (.zero _ _)) .zero, .zero, rfl⟩, ?_, ?_⟩
  · intro closure member
    have equation : closure = .silent ⟨30⟩ (.zero : Process 0) Fin.elim0 := by
      simpa [knownCut, Zipper.Cut.erase] using member
    subst closure
    exact fun i => Fin.elim0 i
  · intro known
    have member : Closure.silent ⟨30⟩ (.zero : Process 1) unknownEnvironment ∈
        unknownCut.erase.active := by simp [unknownCut, Zipper.Cut.erase]
    have allocated := known _ member (0 : Fin 1)
    exact (show unknown ∉ ({channel} : Multiset Origin) from by decide) allocated

end Minerva.Process.Scoped.AssemblyInstantiationExamples

/--
info: 'Minerva.Process.Scoped.AssemblyInstantiationExamples.aliased_parameters_with_different_arities_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AssemblyInstantiationExamples.aliased_parameters_with_different_arities_admitted

/--
info: 'Minerva.Process.Scoped.AssemblyInstantiationExamples.first_exchange_allocates_both_private_continuations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AssemblyInstantiationExamples.first_exchange_allocates_both_private_continuations

/--
info: 'Minerva.Process.Scoped.AssemblyInstantiationExamples.two_events_forward_public_then_private_payloads' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AssemblyInstantiationExamples.two_events_forward_public_then_private_payloads

/--
info: 'Minerva.Process.Scoped.AssemblyInstantiationExamples.private_reply_scope_indices_avoid_capture' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AssemblyInstantiationExamples.private_reply_scope_indices_avoid_capture

/--
info: 'Minerva.Process.Scoped.AssemblyInstantiationExamples.two_exchange_history_counts_each_origin_once' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AssemblyInstantiationExamples.two_exchange_history_counts_each_origin_once

/--
info: 'Minerva.Process.Scoped.AssemblyInstantiationExamples.normalized_history_preserves_direction_and_payloads' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AssemblyInstantiationExamples.normalized_history_preserves_direction_and_payloads

/--
info: 'Minerva.Process.Scoped.AssemblyInstantiationExamples.source_and_original_runs_establish_knowledge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AssemblyInstantiationExamples.source_and_original_runs_establish_knowledge

/--
info: 'Minerva.Process.Scoped.AssemblyInstantiationExamples.omitted_public_entries_allocated_and_known_once' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AssemblyInstantiationExamples.omitted_public_entries_allocated_and_known_once

/--
info: 'Minerva.Process.Scoped.AssemblyInstantiationExamples.collision_with_omitted_public_origin_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AssemblyInstantiationExamples.collision_with_omitted_public_origin_refused

/--
info: 'Minerva.Process.Scoped.AssemblyInstantiationExamples.zero_formal_interfaces_have_no_spurious_allocations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AssemblyInstantiationExamples.zero_formal_interfaces_have_no_spurious_allocations

/--
info: 'Minerva.Process.Scoped.AssemblyInstantiationExamples.arbitrary_origin_identification_changes_readiness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AssemblyInstantiationExamples.arbitrary_origin_identification_changes_readiness

/--
info: 'Minerva.Process.Scoped.AssemblyInstantiationExamples.correspondence_does_not_transport_unused_environment_knowledge' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AssemblyInstantiationExamples.correspondence_does_not_transport_unused_environment_knowledge
