import Minerva.Process.Scoped.CompletionLedger
import Minerva.Process.Scoped.AssemblyInstantiation

/-!
# Checked completion-port regressions

Protected subjects require their designated occurrences. Payload identities may
be copied, while arbitrary received subjects and dormant syntax remain checked.
The accepted contexts keep raw competition and private exposure; admission alone
does not make a guarded completion producer progress.
-/

namespace Minerva.Process.Scoped.CompletionExamples

open Completion

private def completionOrigin : Origin := ⟨0⟩
private def ordinaryOrigin : Origin := ⟨1⟩
private def freshOrigin : Origin := ⟨2⟩

private def pub : Environment 2 :=
  (Environment.extend Fin.elim0 ordinaryOrigin).extend completionOrigin

private def port : Port := ⟨completionOrigin, ⟨0⟩, ⟨0⟩⟩
private def ports : Ports 1 := fun _ => port

private def sender : Process 2 := .output ⟨0⟩ 0 0 .zero
private def copied : Process 3 :=
  .parallel (.output ⟨10⟩ 2 0 .zero) (.output ⟨11⟩ 2 0 .zero)
private def receiver : Process 2 := .input ⟨0⟩ 0 copied

private theorem shared_admitted : Assembly.Valid pub sender receiver := by decide
private def sharedSource : Source := Assembly.source pub sender receiver shared_admitted
private def sharedInitial : Zipper.Cut := Assembly.initialCut pub sender receiver
private def sharedAfter : Zipper.Cut :=
  ⟨0, (expose copied (pub.extend completionOrigin)).active, sharedInitial.allocated⟩

private theorem shared_step :
    Zipper.Step sharedInitial (.send ⟨0⟩ ⟨0⟩ completionOrigin completionOrigin) sharedAfter := by
  simpa [sharedInitial, sharedAfter, Assembly.initialCut, sender, receiver, copied,
    expose, State.pending, State.merge, pub, Environment.extend] using
    Zipper.Step.send ⟨0⟩ ⟨0⟩ (0 : Fin 2) 0 (0 : Fin 2) .zero copied
      pub pub 0 0 (Assembly.publicOrigins pub) rfl

private theorem shared_path :
    Zipper.system.Path [.send ⟨0⟩ ⟨0⟩ completionOrigin completionOrigin] sharedInitial sharedAfter :=
  .cons shared_step (.nil _)

private theorem shared_valid : Valid ports sharedSource := by decide
private theorem shared_initial_erasure : sharedInitial.erase = sharedSource.initial :=
  (Assembly.source_initial pub sender receiver shared_admitted).symm
private theorem shared_raw_path :
    system.Path [.communicate ⟨0⟩ ⟨0⟩] sharedSource.initial sharedAfter.erase := by
  have path := Zipper.erase_path shared_path
  rw [shared_initial_erasure] at path
  exact path

private def canonicalPorts : Ports 2 :=
  Fin.cases port (Fin.cases ⟨ordinaryOrigin, ⟨1⟩, ⟨1⟩⟩ Fin.elim0)
private def exactPair : Process 2 :=
  .parallel
    (.parallel (.output ⟨0⟩ 0 0 .zero) (.input ⟨0⟩ 0 .zero))
    (.parallel (.output ⟨1⟩ 1 1 .zero) (.input ⟨1⟩ 1 .zero))
private def swappedPair : Process 2 :=
  .parallel
    (.parallel (.output ⟨0⟩ 1 0 .zero) (.input ⟨0⟩ 1 .zero))
    (.parallel (.output ⟨1⟩ 0 1 .zero) (.input ⟨1⟩ 0 .zero))
private def exactSource : Source :=
  Assembly.source pub exactPair .zero (by decide)
private def swappedSource : Source :=
  Assembly.source pub swappedPair .zero (by decide)

private def aliasMap : Fin 3 → Fin 2 :=
  Fin.cases 0 (Fin.cases 1 (Fin.cases 0 Fin.elim0))
private def singletonMap : Fin 1 → Fin 2 := fun _ => 0
private def extraSender : Process 3 :=
  .parallel (.output ⟨0⟩ 0 0 .zero) (.output ⟨20⟩ 2 0 .zero)
private def singleReceiver : Process 1 := .input ⟨0⟩ 0 .zero
private def extraProducerSource : Source :=
  Assembly.source pub (extraSender.substitute aliasMap)
    (singleReceiver.substitute singletonMap) (by decide)
private def singleSender : Process 1 := .output ⟨0⟩ 0 0 .zero
private def extraReceiver : Process 3 :=
  .parallel (.input ⟨0⟩ 0 .zero) (.input ⟨20⟩ 2 .zero)
private def extraConsumerSource : Source :=
  Assembly.source pub (singleSender.substitute singletonMap)
    (extraReceiver.substitute aliasMap) (by decide)

private def duplicatePorts : Ports 2 := fun _ => port
private def reusedProducerPorts : Ports 2 :=
  Fin.cases port (Fin.cases ⟨ordinaryOrigin, ⟨0⟩, ⟨1⟩⟩ Fin.elim0)
private def reusedConsumerPorts : Ports 2 :=
  Fin.cases port (Fin.cases ⟨ordinaryOrigin, ⟨1⟩, ⟨0⟩⟩ Fin.elim0)
private def unrelatedSender : Process 2 := .output ⟨0⟩ 1 0 .zero
private def unrelatedReceiver : Process 2 := .input ⟨0⟩ 1 .zero
private def unrelatedSource : Source :=
  Assembly.source pub unrelatedSender unrelatedReceiver (by decide)
private def unrelatedAfter : State := ⟨0, Assembly.publicOrigins pub⟩

private theorem unrelated_step :
    Step unrelatedSource.initial (.communicate ⟨0⟩ ⟨0⟩) unrelatedAfter := by
  rw [unrelatedSource, Assembly.source_initial]
  simpa [Assembly.initialCut, Zipper.Cut.erase, unrelatedSender, unrelatedReceiver,
    unrelatedAfter, expose, State.pending, State.merge] using
    Step.communicate ⟨0⟩ ⟨0⟩ (1 : Fin 2) 0 (1 : Fin 2) .zero .zero pub pub
      ⟨0, Assembly.publicOrigins pub⟩ rfl

private def receivedReceiver : Process 2 := .input ⟨30⟩ 1 (.input ⟨0⟩ 0 .zero)
private def dormantReceiver : Process 2 :=
  .input ⟨30⟩ 1 (.silent ⟨30⟩ (.restrict freshOrigin (.input ⟨0⟩ 1 .zero)))
private def receivedSource : Source :=
  Assembly.source pub sender receivedReceiver (by decide)
private def dormantSource : Source :=
  Assembly.source pub sender dormantReceiver (by decide)

private def raceSender : Process 2 :=
  .parallel sender
    (.parallel (.output ⟨40⟩ 1 0 .zero) (.output ⟨41⟩ 1 1 .zero))
private def raceContinuation : Process 3 :=
  .silent ⟨40⟩ (.restrict freshOrigin (.output ⟨42⟩ 3 1 .zero))
private def raceReceiver : Process 2 :=
  .parallel (.input ⟨0⟩ 0 .zero) (.input ⟨40⟩ 1 raceContinuation)
private def raceSource : Source :=
  Assembly.source pub raceSender raceReceiver (by decide)
private def raceInitial : Zipper.Cut := Assembly.initialCut pub raceSender raceReceiver
private def firstRemainder : Process 2 := .output ⟨41⟩ 1 1 .zero
private def secondRemainder : Process 2 := .output ⟨40⟩ 1 0 .zero
private def reply : Process 3 := .restrict freshOrigin (.output ⟨42⟩ 3 1 .zero)

private def raceDelivered (remaining : Process 2) (value : Origin) : Zipper.Cut :=
  ⟨(expose (.parallel sender remaining) pub).active,
    (expose raceContinuation (pub.extend value)).active +
      (expose (.input ⟨0⟩ 0 .zero) pub).active,
    raceInitial.allocated⟩

private def raceReplied (remaining : Process 2) (value : Origin) : Zipper.Cut :=
  ⟨(raceDelivered remaining value).component,
    (expose reply (pub.extend value)).active + (expose (.input ⟨0⟩ 0 .zero) pub).active,
    (expose reply (pub.extend value)).allocated + raceInitial.allocated⟩

private theorem first_race_step :
    Zipper.Step raceInitial (.send ⟨40⟩ ⟨40⟩ ordinaryOrigin completionOrigin)
      (raceDelivered firstRemainder completionOrigin) := by
  have subject : pub (1 : Fin 2) = ordinaryOrigin := rfl
  have payload : pub (0 : Fin 2) = completionOrigin := rfl
  simpa [raceInitial, Assembly.initialCut, raceSender, raceReceiver, raceDelivered,
    sender, firstRemainder, raceContinuation, expose, State.pending, State.merge,
    subject, payload, ← Multiset.singleton_add, add_comm, add_left_comm, add_assoc] using
    Zipper.Step.send ⟨40⟩ ⟨40⟩ (1 : Fin 2) 0 (1 : Fin 2) .zero raceContinuation pub pub
      (expose (.parallel sender firstRemainder) pub).active
      (expose (.input ⟨0⟩ 0 .zero) pub).active (Assembly.publicOrigins pub) rfl

private theorem second_race_step :
    Zipper.Step raceInitial (.send ⟨41⟩ ⟨40⟩ ordinaryOrigin ordinaryOrigin)
      (raceDelivered secondRemainder ordinaryOrigin) := by
  have subject : pub (1 : Fin 2) = ordinaryOrigin := rfl
  simpa [raceInitial, Assembly.initialCut, raceSender, raceReceiver, raceDelivered,
    sender, secondRemainder, raceContinuation, expose, State.pending, State.merge,
    subject, ← Multiset.singleton_add, add_comm, add_left_comm, add_assoc] using
    Zipper.Step.send ⟨41⟩ ⟨40⟩ (1 : Fin 2) 1 (1 : Fin 2) .zero raceContinuation pub pub
      (expose (.parallel sender secondRemainder) pub).active
      (expose (.input ⟨0⟩ 0 .zero) pub).active (Assembly.publicOrigins pub) rfl

private theorem race_silent_step (remaining : Process 2) (value : Origin) :
    Zipper.Step (raceDelivered remaining value) (.peer (.silent ⟨40⟩))
      (raceReplied remaining value) := by
  have step : Step
      ⟨(raceDelivered remaining value).peer, (raceDelivered remaining value).allocated⟩
      (.silent ⟨40⟩)
      ⟨(raceReplied remaining value).peer, (raceReplied remaining value).allocated⟩ := by
    simpa [raceDelivered, raceReplied, raceContinuation, reply, expose,
      State.pending, State.merge] using
      Step.silent ⟨40⟩ reply (pub.extend value)
        ⟨(expose (.input ⟨0⟩ 0 .zero) pub).active, raceInitial.allocated⟩
  exact Zipper.Step.peer (before := raceDelivered remaining value) step

private def firstEvents : List Zipper.Event :=
  [.send ⟨40⟩ ⟨40⟩ ordinaryOrigin completionOrigin, .peer (.silent ⟨40⟩)]
private def secondEvents : List Zipper.Event :=
  [.send ⟨41⟩ ⟨40⟩ ordinaryOrigin ordinaryOrigin, .peer (.silent ⟨40⟩)]

private theorem first_race_path :
    Zipper.system.Path firstEvents raceInitial (raceReplied firstRemainder completionOrigin) :=
  .cons first_race_step (.cons (race_silent_step _ _) (.nil _))

private theorem second_race_path :
    Zipper.system.Path secondEvents raceInitial (raceReplied secondRemainder ordinaryOrigin) :=
  .cons second_race_step (.cons (race_silent_step _ _) (.nil _))

private theorem race_valid : Valid ports raceSource := by decide
private theorem race_initial_erasure : raceInitial.erase = raceSource.initial :=
  (Assembly.source_initial pub raceSender raceReceiver (by decide)).symm

private def guardedSender : Process 2 := .input ⟨50⟩ 1 (.output ⟨0⟩ 1 1 .zero)
private def guardedReceiver : Process 2 := .input ⟨0⟩ 0 .zero
private def guardedSource : Source :=
  Assembly.source pub guardedSender guardedReceiver (by decide)

private def noPorts : Ports 0 := Fin.elim0
private def ordinarySource : Source where
  process := .restrict ordinaryOrigin
    (.parallel (.output ⟨60⟩ 0 0 .zero) (.input ⟨60⟩ 0 (.output ⟨61⟩ 0 0 .zero)))
  prefixes_unique := by decide
  origins_unique := by decide

private def ordinaryEnvironment : Environment 1 := Environment.extend Fin.elim0 ordinaryOrigin
private def ordinaryAfter : State :=
  (expose (.output ⟨61⟩ 0 0 .zero) (ordinaryEnvironment.extend ordinaryOrigin)).merge
    ⟨0, {ordinaryOrigin}⟩

private theorem ordinary_step :
    Step ordinarySource.initial (.communicate ⟨60⟩ ⟨60⟩) ordinaryAfter := by
  simpa [ordinarySource, Source.initial, ordinaryAfter, ordinaryEnvironment,
    expose, State.pending, State.merge, Environment.extend] using
    Step.communicate ⟨60⟩ ⟨60⟩ (0 : Fin 1) 0 (0 : Fin 1) .zero
      (.output ⟨61⟩ 0 0 .zero) ordinaryEnvironment ordinaryEnvironment
      ⟨0, {ordinaryOrigin}⟩ rfl

theorem shared_port_allows_repeated_payload_observations :
    check ports sharedSource = true ∧
      Zipper.Step sharedInitial (.send ⟨0⟩ ⟨0⟩ completionOrigin completionOrigin) sharedAfter ∧
      sharedAfter.peer.map Closure.offer =
        {.output ⟨10⟩ ordinaryOrigin completionOrigin, .output ⟨11⟩ ordinaryOrigin completionOrigin} :=
  ⟨by decide, shared_step, rfl⟩

theorem shared_completion_retires_both_occurrences_without_replay :
    Completion.State.Safe ports sharedAfter.erase ∧ sharedAfter.erase.Known ∧
      Collected ports sharedAfter.erase ∧
      (sharedAfter.erase.prefixes.count (.output ⟨0⟩) +
          (consumed [.communicate ⟨0⟩ ⟨0⟩]).count (.output ⟨0⟩) = 1 ∧
        sharedAfter.erase.prefixes.count (.input ⟨0⟩) +
          (consumed [.communicate ⟨0⟩ ⟨0⟩]).count (.input ⟨0⟩) = 1) ∧
      ∀ input next, ¬Step sharedAfter.erase (.communicate ⟨0⟩ input) next := by
  have safe := shared_valid.zipper_run_safe shared_initial_erasure shared_path
  refine ⟨safe.1, safe.2, ?_, shared_valid.pending_retired shared_raw_path 0, ?_⟩
  · exact (shared_valid.collected_iff shared_raw_path).mpr (by decide)
  · intro input next
    exact shared_valid.no_replay shared_raw_path 0 (by decide) input next

theorem two_canonical_ports_use_exact_designated_subjects :
    check canonicalPorts exactSource = true := by decide

theorem swapped_subjects_are_refused_without_changing_counts :
    exactSource.process.prefixes = swappedSource.process.prefixes ∧
      exactSource.process.origins = swappedSource.process.origins ∧
      check canonicalPorts swappedSource = false :=
  ⟨rfl, rfl, by decide⟩

theorem aliased_extra_producer_is_refused :
    ¬Function.Injective aliasMap ∧
      (pub ∘ aliasMap) (0 : Fin 3) = (pub ∘ aliasMap) 2 ∧
      check ports extraProducerSource = false :=
  ⟨by decide, rfl, by decide⟩

theorem aliased_extra_consumer_is_refused :
    ¬Function.Injective aliasMap ∧
      (pub ∘ aliasMap) (0 : Fin 3) = (pub ∘ aliasMap) 2 ∧
      check ports extraConsumerSource = false :=
  ⟨by decide, rfl, by decide⟩

theorem duplicate_profile_entries_are_refused :
    ¬Function.Injective (fun i => (duplicatePorts i).origin) ∧
      check duplicatePorts sharedSource = false :=
  ⟨by decide, by decide⟩

theorem repeated_designated_ids_are_refused_between_distinct_ports :
    ¬Function.Injective (fun i => (reusedProducerPorts i).producer) ∧
      check reusedProducerPorts exactSource = false ∧
      ¬Function.Injective (fun i => (reusedConsumerPorts i).consumer) ∧
      check reusedConsumerPorts exactSource = false :=
  ⟨by decide, by decide, by decide, by decide⟩

theorem designated_occurrences_on_unprotected_subject_are_refused :
    check ports unrelatedSource = false ∧
      Step unrelatedSource.initial (.communicate ⟨0⟩ ⟨0⟩) unrelatedAfter ∧
      unrelatedSource.process.prefixes =
        (Assembly.source pub sender (.input ⟨0⟩ 0 .zero) (by decide)).process.prefixes :=
  ⟨by decide, unrelated_step, rfl⟩

theorem single_port_received_subject_is_refused_even_when_dormant :
    check ports receivedSource = false ∧ check ports dormantSource = false :=
  ⟨by decide, by decide⟩

theorem unprotected_competition_retains_both_raw_branches :
    check ports raceSource = true ∧
      Zipper.system.Path firstEvents raceInitial (raceReplied firstRemainder completionOrigin) ∧
      Zipper.system.Path secondEvents raceInitial (raceReplied secondRemainder ordinaryOrigin) ∧
      (raceReplied firstRemainder completionOrigin).peer.map Closure.offer =
        {.output ⟨42⟩ ordinaryOrigin completionOrigin, .input ⟨0⟩ completionOrigin} ∧
      (raceReplied secondRemainder ordinaryOrigin).peer.map Closure.offer =
        {.output ⟨42⟩ ordinaryOrigin ordinaryOrigin, .input ⟨0⟩ completionOrigin} ∧
      (raceReplied firstRemainder completionOrigin).allocated.card = 3 ∧
      (raceReplied secondRemainder ordinaryOrigin).allocated.card = 3 :=
  ⟨by decide, first_race_path, second_race_path, rfl, rfl, by decide, by decide⟩

theorem competing_paths_preserve_pending_completion_budgets :
    (Completion.State.Safe ports (raceReplied firstRemainder completionOrigin).erase ∧
      (raceReplied firstRemainder completionOrigin).erase.Known ∧
      (raceReplied firstRemainder completionOrigin).erase.prefixes.count (.output ⟨0⟩) +
        (consumed (firstEvents.map Zipper.Event.action)).count (.output ⟨0⟩) = 1 ∧
      (raceReplied firstRemainder completionOrigin).erase.frontier.count (.input ⟨0⟩) +
        (suspended (raceReplied firstRemainder completionOrigin).erase).count (.input ⟨0⟩) +
        (consumed (firstEvents.map Zipper.Event.action)).count (.input ⟨0⟩) = 1 ∧
      (firstEvents.map Zipper.Event.action).count (.communicate ⟨0⟩ ⟨0⟩) = 0 ∧
      ¬Collected ports (raceReplied firstRemainder completionOrigin).erase) ∧
    (Completion.State.Safe ports (raceReplied secondRemainder ordinaryOrigin).erase ∧
      (raceReplied secondRemainder ordinaryOrigin).erase.Known ∧
      (raceReplied secondRemainder ordinaryOrigin).erase.prefixes.count (.output ⟨0⟩) +
        (consumed (secondEvents.map Zipper.Event.action)).count (.output ⟨0⟩) = 1 ∧
      (raceReplied secondRemainder ordinaryOrigin).erase.frontier.count (.input ⟨0⟩) +
        (suspended (raceReplied secondRemainder ordinaryOrigin).erase).count (.input ⟨0⟩) +
        (consumed (secondEvents.map Zipper.Event.action)).count (.input ⟨0⟩) = 1 ∧
      (secondEvents.map Zipper.Event.action).count (.communicate ⟨0⟩ ⟨0⟩) = 0 ∧
      ¬Collected ports (raceReplied secondRemainder ordinaryOrigin).erase) := by
  have firstSafe := race_valid.zipper_run_safe race_initial_erasure first_race_path
  have secondSafe := race_valid.zipper_run_safe race_initial_erasure second_race_path
  have firstRaw := Zipper.erase_path first_race_path
  have secondRaw := Zipper.erase_path second_race_path
  rw [race_initial_erasure] at firstRaw secondRaw
  exact ⟨⟨firstSafe.1, firstSafe.2, (race_valid.pending_retired firstRaw 0).1,
      race_valid.consumer_budget firstRaw 0, by decide,
      by intro collected; exact collected 0 (by decide)⟩,
    ⟨secondSafe.1, secondSafe.2, (race_valid.pending_retired secondRaw 0).1,
      race_valid.consumer_budget secondRaw 0, by decide,
      by intro collected; exact collected 0 (by decide)⟩⟩

theorem guarded_producer_can_be_terminal_with_pending_completion :
    check ports guardedSource = true ∧
      guardedSource.initial.readiness = .blocked ∧
      system.Terminal guardedSource.initial ∧
      ¬Collected ports guardedSource.initial ∧
      Prefix.input ⟨0⟩ ∈ guardedSource.initial.prefixes :=
  ⟨by decide, by decide, (State.readiness_blocked _).mp (by decide) |>.2,
    by intro collected; exact collected 0 (by decide), by decide⟩

theorem empty_profile_accepts_arbitrary_received_subjects :
    check noPorts ordinarySource = true ∧
      Step ordinarySource.initial (.communicate ⟨60⟩ ⟨60⟩) ordinaryAfter ∧
      ordinaryAfter.active.map Closure.offer = {.output ⟨61⟩ ordinaryOrigin ordinaryOrigin} :=
  ⟨by decide, ordinary_step, rfl⟩

end Minerva.Process.Scoped.CompletionExamples

/--
info: 'Minerva.Process.Scoped.CompletionExamples.shared_port_allows_repeated_payload_observations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CompletionExamples.shared_port_allows_repeated_payload_observations

/--
info: 'Minerva.Process.Scoped.CompletionExamples.shared_completion_retires_both_occurrences_without_replay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CompletionExamples.shared_completion_retires_both_occurrences_without_replay

/--
info: 'Minerva.Process.Scoped.CompletionExamples.two_canonical_ports_use_exact_designated_subjects' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CompletionExamples.two_canonical_ports_use_exact_designated_subjects

/--
info: 'Minerva.Process.Scoped.CompletionExamples.swapped_subjects_are_refused_without_changing_counts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CompletionExamples.swapped_subjects_are_refused_without_changing_counts

/--
info: 'Minerva.Process.Scoped.CompletionExamples.aliased_extra_producer_is_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CompletionExamples.aliased_extra_producer_is_refused

/--
info: 'Minerva.Process.Scoped.CompletionExamples.aliased_extra_consumer_is_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CompletionExamples.aliased_extra_consumer_is_refused

/--
info: 'Minerva.Process.Scoped.CompletionExamples.duplicate_profile_entries_are_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CompletionExamples.duplicate_profile_entries_are_refused

/--
info: 'Minerva.Process.Scoped.CompletionExamples.repeated_designated_ids_are_refused_between_distinct_ports' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CompletionExamples.repeated_designated_ids_are_refused_between_distinct_ports

/--
info: 'Minerva.Process.Scoped.CompletionExamples.designated_occurrences_on_unprotected_subject_are_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CompletionExamples.designated_occurrences_on_unprotected_subject_are_refused

/--
info: 'Minerva.Process.Scoped.CompletionExamples.single_port_received_subject_is_refused_even_when_dormant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CompletionExamples.single_port_received_subject_is_refused_even_when_dormant

/--
info: 'Minerva.Process.Scoped.CompletionExamples.unprotected_competition_retains_both_raw_branches' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CompletionExamples.unprotected_competition_retains_both_raw_branches

/--
info: 'Minerva.Process.Scoped.CompletionExamples.competing_paths_preserve_pending_completion_budgets' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CompletionExamples.competing_paths_preserve_pending_completion_budgets

/--
info: 'Minerva.Process.Scoped.CompletionExamples.guarded_producer_can_be_terminal_with_pending_completion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CompletionExamples.guarded_producer_can_be_terminal_with_pending_completion

/--
info: 'Minerva.Process.Scoped.CompletionExamples.empty_profile_accepts_arbitrary_received_subjects' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CompletionExamples.empty_profile_accepts_arbitrary_received_subjects
