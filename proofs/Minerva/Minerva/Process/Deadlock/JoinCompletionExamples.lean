import Minerva.Process.Deadlock.JoinCompletionAdmission
import Minerva.Process.Deadlock.JoinEncodingExamples

/-!
# Indexed completion admission controls

The checker observes every join site, including dormant and repeated consumers.
Admission accounts for completion use without promising progress or validating
mutex release ownership. Unjoined completions remain legal terminal tokens.
-/

namespace Minerva.Process.Deadlock.JoinCompletionExamples

open Minerva.Process
open Scoped.Completion
open JoinEncoding
open JoinEncodingExamples (oneJoin oneJoinAfter idle vacant mutualJoin unownedRelease)

private def oneSite : Fin (Join.sites oneJoin).length := ⟨0, by decide⟩
private def releasedSite : Fin (Join.sites JoinExamples.releasedJoin).length := ⟨0, by decide⟩
private def mutualSite : Fin (Join.sites mutualJoin).length := ⟨0, by decide⟩

private def oneWord : List Scoped.Action := [.communicate ⟨2⟩ ⟨Nat.pair 1 0⟩]

private theorem one_path :
    Scoped.system.Path oneWord (encodeSource oneJoin).initial oneJoinAfter := by
  refine .cons ?_ (.nil _)
  simpa only [encodeSource_initial] using JoinEncodingExamples.one_join_step

private theorem one_valid : Valid (completionPorts oneJoin) (encodeSource oneJoin) := by decide

theorem empty_family_has_no_completion_obligation :
    Join.sites vacant = [] ∧
      check (completionPorts vacant) (encodeSource vacant) = true ∧
      Collected (completionPorts vacant) (encodeSource vacant).initial ∧
      (encodeSource vacant).initial.readiness = .finished :=
  ⟨rfl, by decide, by unfold Collected; decide, rfl⟩

theorem unjoined_threads_keep_unspent_completions :
    Join.sites idle = [] ∧ check (completionPorts idle) (encodeSource idle) = true ∧
      Collected (completionPorts idle) (encodeSource idle).initial ∧
      (encodeSource idle).initial.active.card = 3 ∧
      (encodeSource idle).initial.readiness = .blocked :=
  ⟨by decide, by decide, by unfold Collected; decide, by decide, by decide⟩

theorem initially_finished_target_is_pending_and_unspent :
    check (completionPorts oneJoin) (encodeSource oneJoin) = true ∧
      (Join.root oneJoin).program 0 = [] ∧ (Join.root oneJoin).joined 0 = false ∧
      (encodeSource oneJoin).initial.frontier.count
        (.output (completionPorts oneJoin oneSite).producer) = 1 ∧
      ¬Collected (completionPorts oneJoin) (encodeSource oneJoin).initial :=
  ⟨by decide, rfl, rfl, by decide, by unfold Collected; decide⟩

theorem prefix_kinds_allow_equal_numeric_ids :
    (completionPorts oneJoin oneSite).producer.index = (completionPorts oneJoin oneSite).consumer.index ∧
      Scoped.Prefix.output (completionPorts oneJoin oneSite).producer ≠
        .input (completionPorts oneJoin oneSite).consumer ∧
      check (completionPorts oneJoin) (encodeSource oneJoin) = true :=
  ⟨rfl, by decide, by decide⟩

theorem actual_join_retires_exact_pair_once :
    Scoped.Completion.State.Safe (completionPorts oneJoin) oneJoinAfter ∧
      oneWord.count (.communicate (completionPorts oneJoin oneSite).producer
        (completionPorts oneJoin oneSite).consumer) = 1 ∧
      (Scoped.consumed oneWord).count (.output (completionPorts oneJoin oneSite).producer) = 1 ∧
      (Scoped.consumed oneWord).count (.input (completionPorts oneJoin oneSite).consumer) = 1 ∧
      ∀ input next, ¬Scoped.Step oneJoinAfter
        (.communicate (completionPorts oneJoin oneSite).producer input) next := by
  refine ⟨one_valid.run_safe one_path, by decide, by decide, by decide, ?_⟩
  intro input next
  exact one_valid.no_replay one_path oneSite (by decide) input next

theorem collection_allows_the_consumers_unjoined_completion :
    Collected (completionPorts oneJoin) oneJoinAfter ∧
      oneJoinAfter.active.card = 1 ∧ oneJoinAfter.readiness = .blocked ∧
      Scoped.system.Terminal oneJoinAfter :=
  ⟨by unfold Collected; decide, rfl, by decide, JoinEncodingExamples.one_join_completion.2.1⟩

theorem site_positions_count_mutex_operations :
    Join.sites JoinExamples.releasedJoin = [⟨0, 2, 1⟩] ∧
      (completionPorts JoinExamples.releasedJoin releasedSite).consumer = ⟨Nat.pair 0 2⟩ ∧
      (completionPorts JoinExamples.releasedJoin releasedSite).producer = ⟨3 * Nat.pair 1 2 + 2⟩ :=
  ⟨by decide, rfl, rfl⟩

theorem completion_origin_resolves_reversed_binder_coordinates :
    (channel (k := 1) (m := 2) (.inr 1)).val = 0 ∧
      (completionPorts JoinExamples.releasedJoin releasedSite).origin = ⟨2⟩ ∧
      (Encoding.lockEnv 3) (channel (k := 1) (m := 2) (.inr 1)) =
        (completionPorts JoinExamples.releasedJoin releasedSite).origin ∧
      check (completionPorts JoinExamples.releasedJoin) (encodeSource JoinExamples.releasedJoin) =
        true :=
  ⟨rfl, rfl, rfl, by decide⟩

theorem repeated_consumers_remain_visible_and_are_refused :
    Join.sites JoinExamples.reusedJoin = [⟨1, 0, 0⟩, ⟨1, 1, 0⟩] ∧
      check (completionPorts JoinExamples.reusedJoin) (encodeSource JoinExamples.reusedJoin) = false ∧
      (encodeSource JoinExamples.reusedJoin).process.prefixes.Nodup ∧
      Scoped.system.closure (Stuck Scoped.system Encoding.TokensOnly)
        (encodeSource JoinExamples.reusedJoin).initial :=
  ⟨by decide, by decide, (encodeSource _).prefixes_unique,
    JoinEncodingExamples.repeated_join_encoded_refused.2⟩

theorem competing_consumers_remain_visible_and_are_refused :
    Join.sites JoinExamples.sharedJoin = [⟨1, 0, 0⟩, ⟨2, 0, 0⟩] ∧
      check (completionPorts JoinExamples.sharedJoin) (encodeSource JoinExamples.sharedJoin) = false ∧
      (encodeSource JoinExamples.sharedJoin).process.prefixes.Nodup ∧
      Scoped.system.closure (Stuck Scoped.system Encoding.TokensOnly)
        (encodeSource JoinExamples.sharedJoin).initial :=
  ⟨by decide, by decide, (encodeSource _).prefixes_unique,
    JoinEncodingExamples.shared_join_encoded_refused.2⟩

theorem guarded_completion_is_admitted_without_progress :
    check (completionPorts mutualJoin) (encodeSource mutualJoin) = true ∧
      (Join.sites mutualJoin).length = 2 ∧
      Scoped.system.Terminal (encodeSource mutualJoin).initial ∧
      ¬Collected (completionPorts mutualJoin) (encodeSource mutualJoin).initial ∧
      (encodeSource mutualJoin).initial.frontier.count
        (.output (completionPorts mutualJoin mutualSite).producer) = 0 ∧
      (suspended (encodeSource mutualJoin).initial).count
        (.output (completionPorts mutualJoin mutualSite).producer) = 1 :=
  ⟨by decide, rfl, (Scoped.State.terminal_iff _).mpr (by decide),
    by unfold Collected; decide, by decide, by decide⟩

theorem completion_admission_is_separate_from_mixed_deadlock_freedom :
    check (completionPorts JoinExamples.heldJoin) (encodeSource JoinExamples.heldJoin) = true ∧
      check (completionPorts JoinExamples.releasedJoin) (encodeSource JoinExamples.releasedJoin) =
        true ∧
      Scoped.system.closure (Stuck Scoped.system Encoding.TokensOnly)
        (encodeSource JoinExamples.heldJoin).initial ∧
      DeadlockFree Scoped.system Encoding.TokensOnly
        (encodeSource JoinExamples.releasedJoin).initial :=
  ⟨by decide, by decide, JoinEncodingExamples.held_join_encoded_stuck,
    JoinEncodingExamples.released_join_encoded_deadlockFree⟩

theorem completion_admission_does_not_validate_release_ownership :
    check (completionPorts unownedRelease) (encodeSource unownedRelease) = true ∧
      ¬Join.WF unownedRelease ∧
      ¬Scoped.system.Terminal (encodeSource unownedRelease).initial :=
  ⟨by decide, fun valid => by
    have impossible := valid (0 : Fin 1) [] 0 [] rfl
    simp [Join.held] at impossible,
    JoinEncodingExamples.unowned_release_breaks_correspondence.2.2.1⟩

end Minerva.Process.Deadlock.JoinCompletionExamples

/-- info: 'Minerva.Process.Deadlock.JoinCompletionExamples.empty_family_has_no_completion_obligation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.JoinCompletionExamples.empty_family_has_no_completion_obligation

/-- info: 'Minerva.Process.Deadlock.JoinCompletionExamples.unjoined_threads_keep_unspent_completions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.JoinCompletionExamples.unjoined_threads_keep_unspent_completions

/-- info: 'Minerva.Process.Deadlock.JoinCompletionExamples.initially_finished_target_is_pending_and_unspent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.JoinCompletionExamples.initially_finished_target_is_pending_and_unspent

/-- info: 'Minerva.Process.Deadlock.JoinCompletionExamples.prefix_kinds_allow_equal_numeric_ids' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.JoinCompletionExamples.prefix_kinds_allow_equal_numeric_ids

/-- info: 'Minerva.Process.Deadlock.JoinCompletionExamples.actual_join_retires_exact_pair_once' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.JoinCompletionExamples.actual_join_retires_exact_pair_once

/-- info: 'Minerva.Process.Deadlock.JoinCompletionExamples.collection_allows_the_consumers_unjoined_completion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.JoinCompletionExamples.collection_allows_the_consumers_unjoined_completion

/-- info: 'Minerva.Process.Deadlock.JoinCompletionExamples.site_positions_count_mutex_operations' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.JoinCompletionExamples.site_positions_count_mutex_operations

/-- info: 'Minerva.Process.Deadlock.JoinCompletionExamples.completion_origin_resolves_reversed_binder_coordinates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.JoinCompletionExamples.completion_origin_resolves_reversed_binder_coordinates

/-- info: 'Minerva.Process.Deadlock.JoinCompletionExamples.repeated_consumers_remain_visible_and_are_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.JoinCompletionExamples.repeated_consumers_remain_visible_and_are_refused

/-- info: 'Minerva.Process.Deadlock.JoinCompletionExamples.competing_consumers_remain_visible_and_are_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.JoinCompletionExamples.competing_consumers_remain_visible_and_are_refused

/-- info: 'Minerva.Process.Deadlock.JoinCompletionExamples.guarded_completion_is_admitted_without_progress' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.JoinCompletionExamples.guarded_completion_is_admitted_without_progress

/-- info: 'Minerva.Process.Deadlock.JoinCompletionExamples.completion_admission_is_separate_from_mixed_deadlock_freedom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.JoinCompletionExamples.completion_admission_is_separate_from_mixed_deadlock_freedom

/-- info: 'Minerva.Process.Deadlock.JoinCompletionExamples.completion_admission_does_not_validate_release_ownership' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.JoinCompletionExamples.completion_admission_does_not_validate_release_ownership
