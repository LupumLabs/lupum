import ExactHistory.ReplayRefinement
import MinervaOrder.CommunicationLifetimes

/-! Generated completion retains the replayed word and adds full event support. -/

namespace ExactHistory.Completion

open Aeneas Aeneas.Std Result exact_history physical replay completion
open MinervaOrder CommunicationHistory

theorem check (configuration : physical.Configuration) (execution : CheckedReplay) :
    CompletedReplay.check configuration execution =
      if execution.word.val.length = configuration.tables.events.val.length then
        ok (.Ok ⟨execution⟩)
      else ok (.Err ⟨Slice.len execution.word, Slice.len configuration.tables.events⟩) := by
  simp only [CompletedReplay.check, CheckedReplay.events, physical.Configuration.impl.tables,
    bind_tc_ok]
  have same : Slice.len execution.word = Slice.len configuration.tables.events ↔
      execution.word.val.length = configuration.tables.events.val.length := by
    constructor
    · intro h
      simpa using congrArg UScalar.val h
    · intro h
      exact UScalar.eq_of_val_eq (by simpa using h)
  by_cases h : execution.word.val.length = configuration.tables.events.val.length <;>
    simp [h, same]

theorem check_iff (configuration : physical.Configuration) (execution : CheckedReplay)
    (completed : CompletedReplay) :
    CompletedReplay.check configuration execution = ok (.Ok completed) ↔
      completed.execution = execution ∧
      execution.word.val.length = configuration.tables.events.val.length := by
  rw [check]
  split
  · rename_i h
    cases completed
    simp [h, eq_comm]
  · rename_i h
    simp [h]

theorem support (tables : Tables) (valid : Physical.Valid tables)
    (word : List (Replay.Event tables))
    (legal : Replay.Legal tables (Replay.encode tables word))
    (complete : word.length = tables.events.val.length) : ∀ event, event ∈ word := by
  let C := Physical.configuration tables valid
  obtain ⟨ledger, replayed⟩ := Replay.replay_encoded tables valid word legal
  have runs : (C.replay word C.initial).isSome := by rw [replayed]; rfl
  have unique := ((C.replay_isSome_iff word ∅ C.initialLedger).mp runs).1
  have all : word.toFinset = Finset.univ := Finset.eq_univ_of_card _ (by
    rw [List.toFinset_card_of_nodup unique]
    simpa [Replay.Event, Physical.space] using complete)
  intro event
  exact List.mem_toFinset.mp (all ▸ Finset.mem_univ event)

def completeRun (configuration : physical.Configuration)
    (valid : Physical.Valid configuration.tables) (execution : CheckedReplay)
    (legal : Replay.Legal configuration.tables execution.word.val)
    (completed : CompletedReplay)
    (accepted : CompletedReplay.check configuration execution = ok (.Ok completed)) :
    CompleteRun (Physical.configuration configuration.tables valid) := by
  let word := Replay.decode configuration.tables execution.word.val legal
  have encoded : Replay.encode configuration.tables word = execution.word.val :=
    Replay.encode_decode _ _ _
  have legal_word : Replay.Legal configuration.tables (Replay.encode configuration.tables word) :=
    encoded ▸ legal
  have length : word.length = configuration.tables.events.val.length := by
    have same := (check_iff configuration execution completed).mp accepted
    have encoded_length := congrArg List.length encoded
    simp only [Replay.encode, List.length_map] at encoded_length
    exact encoded_length.trans same.2
  refine ⟨word, support configuration.tables valid word legal_word length, ?_⟩
  obtain ⟨ledger, replayed⟩ := Replay.replay_encoded configuration.tables valid word legal_word
  rw [replayed]
  rfl

theorem completeRun_word (configuration : physical.Configuration)
    (valid : Physical.Valid configuration.tables) (execution : CheckedReplay)
    (legal : Replay.Legal configuration.tables execution.word.val)
    (completed : CompletedReplay)
    (accepted : CompletedReplay.check configuration execution = ok (.Ok completed)) :
    Replay.encode configuration.tables (completeRun configuration valid execution legal completed accepted).word =
      completed.execution.word.val := by
  rw [(check_iff configuration execution completed).mp accepted |>.1]
  exact Replay.encode_decode configuration.tables execution.word.val legal

end ExactHistory.Completion

/-- info: 'ExactHistory.Completion.check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Completion.check

/-- info: 'ExactHistory.Completion.check_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Completion.check_iff

/-- info: 'ExactHistory.Completion.support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Completion.support

/-- info: 'ExactHistory.Completion.completeRun_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Completion.completeRun_word

/-- info: 'ExactHistory.Completion.completeRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Completion.completeRun
