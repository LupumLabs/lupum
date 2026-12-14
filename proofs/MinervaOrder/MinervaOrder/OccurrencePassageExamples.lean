import MinervaOrder.OccurrencePassage
import MinervaOrder.OccurrenceHistoryExamples

/-!
# Retained-history passage witnesses

Equal sender values do not erase early/late repair histories. A receiver adds
one to the actual import, with seed and token identity bound to that import.
The delayed-choice separator survives composition before handoff.
-/

namespace MinervaOrder.OccurrenceHistory.Passage.Examples

open SignedEnvelope Spine OccurrenceHistory.Examples

def input (q : History (repair false)) : Fin 2 :=
  ⟨q.state.1.1 0, Nat.lt_succ_of_le (q.state.1.2 0)⟩

def receiver (p : Fin 2) : Context (fun _ : Fin 1 => 2) :=
  ⟨10 + p.val,
    fun _ => ⟨fun _ => p.val + 1, by intro _; change p.val + 1 ≤ 2; have := p.isLt; omega⟩,
    ⟨fun _ => p.val, by intro _; change p.val ≤ 2; have := p.isLt; omega⟩⟩

def receiverToken (p : Fin 2) : Increment (receiver p) :=
  ⟨0, ⟨p.val + 1, by have := p.isLt; omega⟩, by simp [receiver]⟩

private theorem receiver_step (p : Fin 2) :
    (OccurrenceHistory.system (receiver p)).step (seed (receiver p)) (receiverToken p)
      (advance (receiver p) (seed (receiver p)) 0) := by
  refine ⟨⟨?_, rfl⟩, rfl⟩
  simp [Enabled, receiver, seed, receiverToken]

def receiverDone (p : Fin 2) : History (receiver p) :=
  (History.start (receiver p)).extend (receiverToken p)
    (advance (receiver p) (seed (receiver p)) 0) (receiver_step p)

private theorem receiver_terminal (p : Fin 2) :
    (History.transition (receiver p)).Terminal (receiverDone p) := by
  apply (receiverDone p).terminal_iff.mpr
  intro e t hs
  have h := hs.1.1
  rcases e with ⟨i, level, hl⟩
  fin_cases i
  simp [Enabled, receiverDone, History.state, History.extend, advance, receiver,
    seed, unit, fire, raise, SignedFeedback.raise] at h

private theorem sender_terminal (q : History (repair false))
    (hq : q.state = repairState false 1 2) : (History.transition (repair false)).Terminal q := by
  apply q.terminal_iff.mpr
  intro e t hs
  have hi := hs.1.1.lt_height
  rw [hq] at hi
  rcases e with ⟨i, level, hl⟩
  fin_cases i <;> simp [repairState] at hi

def earlyRecord : State (repair false) receiver input :=
  record earlyHistory (sender_terminal _ rfl) (receiverDone 1)

def lateRecord : State (repair false) receiver input :=
  record lateHistory (sender_terminal _ rfl) (receiverDone 1)

#guard_msgs (drop info) in
#check_failure (receiverToken 0 : Increment (receiver 1))
#guard_msgs (drop info) in
#check_failure (receiverDone 0 : History (receiver 1))
#guard_msgs (drop info) in
#check_failure (record (K := receiver) (observe := input) earlyHistory
  (sender_terminal _ rfl) (receiverDone 0))

theorem receiver_seed_is_input (p : Fin 2) :
    (History.start (receiver p)).state.1.1 0 = p.val := rfl

theorem receiver_adds_one (p : Fin 2) : (receiverDone p).state.1.1 0 = p.val + 1 := by
  fin_cases p <;> decide

theorem same_import_distinct_records :
    input earlyHistory = input lateHistory ∧ earlyRecord ≠ lateRecord := by
  refine ⟨rfl, ?_⟩
  intro heq
  have hs : earlyHistory = lateHistory := Option.some.inj (congrArg HistoryPassage.archive heq)
  exact same_state_distinct_histories.2 hs

theorem both_records_reachable :
    (system (repair false) receiver input).Reach (upstream (History.start _)) earlyRecord ∧
    (system (repair false) receiver input).Reach (upstream (History.start _)) lateRecord :=
  ⟨record_reachable _ _ _, record_reachable _ _ _⟩

theorem receiver_step_after_handoff :
    (system (repair false) receiver input).step
      (record earlyHistory (sender_terminal _ rfl) (History.start (receiver 1)))
      (.downstream ⟨1, receiverToken 1⟩) earlyRecord :=
  Spine.Passage.Step.downstream (HistoryPassage.FiberStep.step ⟨receiver_step 1, rfl⟩)

theorem both_records_terminal :
    (system (repair false) receiver input).Terminal earlyRecord ∧
    (system (repair false) receiver input).Terminal lateRecord :=
  ⟨(record_terminal_iff _ _ _).mpr (receiver_terminal 1),
    (record_terminal_iff _ _ _).mpr (receiver_terminal 1)⟩

def stoppedReceiver (_ : Unit) : LTS Unit Unit := ⟨fun _ _ _ => False⟩

def lateChoice := HistoryPassage.system (Counter.branchLate.withMonitor choiceUpdate)
  stoppedReceiver (fun _ => ()) (fun _ => ())

def earlyChoice := HistoryPassage.system (Counter.branchEarly.withMonitor choiceUpdate)
  stoppedReceiver (fun _ => ()) (fun _ => ())

theorem delayed_choice_survives_passage :
    Sat lateChoice (HistoryPassage.upstream (0, ∅)) (HistoryPassage.upstreamFormula delayedChoice) ∧
    ¬Sat earlyChoice (HistoryPassage.upstream (0, ∅)) (HistoryPassage.upstreamFormula delayedChoice) := by
  change Sat (HistoryPassage.system _ _ _ _) _ _ ∧ ¬Sat (HistoryPassage.system _ _ _ _) _ _
  rw [HistoryPassage.upstream_sat_iff, HistoryPassage.upstream_sat_iff]
  exact delayed_choice_preserved

end MinervaOrder.OccurrenceHistory.Passage.Examples

/-- info: 'MinervaOrder.OccurrenceHistory.Passage.Examples.receiver_seed_is_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Passage.Examples.receiver_seed_is_input

/-- info: 'MinervaOrder.OccurrenceHistory.Passage.Examples.receiver_adds_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Passage.Examples.receiver_adds_one

/-- info: 'MinervaOrder.OccurrenceHistory.Passage.Examples.same_import_distinct_records' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Passage.Examples.same_import_distinct_records

/-- info: 'MinervaOrder.OccurrenceHistory.Passage.Examples.both_records_reachable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Passage.Examples.both_records_reachable

/-- info: 'MinervaOrder.OccurrenceHistory.Passage.Examples.receiver_step_after_handoff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Passage.Examples.receiver_step_after_handoff

/-- info: 'MinervaOrder.OccurrenceHistory.Passage.Examples.both_records_terminal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Passage.Examples.both_records_terminal

/-- info: 'MinervaOrder.OccurrenceHistory.Passage.Examples.delayed_choice_survives_passage' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Passage.Examples.delayed_choice_survives_passage
