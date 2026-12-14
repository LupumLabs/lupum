import MinervaOrder.SpineHistoryReplacement
import MinervaOrder.SpineObservationFormula
import MinervaOrder.OccurrencePassageExamples

/-!+# Replacement of retained occurrence histories

Repacking both components preserves the complete sender archive. A coarser
declared view can identify repaired histories; hiding labels cannot erase a
distinction retained by the observer, even before the receiver completes.
-/

namespace MinervaOrder.Spine.HistoryPassage.Examples

open OccurrenceHistory OccurrenceHistory.Examples

abbrev Sender := History (repair false)
abbrev Receiver (o : Fin 2) := History (OccurrenceHistory.Passage.Examples.receiver o)

def senderObservation : Observation Sender Unit (Fin 2 × Sender) :=
  ⟨fun _ => (), fun s => (OccurrenceHistory.Passage.Examples.input s, s)⟩

def receiverObservation (o : Fin 2) : Observation (Receiver o) Unit Nat :=
  ⟨fun _ => (), fun r => r.state.1.1 0⟩

def original := system (History.transition (repair false))
  (fun o => History.transition (OccurrenceHistory.Passage.Examples.receiver o))
  (input senderObservation) (fun o => History.start (OccurrenceHistory.Passage.Examples.receiver o))

def observer := retainedObservation (History.transition (repair false))
  senderObservation receiverObservation

private def repack {S A : Type*} (T : LTS S A) : LTS (ULift S) A :=
  ⟨fun s a t => T.step s.down a t.down⟩

private def repackObservation {S P O : Type*} (obs : Observation S P O) :
    Observation (ULift S) P O :=
  ⟨fun s => obs.state s.down, fun s => obs.result s.down⟩

private theorem repack_replacement {S A P O : Type*} (T : LTS S A) (obs : Observation S P O) :
    StrongReplacement T (repack T) obs (repackObservation obs) (fun s t => s = t.down) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rintro _ t rfl a s' hs
    exact ⟨⟨s'⟩, hs, rfl⟩
  · rintro t _ rfl a t' ht
    exact ⟨t'.down, ht, rfl⟩
  · rintro _ t rfl
    rfl
  · rintro _ t rfl _
    rfl

def repacked := system (repack (History.transition (repair false)))
  (fun o => repack (History.transition (OccurrenceHistory.Passage.Examples.receiver o)))
  (input (repackObservation senderObservation))
  (fun o => ⟨History.start (OccurrenceHistory.Passage.Examples.receiver o)⟩)

def repackedObserver := retainedObservation (repack (History.transition (repair false)))
  (repackObservation senderObservation) (fun o => repackObservation (receiverObservation o))

def RepackedRelated (p : State (History.transition (repair false)) (input senderObservation) Receiver)
    (q : State (repack (History.transition (repair false)))
      (input (repackObservation senderObservation)) (fun o => ULift (Receiver o))) : Prop :=
  ArchivedRelated (fun s t => s = t.down) (fun _ r r' => r = r'.down) p.1 q.1

theorem repacked_replacement :
    StrongReplacement original repacked observer repackedObserver RepackedRelated :=
  replacement (repack_replacement _ _) (fun o => repack_replacement _ (receiverObservation o))
    (fun _ _ _ _ => rfl)

theorem repacked_formulas (s : Sender) (φ) :
    ObservationFormula.Sat original observer (upstream s) φ ↔
      ObservationFormula.Sat repacked repackedObserver (upstream ⟨s⟩) φ := by
  apply ObservationFormula.replacement_sat repacked_replacement
  exact .upstream rfl

private theorem early_terminal : (History.transition (repair false)).Terminal earlyHistory :=
  OccurrenceHistory.Passage.Examples.earlyRecord.2.1

private theorem late_terminal : (History.transition (repair false)).Terminal lateHistory :=
  OccurrenceHistory.Passage.Examples.lateRecord.2.1

def coarserObservation : Observation Sender Unit (Fin 2 × Unit) :=
  ⟨fun _ => (), fun s => (OccurrenceHistory.Passage.Examples.input s, ())⟩

private theorem coarser_sender_replacement : StrongReplacement
    (History.transition (repair false)) (History.transition (repair false))
    coarserObservation coarserObservation (fun s t => s = earlyHistory ∧ t = lateHistory) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rintro _ _ ⟨rfl, rfl⟩ a s hs
    exact False.elim (early_terminal a s hs)
  · rintro _ _ ⟨rfl, rfl⟩ a t ht
    exact False.elim (late_terminal a t ht)
  · intro _ _ _
    rfl
  · rintro _ _ ⟨rfl, rfl⟩ _
    rfl

theorem coarser_archive_allows_merge : ∃ related,
    StrongReplacement original original
      (retainedObservation _ coarserObservation receiverObservation)
      (retainedObservation _ coarserObservation receiverObservation) related ∧
    related (upstream earlyHistory) (upstream lateHistory) ∧
    related OccurrenceHistory.Passage.Examples.earlyRecord
      OccurrenceHistory.Passage.Examples.lateRecord := by
  refine ⟨_, replacement coarser_sender_replacement
    (fun _ => StrongReplacement.refl _ _) (fun _ _ _ _ => rfl),
    .upstream ⟨rfl, rfl⟩, .downstream ⟨rfl, rfl⟩ rfl⟩

theorem full_archive_forbids_merge : ¬∃ related,
    StrongReplacement original original observer observer related ∧
      related OccurrenceHistory.Passage.Examples.earlyRecord
        OccurrenceHistory.Passage.Examples.lateRecord := by
  rintro ⟨related, h, hr⟩
  exact same_state_distinct_histories.2 (retained_archive_eq h early_terminal late_terminal hr)

theorem hiding_retains_archive_distinction : ¬∃ related,
    StrongReplacement (original.relabel (fun _ => ())) (original.relabel (fun _ => ()))
      observer observer related ∧ related OccurrenceHistory.Passage.Examples.earlyRecord
        OccurrenceHistory.Passage.Examples.lateRecord := by
  rintro ⟨related, h, hr⟩
  have heq := h.state_eq _ _ hr
  exact same_state_distinct_histories.2 (congrArg (fun v => v.2.1) (Sum.inr.inj heq))

theorem archive_visible_during_receiver :
    original.step
      (downstream earlyHistory early_terminal
        (History.start (OccurrenceHistory.Passage.Examples.receiver 1)))
      (.downstream ⟨1, OccurrenceHistory.Passage.Examples.receiverToken 1⟩)
      OccurrenceHistory.Passage.Examples.earlyRecord ∧
    observer.state (downstream earlyHistory early_terminal
      (History.start (OccurrenceHistory.Passage.Examples.receiver 1))) ≠
    observer.state (downstream lateHistory late_terminal
      (History.start (OccurrenceHistory.Passage.Examples.receiver 1))) ∧
    observer.state OccurrenceHistory.Passage.Examples.earlyRecord ≠
      observer.state OccurrenceHistory.Passage.Examples.lateRecord := by
  refine ⟨OccurrenceHistory.Passage.Examples.receiver_step_after_handoff, ?_, ?_⟩
  all_goals
    intro heq
    exact same_state_distinct_histories.2 (congrArg (fun v => v.2.1) (Sum.inr.inj heq))

end MinervaOrder.Spine.HistoryPassage.Examples

/-- info: 'MinervaOrder.Spine.HistoryPassage.Examples.repacked_replacement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.HistoryPassage.Examples.repacked_replacement

/-- info: 'MinervaOrder.Spine.HistoryPassage.Examples.repacked_formulas' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.HistoryPassage.Examples.repacked_formulas

/-- info: 'MinervaOrder.Spine.HistoryPassage.Examples.coarser_archive_allows_merge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.HistoryPassage.Examples.coarser_archive_allows_merge

/-- info: 'MinervaOrder.Spine.HistoryPassage.Examples.full_archive_forbids_merge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.HistoryPassage.Examples.full_archive_forbids_merge

/-- info: 'MinervaOrder.Spine.HistoryPassage.Examples.hiding_retains_archive_distinction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.HistoryPassage.Examples.hiding_retains_archive_distinction

/-- info: 'MinervaOrder.Spine.HistoryPassage.Examples.archive_visible_during_receiver' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.HistoryPassage.Examples.archive_visible_during_receiver
