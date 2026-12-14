import Minerva.Affect.ScheduleBank.Certificate
import Minerva.Affect.ScheduleBank.Host

/-! Controls for source coverage, structural binding and ordered certificate replay. -/

namespace Minerva.Affect.ScheduleBank.SourceExamples

private def singleEvent (release : Nat) (value : Bool) : Bank Bool := [{ release, value }]

private theorem reject_at (source : Source) (bank : Bank Bool)
    (certificate : Replay.Certificate) (n : Nat)
    (mismatch : Bank.query bank n ≠ source.queryDen n) :
    Replay.verify source bank certificate = false := by
  cases checked : Replay.verify source bank certificate with
  | false => rfl
  | true => exact False.elim (mismatch (Replay.verify_sound source bank certificate checked n))

/-- Every admitted source has a complete, source-bound producer certificate. -/
theorem every_admitted_source_is_certified (source : Source) :
    Replay.verify source source.compile source.certificate = true ∧
      ∀ n, Bank.query source.compile n = source.queryDen n :=
  ⟨source.verify_certificate, source.compile_correct⟩

/-- An arbitrary query horizon cannot bound a certified complete future. -/
theorem arbitrary_horizon_preserves_certified_future (horizon : Nat) :
    (Source.emit (horizon + 1) true).queryDen horizon = [] ∧
    Replay.verify (.emit (horizon + 1) true)
      (Source.emit (horizon + 1) true).compile
      (Source.emit (horizon + 1) true).certificate = true ∧
    Bank.observe id (Source.emit (horizon + 1) true).compile = true := by
  have early : ¬ horizon + 1 ≤ horizon := by omega
  refine ⟨by simp [Source.queryDen_emit, early], Source.verify_certificate _, ?_⟩
  apply (Source.compile_observe_true _ id 0).mpr
  refine ⟨horizon + 1, Nat.zero_le _, true, ?_, rfl⟩
  simp [Source.queryDen_emit]

/-- Equal eventual truth summaries do not bind a certificate to a changed source. -/
theorem changed_time_same_eventual_truth_is_rejected :
    Bank.observe id (singleEvent 3 true) = Bank.observe id (singleEvent 8 true) ∧
    Replay.verify (.emit 3 true) (singleEvent 3 true) (.emit 3 true (singleEvent 3 true)) = true ∧
    Replay.replay (.emit 8 true) (.emit 3 true (singleEvent 3 true)) = none := by
  refine ⟨rfl, Replay.verify_of_replay _ _ _ ?_, ?_⟩
  · simp [Replay.replay, singleEvent]
  · simp [Replay.replay]

/-- A masked gate timestamp remains source data even when denotations agree. -/
theorem masked_gate_time_changes_are_still_checked :
    (∀ n, (Source.gate 2 (.emit 10 true)).queryDen n =
      (Source.gate 3 (.emit 10 true)).queryDen n) ∧
    Replay.replay (.gate 3 (.emit 10 true))
      (.gate 2 (.emit 10 true (singleEvent 10 true)) (singleEvent 10 true)) = none := by
  constructor
  · intro n
    by_cases released : 10 ≤ n
    · have first : 2 ≤ n := by omega
      have second : 3 ≤ n := by omega
      simp [Source.queryDen_gate, Source.queryDen_emit, released, first, second]
    · simp [Source.queryDen_gate, Source.queryDen_emit, released]
  · simp [Replay.replay]

/-- Removing one occurrence preserves support but violates complete ordered coverage. -/
theorem omitted_duplicate_cannot_certify_same_support :
    ([true, true] : List Bool).toFinset = ([true] : List Bool).toFinset ∧
    Replay.verify (.choice (.emit 0 true) (.emit 0 true)) (singleEvent 0 true)
      (Source.choice (.emit 0 true) (.emit 0 true)).certificate = false := by
  constructor
  · decide
  · apply reject_at _ _ _ 0
    simp [singleEvent, Bank.query, Source.queryDen_choice, Source.queryDen_emit]

/-- An admitted captured branch cannot disappear merely because its support repeats. -/
theorem missing_or_extra_captured_children_are_rejected :
    Replay.replay (.joinCaptured [(0, .emit 0 true), (0, .emit 0 true)])
      (.joinCaptured [(0, .emit 0 true (singleEvent 0 true))] (singleEvent 0 true)) = none ∧
    Replay.replay (.joinCaptured [])
      (.joinCaptured [(0, .emit 0 true (singleEvent 0 true))] []) = none := by
  constructor <;> simp [Replay.replay, Replay.replayChildren, singleEvent]

/-- Both captured release times constrain the same-endpoint inner answer. -/
theorem max_join_rejects_outer_only_and_inner_only_banks :
    Replay.verify (.joinCaptured [(3, .emit 8 true)]) (singleEvent 3 true)
      (Source.joinCaptured [(3, .emit 8 true)]).certificate = false ∧
    Replay.verify (.joinCaptured [(12, .emit 8 true)]) (singleEvent 8 true)
      (Source.joinCaptured [(12, .emit 8 true)]).certificate = false := by
  constructor
  · apply reject_at _ _ _ 3
    simp [singleEvent, Bank.query, Source.queryDen_joinCaptured, Source.queryCaptured,
      Source.queryDen_emit]
  · apply reject_at _ _ _ 8
    simp [singleEvent, Bank.query, Source.queryDen_joinCaptured, Source.queryCaptured]

/-- Sorting releases can change the ordered answer while preserving its support. -/
theorem source_order_rejects_support_only_replacement :
    (Source.choice (.emit 8 true) (.emit 4 false)).queryDen 4 = [false] ∧
    (Source.choice (.emit 8 true) (.emit 4 false)).queryDen 8 = [true, false] ∧
    Replay.verify (.choice (.emit 8 true) (.emit 4 false))
      [{ release := 4, value := false }, { release := 8, value := true }]
      (Source.choice (.emit 8 true) (.emit 4 false)).certificate = false := by
  refine ⟨by simp [Source.queryDen_choice, Source.queryDen_emit],
    by simp [Source.queryDen_choice, Source.queryDen_emit], ?_⟩
  apply reject_at _ _ _ 8
  simp [Bank.query, Source.queryDen_choice, Source.queryDen_emit]

/-- The root answer alone does not excuse a mismatched source constructor. -/
theorem constructor_mismatch_is_rejected :
    (Source.negate (.emit 8 false)).queryDen 8 = [true] ∧
    Replay.replay (.negate (.emit 8 false)) (.emit 8 true (singleEvent 8 true)) = none := by
  constructor
  · simp [Source.queryDen_negate, Source.queryDen_emit]
  · simp [Replay.replay]

/-- Gate, ordered choice and negation retain their actual answers under certification. -/
theorem gated_negation_retains_its_ordered_answers :
    let source := Source.negate (.gate 5 (.choice (.emit 3 false) (.emit 8 true)))
    Replay.verify source source.compile source.certificate = true ∧
    source.queryDen 4 = [] ∧ source.queryDen 5 = [true] ∧
    source.queryDen 8 = [true, false] := by
  refine ⟨Source.verify_certificate _, ?_, ?_, ?_⟩ <;>
    simp [Source.queryDen_negate, Source.queryDen_gate,
      Source.queryDen_choice, Source.queryDen_emit]

open CategoryTheory
open scoped Classical

/-- Source-bound ordered coverage transfers to the actual existing profile at each arrow. -/
theorem verified_bank_interprets_source_at_every_arrow (source : Source)
    (bank : Bank Bool) (certificate : Replay.Certificate)
    (accepted : Replay.verify source bank certificate = true)
    {c n : Nat} (f : c ⟶ n) :
    (bank.behavior c).app f = (source.queryDen n).toFinset := by
  rw [Bank.behavior_app]
  ext value
  simp only [List.mem_toFinset]
  rw [Replay.verify_sound source bank certificate accepted n]

end Minerva.Affect.ScheduleBank.SourceExamples

/-- info: 'Minerva.Affect.ScheduleBank.SourceExamples.every_admitted_source_is_certified' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.SourceExamples.every_admitted_source_is_certified

/-- info: 'Minerva.Affect.ScheduleBank.SourceExamples.arbitrary_horizon_preserves_certified_future' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.SourceExamples.arbitrary_horizon_preserves_certified_future

/-- info: 'Minerva.Affect.ScheduleBank.SourceExamples.changed_time_same_eventual_truth_is_rejected' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.SourceExamples.changed_time_same_eventual_truth_is_rejected

/-- info: 'Minerva.Affect.ScheduleBank.SourceExamples.masked_gate_time_changes_are_still_checked' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.SourceExamples.masked_gate_time_changes_are_still_checked

/-- info: 'Minerva.Affect.ScheduleBank.SourceExamples.omitted_duplicate_cannot_certify_same_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.SourceExamples.omitted_duplicate_cannot_certify_same_support

/-- info: 'Minerva.Affect.ScheduleBank.SourceExamples.missing_or_extra_captured_children_are_rejected' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.SourceExamples.missing_or_extra_captured_children_are_rejected

/-- info: 'Minerva.Affect.ScheduleBank.SourceExamples.max_join_rejects_outer_only_and_inner_only_banks' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.SourceExamples.max_join_rejects_outer_only_and_inner_only_banks

/-- info: 'Minerva.Affect.ScheduleBank.SourceExamples.source_order_rejects_support_only_replacement' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.SourceExamples.source_order_rejects_support_only_replacement

/-- info: 'Minerva.Affect.ScheduleBank.SourceExamples.constructor_mismatch_is_rejected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.SourceExamples.constructor_mismatch_is_rejected

/-- info: 'Minerva.Affect.ScheduleBank.SourceExamples.gated_negation_retains_its_ordered_answers' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.SourceExamples.gated_negation_retains_its_ordered_answers

/-- info: 'Minerva.Affect.ScheduleBank.SourceExamples.verified_bank_interprets_source_at_every_arrow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.SourceExamples.verified_bank_interprets_source_at_every_arrow
