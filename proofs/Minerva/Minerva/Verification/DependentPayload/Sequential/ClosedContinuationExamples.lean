import Minerva.Verification.DependentPayload.Sequential.ClosedContinuation

/-! Captured continuations retain the actual selected child, complete return and work. -/

namespace Minerva.Verification.DependentPayload.Sequential.ClosedContinuationExamples

open Aeneas Aeneas.Std Result
open CategoryTheory
open dependent_sequential
open Minerva.Verification.DependentPayload.Sequential.ActualReturn
open Minerva.Verification.DependentPayload.Sequential.ClosedContinuation

open Minerva.Affect

private def captures (value : Bool) : Slice Bool :=
  ⟨[value], by simp; scalar_tac⟩

private def guard : dispatcher.core.Term := .Parameter 1#usize

private def collected : dependent_payload.collection.Collection :=
  ⟨.One, _root_.DependentPayload.Collection.vector .One⟩

private def selection (value : Bool) : dependent_payload.continuation.Selection :=
  ⟨collected, .One value⟩

private def completion (value : Bool) : dependent_payload.continuation.Completion :=
  ⟨collected, .One value, .One (if value then .Two else .One)⟩

private theorem collect_returned :
    dependent_payload.continuation.collect .One 5#usize 8#usize =
      ok (.Ok collected, 3#usize) := by
  rw [dependent_payload.continuation.collect, _root_.DependentPayload.Collection.collect_exact]
  rfl

private theorem selected_returned (value : Bool) :
    dependent_payload.continuation.select collected (if value then 1#usize else 0#usize) =
      ok (.Ok (selection value)) := by
  cases value <;> rfl

private theorem finished_returned (value : Bool) :
    dependent_payload.continuation.Selection.finish (selection value) 3#usize =
      ok (.Ok (completion value), 2#usize) := by
  rw [dependent_payload.continuation.Selection.finish, _root_.DependentPayload.Continuation.advance_exact]
  cases value <;> rfl

private theorem guard_returned (value head : Bool) :
    dispatcher.core.evaluate guard head (captures value) = ok value := by
  obtain ⟨offset, subtracted, arithmetic⟩ := WP.spec_imp_exists
    (Usize.sub_spec (x := 1#usize) (y := 1#usize) (by scalar_tac))
  have same : offset = 0#usize := UScalar.eq_of_val_eq (by scalar_tac)
  simp [guard, vav_core.core.evaluate, subtracted, same, Slice.index_usize, captures]

private def successWitness (value head : Bool) :
    SuccessPrefix .One 5#usize guard 0#usize 1#usize head (captures value) 8#usize
      (completion (!value)) 2#usize where
  collected := collected
  afterCollect := 3#usize
  decision := value
  selected := selection (!value)
  collectedReturned := collect_returned
  guardReturned := guard_returned value head
  selectedReturned := by
    cases value with
    | false => exact selected_returned true
    | true => exact selected_returned false
  completedReturned := finished_returned (!value)

private def packet (value head : Bool) : Packet := Packet.ofPrefix (successWitness value head)

private def oldChildSource : ScheduleBank.Source := .emit 1 true

private def firstSource : ScheduleBank.Source := .choice (.emit 8 false) (.emit 4 true)

private def secondSource : ScheduleBank.Source :=
  .gate 3 (.joinCaptured [(5, .emit 2 false), (1, .emit 7 true)])

private def table (value head : Bool) : Table (packet value head).width where
  sources := [oldChildSource, firstSource, secondSource]
  length_eq := by cases value <;> rfl

private def summary (value head : Bool) : Summary (packet value head) (table value head) :=
  Summary.certified (packet value head) (table value head)

private theorem reject_at (source : ScheduleBank.Source) (candidate : ScheduleBank.Bank Bool)
    (certificate : ScheduleBank.Replay.Certificate) (endpoint : Nat)
    (different : candidate.query endpoint ≠ source.queryDen endpoint) :
    ScheduleBank.Replay.verify source candidate certificate = false := by
  cases checked : ScheduleBank.Replay.verify source candidate certificate with
  | false => rfl
  | true =>
    exact False.elim (different (ScheduleBank.Replay.verify_sound source candidate certificate checked endpoint))

/-- The actual advanced child selects the table, independently of the requested slot. -/
theorem actual_advanced_child_selects_source (head : Bool) :
    (packet true head).index = 0#usize ∧ (packet false head).index = 1#usize ∧
    (packet true head).child.val = 1 ∧ (packet false head).child.val = 2 ∧
    sourceFor (packet true head) (table true head) = firstSource ∧
    sourceFor (packet false head) (table false head) = secondSource := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Both normal returns carry independently accepted certificates for their selected source. -/
theorem both_selected_sources_are_certified (head : Bool) :
    ScheduleBank.Replay.verify (sourceFor (packet true head) (table true head))
        (summary true head).bank (summary true head).certificate = true ∧
    ScheduleBank.Replay.verify (sourceFor (packet false head) (table false head))
        (summary false head).bank (summary false head).certificate = true :=
  ⟨(summary true head).accepted, (summary false head).accepted⟩

/-- Equal descriptor widths still give different queries and retain the actual complete packet. -/
theorem same_fibre_distinct_queries (head : Bool) :
    (packet true head).width = (packet false head).width ∧
    ScheduleBank.Bank.query (answerBank (summary true head)) 4 = [⟨packet true head, true⟩] ∧
    ScheduleBank.Bank.query (answerBank (summary false head)) 4 = [] ∧
    ScheduleBank.Bank.query (answerBank (summary false head)) 5 = [⟨packet false head, false⟩] := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · rw [tagged_query_sound]
    change (firstSource.queryDen 4).map (fun value => (⟨packet true head, value⟩ : Answer)) = _
    simp [firstSource]
  · rw [tagged_query_sound]
    change (secondSource.queryDen 4).map (fun value => (⟨packet false head, value⟩ : Answer)) = _
    simp [secondSource, ScheduleBank.Source.queryCaptured]
  · rw [tagged_query_sound]
    change (secondSource.queryDen 5).map (fun value => (⟨packet false head, value⟩ : Answer)) = _
    simp [secondSource, ScheduleBank.Source.queryCaptured]

/-- Eventual Boolean support can agree while actual parents, slots and children differ. -/
theorem equal_boolean_answers_retain_distinct_packets (head : Bool) :
    (summary true head).bank.query 8 = [false, true] ∧
    (summary false head).bank.query 8 = [false, true] ∧
    (packet true head).completion.selected = .One false ∧
    (packet false head).completion.selected = .One true ∧
    packet true head ≠ packet false head := by
  refine ⟨?_, ?_, rfl, rfl, ?_⟩
  · rw [query_sound]
    change firstSource.queryDen 8 = _
    simp [firstSource]
  · rw [query_sound]
    change secondSource.queryDen 8 = _
    simp [secondSource, ScheduleBank.Source.queryCaptured]
  · intro same
    have indices := congrArg Packet.index same
    change (0#usize : Usize) = 1#usize at indices
    have values := congrArg (fun index : Usize => index.val) indices
    norm_num at values

/-- A certificate for another captured branch does not authenticate this selected source. -/
theorem foreign_branch_certificate_rejected (head : Bool) :
    ScheduleBank.Replay.verify (sourceFor (packet true head) (table true head))
        (summary false head).bank (summary false head).certificate = false ∧
    ScheduleBank.Replay.verify (sourceFor (packet true head) (table true head))
        oldChildSource.compile oldChildSource.certificate = false := by
  constructor
  · apply reject_at _ _ _ 5
    rw [query_sound]
    change secondSource.queryDen 5 ≠ firstSource.queryDen 5
    simp [secondSource, firstSource, ScheduleBank.Source.queryCaptured]
  · apply reject_at _ _ _ 1
    rw [ScheduleBank.Source.compile_correct]
    change oldChildSource.queryDen 1 ≠ firstSource.queryDen 1
    simp [oldChildSource, firstSource]

/-- Source order is retained even when a later release precedes an earlier answer. -/
theorem release_order_is_not_query_prefix_order (head : Bool) :
    (summary true head).bank.query 4 = [true] ∧
    (summary true head).bank.query 8 = [false, true] ∧
    ScheduleBank.Replay.verify (sourceFor (packet true head) (table true head))
        [⟨4, true⟩, ⟨8, false⟩] (summary true head).certificate = false := by
  refine ⟨?_, ?_, ?_⟩
  · rw [query_sound]
    change firstSource.queryDen 4 = _
    simp [firstSource]
  · rw [query_sound]
    change firstSource.queryDen 8 = _
    simp [firstSource]
  · apply reject_at _ _ _ 8
    change ScheduleBank.Bank.query [⟨4, true⟩, ⟨8, false⟩] 8 ≠ firstSource.queryDen 8
    simp [ScheduleBank.Bank.query, firstSource]

/-- Captured inner times are clamped with their actual outer releases. -/
theorem captured_inner_timing_rejected (head : Bool) :
    (summary false head).bank.query 4 = [] ∧
    (summary false head).bank.query 5 = [false] ∧
    ScheduleBank.Replay.verify (sourceFor (packet false head) (table false head))
        [⟨3, false⟩, ⟨7, true⟩] (summary false head).certificate = false := by
  refine ⟨?_, ?_, ?_⟩
  · rw [query_sound]
    change secondSource.queryDen 4 = _
    simp [secondSource, ScheduleBank.Source.queryCaptured]
  · rw [query_sound]
    change secondSource.queryDen 5 = _
    simp [secondSource, ScheduleBank.Source.queryCaptured]
  · apply reject_at _ _ _ 3
    change ScheduleBank.Bank.query [⟨3, false⟩, ⟨7, true⟩] 3 ≠ secondSource.queryDen 3
    simp [ScheduleBank.Bank.query, secondSource, ScheduleBank.Source.queryCaptured]

/-- Exact table width rules out an omitted branch before source selection. -/
theorem missing_table_row_rejected (head : Bool) :
    ¬∃ candidate : Table (packet true head).width,
      candidate.sources = [oldChildSource, firstSource] := by
  rintro ⟨candidate, rows⟩
  have length := candidate.length_eq
  rw [rows] at length
  change (2 : Nat) = 3 at length
  omega

private def repeatedTable (head : Bool) : Table (packet true head).width where
  sources := [oldChildSource, .choice (.emit 4 true) (.emit 4 true), secondSource]
  length_eq := rfl

private def repeatedSummary (head : Bool) :
    Summary (packet true head) (repeatedTable head) :=
  Summary.certified (packet true head) (repeatedTable head)

/-- Repeated observations remain two actual tagged occurrences, even with equal support. -/
theorem duplicated_tagged_occurrence_retained (head : Bool) :
    (answerBank (repeatedSummary head)).query 4 =
      [⟨packet true head, true⟩, ⟨packet true head, true⟩] ∧
    ScheduleBank.Replay.verify (sourceFor (packet true head) (repeatedTable head))
        [⟨4, true⟩] (repeatedSummary head).certificate = false := by
  constructor
  · rw [tagged_query_sound]
    change ((ScheduleBank.Source.choice (.emit 4 true) (.emit 4 true)).queryDen 4).map
      (fun value => (⟨packet true head, value⟩ : Answer)) = _
    simp
  · apply reject_at _ _ _ 4
    change ScheduleBank.Bank.query [⟨4, true⟩] 4 ≠
      (ScheduleBank.Source.choice (.emit 4 true) (.emit 4 true)).queryDen 4
    simp [ScheduleBank.Bank.query]

/-- Source coverage preserves complete tagged lists at every unbounded endpoint. -/
theorem all_endpoint_selected_coverage (head : Bool) (endpoint : Nat) :
    (answerBank (summary true head)).query endpoint =
      (firstSource.queryDen endpoint).map (fun value => (⟨packet true head, value⟩ : Answer)) ∧
    (answerBank (summary false head)).query endpoint =
      (secondSource.queryDen endpoint).map (fun value => (⟨packet false head, value⟩ : Answer)) :=
  ⟨tagged_query_sound (summary true head) endpoint,
    tagged_query_sound (summary false head) endpoint⟩

/-- The current-inner host observation at a nonidentity arrow retains the actual packet. -/
theorem nonidentity_host_retains_packet (head : Bool) (answer : Answer) :
    answer ∈ ((answerBank (summary false head)).behavior 3).app
        (homOfLE (show (3 : Nat) ≤ 5 by omega)) ↔
      answer.packet = packet false head ∧ answer.value = false := by
  classical
  change answer ∈ ((answerBank (summary false head)).query 5).toFinset ↔ _
  rw [List.mem_toFinset]
  rw [answer_mem_iff]
  change answer.packet = packet false head ∧ answer.value ∈ secondSource.queryDen 5 ↔ _
  simp [secondSource, ScheduleBank.Source.queryCaptured]

/-- Equal Boolean answers cannot authorize another complete returned packet. -/
theorem foreign_packet_answer_rejected (head : Bool) (endpoint : Nat) :
    (⟨packet false head, true⟩ : Answer) ∉ (answerBank (summary true head)).query endpoint := by
  intro member
  have same := answer_packet (summary true head) member
  exact (equal_boolean_answers_retain_distinct_packets head).2.2.2.2 same.symm

/-- The same captured lookup agrees with the actual dependent joint at every world. -/
theorem formed_joint_selects_same_source (head : Bool) (world : Nat)
    (profile : MinervaOrder.FutureEvidence.Behavior (ScheduleBank.values Bool) world) :
    sourceFor (packet true head) (table true head) =
      (table true head).get
        (StableFormation.formedJoint (A := ScheduleBank.values Bool)
          (packet true head).continuation_return world profile).2.down ∧
    (StableFormation.formedJoint (A := ScheduleBank.values Bool)
        (packet true head).continuation_return world profile).1.down =
      (packet true head).parent :=
  ⟨sourceFor_formedJoint (packet true head) (table true head) world profile,
    ((packet true head).formedJoint_agreement world profile).1⟩

/-- Actual call evidence retains separate collection, effect and validation allowances. -/
theorem generated_calls_and_allowances_retained (head : Bool) :
    Program.run ⟨ActualReturn.source .One 5#usize guard 0#usize 1#usize, captures true⟩
        head 8#usize = ok (.Ok (completion false), 2#usize) ∧
    (packet true head).call.before = 8#usize ∧
    (packet true head).afterCollect = 3#usize ∧ (packet true head).after = 2#usize ∧
    Program.new (ActualReturn.source .One 5#usize guard 0#usize 1#usize) (captures true)
        8#usize =
      ok (.Ok ⟨ActualReturn.source .One 5#usize guard 0#usize 1#usize, captures true⟩, 0#usize) := by
  refine ⟨success_prefix_program (successWitness true head), rfl, rfl, rfl, ?_⟩
  rw [_root_.DependentPayload.Sequential.new_exact]
  rfl

/-- Same descriptor and fibre do not authenticate a foreign completion or allowance. -/
theorem swapped_completion_and_allowance_rejected (head : Bool) :
    ¬ Nonempty (SuccessPrefix .One 5#usize guard 0#usize 1#usize head (captures true)
      8#usize (completion true) 2#usize) ∧
    ¬ Nonempty (SuccessPrefix .One 5#usize guard 0#usize 1#usize head (captures true)
      8#usize (completion false) 3#usize) := by
  have actual := success_prefix_program (successWitness true head)
  constructor
  · rintro ⟨foreign⟩
    have returned := success_prefix_program foreign
    rw [actual] at returned
    cases returned
  · rintro ⟨foreign⟩
    have returned := success_prefix_program foreign
    rw [actual] at returned
    have values : (2#usize : Usize) = 3#usize :=
      congrArg Prod.snd (Result.ok.inj returned)
    have impossible := congrArg (fun value : Usize => value.val) values
    norm_num at impossible

private theorem collect_exhausted :
    dependent_payload.continuation.collect .One 5#usize 5#usize =
      ok (.Ok collected, 0#usize) := by
  rw [dependent_payload.continuation.collect, _root_.DependentPayload.Collection.collect_exact]
  rfl

private theorem finish_refused :
    dependent_payload.continuation.Selection.finish (selection false) 0#usize =
      ok (.Err (.Tail collected (.One false)), 0#usize) := by
  rw [dependent_payload.continuation.Selection.finish, _root_.DependentPayload.Continuation.advance_exact]
  rfl

private def refusedPrefix (head : Bool) :
    RefusalPrefix .One 5#usize guard 0#usize 1#usize head (captures true) 5#usize
      (.Tail collected (.One false)) 0#usize :=
  .finish collected 0#usize true (selection false) _ 0#usize collect_exhausted
    (guard_returned true head) (selected_returned false) finish_refused

/-- A real tail refusal retains its prefix but cannot enter the certified continuation. -/
theorem exhausted_tail_has_no_summary_input (head : Bool) :
    Program.run ⟨ActualReturn.source .One 5#usize guard 0#usize 1#usize, captures true⟩
        head 5#usize = ok (.Err (.Effect (.Tail collected (.One false))), 0#usize) ∧
    ∀ completed after,
      ¬ Nonempty (SuccessPrefix .One 5#usize guard 0#usize 1#usize head (captures true)
        5#usize completed after) := by
  refine ⟨refusal_prefix_program (refusedPrefix head), ?_⟩
  rintro completed after ⟨success⟩
  have returned := success_prefix_execution success
  rw [refusal_prefix_execution (refusedPrefix head)] at returned
  cases returned

end Minerva.Verification.DependentPayload.Sequential.ClosedContinuationExamples

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ClosedContinuationExamples.actual_advanced_child_selects_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ClosedContinuationExamples.actual_advanced_child_selects_source

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ClosedContinuationExamples.both_selected_sources_are_certified' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ClosedContinuationExamples.both_selected_sources_are_certified

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ClosedContinuationExamples.same_fibre_distinct_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ClosedContinuationExamples.same_fibre_distinct_queries

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ClosedContinuationExamples.equal_boolean_answers_retain_distinct_packets' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ClosedContinuationExamples.equal_boolean_answers_retain_distinct_packets

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ClosedContinuationExamples.foreign_branch_certificate_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ClosedContinuationExamples.foreign_branch_certificate_rejected

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ClosedContinuationExamples.release_order_is_not_query_prefix_order' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ClosedContinuationExamples.release_order_is_not_query_prefix_order

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ClosedContinuationExamples.captured_inner_timing_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ClosedContinuationExamples.captured_inner_timing_rejected

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ClosedContinuationExamples.missing_table_row_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ClosedContinuationExamples.missing_table_row_rejected

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ClosedContinuationExamples.duplicated_tagged_occurrence_retained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ClosedContinuationExamples.duplicated_tagged_occurrence_retained

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ClosedContinuationExamples.all_endpoint_selected_coverage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ClosedContinuationExamples.all_endpoint_selected_coverage

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ClosedContinuationExamples.nonidentity_host_retains_packet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ClosedContinuationExamples.nonidentity_host_retains_packet

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ClosedContinuationExamples.foreign_packet_answer_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ClosedContinuationExamples.foreign_packet_answer_rejected

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ClosedContinuationExamples.formed_joint_selects_same_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ClosedContinuationExamples.formed_joint_selects_same_source

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ClosedContinuationExamples.generated_calls_and_allowances_retained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ClosedContinuationExamples.generated_calls_and_allowances_retained

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ClosedContinuationExamples.swapped_completion_and_allowance_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ClosedContinuationExamples.swapped_completion_and_allowance_rejected

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ClosedContinuationExamples.exhausted_tail_has_no_summary_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ClosedContinuationExamples.exhausted_tail_has_no_summary_input
