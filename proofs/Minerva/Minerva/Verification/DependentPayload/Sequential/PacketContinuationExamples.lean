import Minerva.Verification.DependentPayload.Sequential.PacketContinuation

/-! Generated-return controls for whole dependent packet continuations. -/

namespace Minerva.Verification.DependentPayload.Sequential.PacketContinuationExamples

open Aeneas Aeneas.Std Result CategoryTheory
open Minerva.Affect.DependentCode
open PacketContinuation

private def captures : Slice Bool := ⟨[], by simp⟩

private def guard : dependent_sequential.dispatcher.core.Term := .Parameter 0#usize

private def collected : dependent_payload.collection.Collection :=
  ⟨.One, _root_.DependentPayload.Collection.vector .One⟩

private def selection (value : Bool) : dependent_payload.continuation.Selection :=
  ⟨collected, .One value⟩

private def completion (value : Bool) : dependent_payload.continuation.Completion :=
  ⟨collected, .One value, .One (if value then .Two else .One)⟩

private theorem collected_returned :
    dependent_payload.continuation.collect .One 5#usize 8#usize =
      ok (.Ok collected, 3#usize) := by
  rw [dependent_payload.continuation.collect, _root_.DependentPayload.Collection.collect_exact]
  rfl

private theorem selected_returned (value : Bool) :
    dependent_payload.continuation.select collected (if value then 1#usize else 0#usize) =
      ok (.Ok (selection value)) := by
  cases value <;> rfl

private theorem completed_returned (value : Bool) :
    dependent_payload.continuation.Selection.finish (selection value) 3#usize =
      ok (.Ok (completion value), 2#usize) := by
  rw [dependent_payload.continuation.Selection.finish, _root_.DependentPayload.Continuation.advance_exact]
  cases value <;> rfl

private def successWitness (decision : Bool) :
    ActualReturn.SuccessPrefix .One 5#usize guard 0#usize 1#usize decision captures 8#usize
      (completion (!decision)) 2#usize where
  collected := collected
  afterCollect := 3#usize
  decision := decision
  selected := selection (!decision)
  collectedReturned := collected_returned
  guardReturned := by simp [guard, vav_core.core.evaluate]
  selectedReturned := by
    cases decision with
    | false => exact selected_returned true
    | true => exact selected_returned false
  completedReturned := completed_returned (!decision)

private def packet (decision : Bool) : ClosedContinuation.Packet :=
  ClosedContinuation.Packet.ofPrefix (successWitness decision)

/-- Same returned descriptor, different actual advanced children and successor widths. -/
theorem actual_children_and_widths :
    descriptor (packet true) = descriptor (packet false) ∧
      (actualOrdinal (packet true)).2.val = 1 ∧
      (actualOrdinal (packet false)).2.val = 2 ∧
      (actualOrdinal (packet true)).2.val + 1 = 2 ∧
      (actualOrdinal (packet false)).2.val + 1 = 3 ∧
      (⟨descriptor (packet true), (packet true).child⟩ : Packet .ordinal) =
        _root_.DependentPayload.Continuation.decode (packet true).completion.advanced :=
  ⟨rfl, rfl, rfl, rfl, rfl, child_packet_actual (packet true)⟩

private def wrongCompletion : dependent_payload.continuation.Completion :=
  ⟨collected, .One false, .One .Two⟩

/-- This coherent logical field deliberately has the wrong generated successor child. -/
private def coherentWrongEnv : BareEnv context Unit where
  root _ := 1
  packet family level _ lookup _ := by
    cases level with
    | zero =>
      cases family with
      | ordinal => exact _root_.DependentPayload.Continuation.decode wrongCompletion.advanced
      | bits => simp [context] at lookup
    | succ level => simp [context] at lookup

private theorem coherentWrongEnv_laws : EnvLaws coherentWrongEnv := by
  constructor
  intro family level origin lookup typing state
  cases level with
  | zero =>
    change some (⟨.ordinal, .root⟩ : FieldDecl) = some ⟨family, origin⟩ at lookup
    have same := Option.some.inj lookup
    have familySame := congrArg FieldDecl.family same
    have originSame := congrArg FieldDecl.origin same
    cases familySame
    cases originSame
    cases typing
    rfl
  | succ level => simp [context] at lookup

/-- Field coherence does not prove that a shape-valid completion was actually returned. -/
theorem coherent_fields_do_not_authenticate_success :
    EnvLaws coherentWrongEnv ∧
      (evalOperation fieldTyping coherentWrongEnv ()).1 = descriptor (packet true) ∧
      (evalOperation fieldTyping coherentWrongEnv ()).2.val = 2 ∧
      ¬ Nonempty (ActualReturn.SuccessPrefix .One 5#usize guard 0#usize 1#usize
        true captures 8#usize wrongCompletion 2#usize) := by
  refine ⟨coherentWrongEnv_laws, rfl, rfl, ?_⟩
  rintro ⟨foreign⟩
  have actual := ActualReturn.success_prefix_program (successWitness true)
  have returned := ActualReturn.success_prefix_program foreign
  rw [actual] at returned
  cases returned

private def patternExpr : Expr := .bitsPattern originExpr (.bit true) (.bit false)

private def fillExpr : Expr := .bitsFill originExpr (.bit true)

private def patternTyping : Has context patternExpr (.value .bits originExpr) :=
  .bitsPattern originTyping (.bit true) (.bit false)

private def fillTyping : Has context fillExpr (.value .bits originExpr) :=
  .bitsFill originTyping (.bit true)

private def capturedChildren : List (Nat × Scheduled.Code) :=
  [(5, .emit 2 patternExpr), (1, .emit 7 patternExpr)]

private noncomputable def capturedFormed : ∀ child ∈ capturedChildren,
    Scheduled.Formed context .bits originExpr child.2 := by
  classical
  intro child member
  by_cases first : child = (5, .emit 2 patternExpr)
  · subst child
    exact .emit patternTyping
  · have second : child = (1, .emit 7 patternExpr) := by
      simpa [capturedChildren, first] using member
    subst child
    exact .emit patternTyping

private def rawCode : Scheduled.Code :=
  .choice (.emit 8 fillExpr) (.gate 3 (.joinCaptured capturedChildren))

private noncomputable def program : PacketContinuation.Program where
  raw := rawCode
  context := contextFormed
  originTyping := originTyping
  formed := .choice (.emit fillTyping) (.gate (.joinCaptured capturedFormed))

private noncomputable def summary (decision : Bool) : Summary (packet decision) program :=
  Summary.certified (packet decision) program

private def patterned (decision : Bool) : Packet .bits :=
  ⟨actualOrdinal (packet decision), fun i => if i.val = 0 then true else false⟩

private def filled (decision : Bool) : Packet .bits :=
  ⟨actualOrdinal (packet decision), fun _ => true⟩

private theorem pattern_actual (decision : Bool) :
    evalOperation patternTyping returnedEnv (packet decision) = patterned decision := rfl

private theorem fill_actual (decision : Bool) :
    evalOperation fillTyping returnedEnv (packet decision) = filled decision := rfl

private theorem denotation (decision : Bool) (endpoint : Nat) :
    Scheduled.queryDen program.formed returnedEnv (packet decision) endpoint =
      (if 8 ≤ endpoint then [filled decision] else []) ++
        (if 3 ≤ endpoint then
          (if 5 ≤ endpoint then (if 2 ≤ endpoint then [patterned decision] else []) else []) ++
          (if 1 ≤ endpoint then (if 7 ≤ endpoint then [patterned decision] else []) else [])
        else []) := by
  simp [program, rawCode, capturedChildren, capturedFormed, Scheduled.queryDen_joinCaptured,
    Scheduled.queryCaptured_cons, fill_actual, pattern_actual]
  rfl

private theorem raw_admitted :
    ∃ checked, PacketContinuation.Program.admit rawCode = .ok checked := by
  have success : (match PacketContinuation.Program.admit rawCode with
    | .ok _ => true
    | .error _ => false) = true := by rfl'
  cases admitted : PacketContinuation.Program.admit rawCode with
  | ok checked => exact ⟨checked, rfl⟩
  | error error => rw [admitted] at success; cases success

private theorem checked_query (checked : {program : PacketContinuation.Program // program.raw = rawCode})
    (decision : Bool) (endpoint : Nat) :
    (Summary.certified (packet decision) checked.val).bank.query endpoint =
      Scheduled.queryDen program.formed returnedEnv (packet decision) endpoint := by
  rw [query_sound]
  rcases checked with ⟨⟨raw, contextProof, originProof, formed⟩, retained⟩
  change raw = program.raw at retained
  cases retained
  exact Scheduled.queryDen_coherent formed program.formed returnedEnv (packet decision) endpoint

/-- Raw admission certifies both actual returned children without caller-supplied derivations. -/
theorem raw_admission_certifies_actual_children :
    ∃ checked : {program : PacketContinuation.Program // program.raw = rawCode},
      ∃ first : Summary (packet true) checked.val,
      ∃ second : Summary (packet false) checked.val,
        PacketContinuation.Program.admit rawCode = .ok checked ∧
        admitSummary (packet true) rawCode = .ok ⟨checked, first⟩ ∧
        admitSummary (packet false) rawCode = .ok ⟨checked, second⟩ ∧
        checked.val.raw = rawCode ∧
        Scheduled.Replay.verify checked.val.formed returnedEnv (packet true)
          first.bank first.certificate = true ∧
        Scheduled.Replay.verify checked.val.formed returnedEnv (packet false)
          second.bank second.certificate = true ∧
        first.bank.query 5 = [patterned true] ∧
        second.bank.query 5 = [patterned false] ∧
        (patterned true).1.2.val + 1 = 2 ∧ (patterned false).1.2.val + 1 = 3 ∧
        (patterned true).2 (1 : Fin 2) = false ∧
        (patterned false).2 (2 : Fin 3) = false := by
  obtain ⟨checked, admitted⟩ := raw_admitted
  refine ⟨checked, Summary.certified (packet true) checked.val,
    Summary.certified (packet false) checked.val, admitted,
    admitSummary_ok admitted, admitSummary_ok admitted, checked.property,
    (Summary.certified (packet true) checked.val).accepted,
    (Summary.certified (packet false) checked.val).accepted, ?_, ?_, rfl, rfl, rfl, rfl⟩
  all_goals rw [checked_query, denotation]; simp

/-- Admission keeps source order, duplicate occurrences and captured timing in the accepted summary. -/
theorem raw_admission_retains_order_duplicates_and_timing :
    ∃ summary : Σ checked : {program : PacketContinuation.Program // program.raw = rawCode},
        Summary (packet true) checked.val,
      admitSummary (packet true) rawCode = .ok summary ∧
      summary.1.val.raw = rawCode ∧
      summary.2.bank.query 4 = [] ∧
      summary.2.bank.query 5 = [patterned true] ∧
      summary.2.bank.query 8 = [filled true, patterned true, patterned true] := by
  obtain ⟨checked, admitted⟩ := raw_admitted
  refine ⟨⟨checked, Summary.certified (packet true) checked.val⟩,
    admitSummary_ok admitted, checked.property, ?_, ?_, ?_⟩
  all_goals rw [checked_query, denotation]; simp

/-- Each admitted endpoint answer retains this complete invocation, actual origin and width. -/
theorem raw_admission_retains_all_endpoint_answers (decision : Bool) :
    ∃ summary : Σ checked : {program : PacketContinuation.Program // program.raw = rawCode},
        Summary (packet decision) checked.val,
      admitSummary (packet decision) rawCode = .ok summary ∧
      (∀ endpoint, (answerBank summary.2).query endpoint =
        (Scheduled.queryDen summary.1.val.formed returnedEnv (packet decision) endpoint).map
          (fun value => (⟨packet decision, value⟩ : Answer))) ∧
      ∀ endpoint answer, answer ∈ (answerBank summary.2).query endpoint →
        answer.packet = packet decision ∧ answer.value.1 = actualOrdinal (packet decision) ∧
          answer.value.1.2.val + 1 = (packet decision).child.val + 1 := by
  obtain ⟨checked, admitted⟩ := raw_admitted
  have accepted := admitSummary_ok (packet := packet decision) admitted
  refine ⟨⟨checked, Summary.certified (packet decision) checked.val⟩, accepted,
    fun endpoint => ?_, fun endpoint answer member => admitSummary_answers accepted member⟩
  exact ((admitSummary_sound accepted).2.2 endpoint).2

private def foreignOrigin : Expr := .pack .ordinal .root (.ordinalZero .root)

private def wrongOriginRaw : Scheduled.Code :=
  .emit 0 (.bitsFill foreignOrigin (.bit true))

private def wrongOriginError : Scheduled.Admission.Error :=
  .source [] ⟨[], .hasMismatch (.value .bits originExpr) (.value .bits foreignOrigin)⟩

/-- Admission compares the entire dependent origin and distinguishes values from reads. -/
theorem direct_origin_and_sort_errors :
    PacketContinuation.Program.admit wrongOriginRaw = .error wrongOriginError ∧
      PacketContinuation.Program.admit (.emit 0 (.bit true)) =
        .error (.source [] ⟨[], .hasMismatch (.value .bits originExpr) (.read .bool)⟩) := by
  constructor <;> rfl'

private def nestedWrongRaw : Scheduled.Code :=
  .choice (.emit 8 fillExpr)
    (.gate 3 (.joinCaptured
      [(5, .emit 2 patternExpr),
        (1, .joinCaptured
          [(4, .empty), (4, .emit 7 (.bitsPattern originExpr (.bit true) (.field 1)))])]))

/-- Nested diagnostics address captured occurrences, including their full expression child path. -/
theorem nested_captured_error_path :
    PacketContinuation.Program.admit nestedWrongRaw =
      .error (.source [.choiceRight, .gateChild, .capturedChild 1, .capturedChild 1]
        ⟨[.bitsPatternRest], .missingField 1 1⟩) := by rfl'

theorem refused_raw_cannot_create_accepted_result (decision : Bool) :
    admitSummary (packet decision) wrongOriginRaw = .error wrongOriginError ∧
      (¬∃ summary, admitSummary (packet decision) wrongOriginRaw = .ok summary) ∧
      ¬∃ checked : PacketContinuation.Program, checked.raw = wrongOriginRaw := by
  have refused := admitSummary_error (packet := packet decision) direct_origin_and_sort_errors.1
  refine ⟨refused, ?_, (admitSummary_refused_iff (packet decision) wrongOriginRaw).mp ⟨_, refused⟩⟩
  rintro ⟨summary, accepted⟩
  rw [refused] at accepted
  cases accepted

/-- One finite raw program computes new vectors over the two actual returned children. -/
theorem typed_values_have_actual_dependent_widths :
    (summary true).bank.query 5 = [patterned true] ∧
      (summary false).bank.query 5 = [patterned false] ∧
      (patterned true).1.2.val + 1 = 2 ∧ (patterned false).1.2.val + 1 = 3 ∧
      (patterned true).2 (0 : Fin 2) = true ∧
      (patterned true).2 (1 : Fin 2) = false ∧
      (patterned false).2 (2 : Fin 3) = false := by
  refine ⟨?_, ?_, rfl, rfl, rfl, rfl, rfl⟩
  all_goals rw [query_sound, denotation]; simp

/-- Order, repeated occurrences and both captured releases survive certification. -/
theorem ordered_duplicate_and_max_timing :
    (summary true).bank.query 4 = [] ∧
      (summary true).bank.query 5 = [patterned true] ∧
      (summary true).bank.query 8 = [filled true, patterned true, patterned true] := by
  refine ⟨?_, ?_, ?_⟩
  all_goals rw [query_sound, denotation]; simp

private theorem reject_at (candidate : Minerva.Affect.ScheduleBank.Bank (Packet .bits))
    (certificate : Scheduled.Replay.Certificate .bits) (endpoint : Nat)
    (different : candidate.query endpoint ≠
      Scheduled.queryDen program.formed returnedEnv (packet true) endpoint) :
    Scheduled.Replay.verify program.formed returnedEnv (packet true) candidate certificate = false := by
  cases checked : Scheduled.Replay.verify program.formed returnedEnv (packet true) candidate certificate with
  | false => rfl
  | true =>
    exact False.elim (different
      (Scheduled.Replay.verify_sound program.formed returnedEnv (packet true)
        candidate certificate checked endpoint))

private def oldOrigin : Packet .ordinal := ⟨(1 : Fin 3), (0 : Fin 3)⟩

private def oldValue : Packet .bits := ⟨oldOrigin, fun _ => true⟩

/-- A pre-advance origin has width one and cannot authenticate an actual width-two emission. -/
theorem pre_advance_origin_and_width_rejected :
    oldValue.1.1 = (patterned true).1.1 ∧ oldValue.1.2.val + 1 = 1 ∧
      Scheduled.Replay.verify program.formed returnedEnv (packet true)
        [⟨8, filled true⟩, ⟨5, oldValue⟩, ⟨7, patterned true⟩]
        (summary true).certificate = false := by
  refine ⟨rfl, rfl, ?_⟩
  apply reject_at _ _ 5
  rw [denotation]
  simp only [Minerva.Affect.ScheduleBank.Bank.query_cons, Minerva.Affect.ScheduleBank.Bank.query_nil]
  simp only [show 5 ≤ 5 by omega, show ¬8 ≤ 5 by omega, show 3 ≤ 5 by omega,
    show 2 ≤ 5 by omega, show 1 ≤ 5 by omega, show ¬7 ≤ 5 by omega, if_true, if_false,
    List.nil_append, List.append_nil]
  intro same
  have values := List.cons.inj same |>.1
  have children := congrArg (fun value : Packet .bits => value.1.2.val) values
  cases children

private theorem filled_ne_patterned : filled true ≠ patterned true := by
  intro same
  have children : (fun _ : Fin 2 => true) =
      (fun i : Fin 2 => if i.val = 0 then true else false) :=
    eq_of_heq (Sigma.mk.inj same).2
  have coordinate := congrFun children (1 : Fin 2)
  cases coordinate

/-- A changed Boolean coordinate is rejected even when the complete origin agrees. -/
theorem altered_coordinate_rejected :
    (filled true).1 = (patterned true).1 ∧
      Scheduled.Replay.verify program.formed returnedEnv (packet true)
        [⟨8, filled true⟩, ⟨5, filled true⟩, ⟨7, patterned true⟩]
        (summary true).certificate = false := by
  refine ⟨rfl, ?_⟩
  apply reject_at _ _ 5
  rw [denotation]
  simp only [Minerva.Affect.ScheduleBank.Bank.query_cons, Minerva.Affect.ScheduleBank.Bank.query_nil]
  simp only [show 5 ≤ 5 by omega, show ¬8 ≤ 5 by omega, show 3 ≤ 5 by omega,
    show 2 ≤ 5 by omega, show 1 ≤ 5 by omega, show ¬7 ≤ 5 by omega, if_true, if_false,
    List.nil_append, List.append_nil]
  intro same
  exact filled_ne_patterned (List.cons.inj same).1

theorem release_sorting_and_duplicate_erasure_rejected :
    Scheduled.Replay.verify program.formed returnedEnv (packet true)
      [⟨5, patterned true⟩, ⟨7, patterned true⟩, ⟨8, filled true⟩]
      (summary true).certificate = false ∧
      Scheduled.Replay.verify program.formed returnedEnv (packet true)
        [⟨8, filled true⟩, ⟨5, patterned true⟩] (summary true).certificate = false := by
  constructor
  · apply reject_at _ _ 8
    rw [denotation]
    simp only [Minerva.Affect.ScheduleBank.Bank.query_cons, Minerva.Affect.ScheduleBank.Bank.query_nil]
    simp only [show 5 ≤ 8 by omega, show 7 ≤ 8 by omega, show 8 ≤ 8 by omega,
      show 3 ≤ 8 by omega, show 2 ≤ 8 by omega, show 1 ≤ 8 by omega, if_true]
    intro same
    exact filled_ne_patterned (List.cons.inj same).1.symm
  · apply reject_at _ _ 8
    rw [denotation]
    simp only [Minerva.Affect.ScheduleBank.Bank.query_cons, Minerva.Affect.ScheduleBank.Bank.query_nil]
    simp only [show 5 ≤ 8 by omega, show 7 ≤ 8 by omega, show 8 ≤ 8 by omega,
      show 3 ≤ 8 by omega, show 2 ≤ 8 by omega, show 1 ≤ 8 by omega, if_true]
    intro same
    have lengths := congrArg List.length same
    cases lengths

theorem premature_captured_release_rejected :
    Scheduled.Replay.verify program.formed returnedEnv (packet true)
      [⟨8, filled true⟩, ⟨3, patterned true⟩, ⟨7, patterned true⟩]
      (summary true).certificate = false := by
  apply reject_at _ _ 3
  rw [denotation]
  simp [Minerva.Affect.ScheduleBank.Bank.query]

theorem all_endpoints_retain_complete_return (decision : Bool) (endpoint : Nat) :
    (answerBank (summary decision)).query endpoint =
      (Scheduled.queryDen program.formed returnedEnv (packet decision) endpoint).map
        (fun value => (⟨packet decision, value⟩ : Answer)) :=
  tagged_query_sound (summary decision) endpoint

theorem certified_members_retain_packet_origin_and_width (decision : Bool)
    {endpoint : Nat} {answer : Answer}
    (member : answer ∈ (answerBank (summary decision)).query endpoint) :
    answer.packet = packet decision ∧ answer.value.1 = actualOrdinal (packet decision) ∧
      answer.value.1.2.val + 1 = (packet decision).child.val + 1 :=
  ⟨answer_packet (summary decision) member, answer_origin (summary decision) member,
    answer_width (summary decision) member⟩

/-- A correct value cannot be retagged with another actual invocation. -/
theorem foreign_return_packet_rejected (endpoint : Nat) :
    (⟨packet false, patterned true⟩ : Answer) ∉ (answerBank (summary true)).query endpoint := by
  intro member
  have same := answer_packet (summary true) member
  have heads := congrArg (fun returned : ClosedContinuation.Packet => returned.call.head) same
  cases heads

theorem nonidentity_host_keeps_actual_origin (answer : Answer) :
    answer ∈ ((answerBank (summary true)).behavior 3).app
        (homOfLE (show (3 : Nat) ≤ 5 by omega)) ↔
      answer.packet = packet true ∧ answer.value = patterned true := by
  classical
  change answer ∈ ((answerBank (summary true)).query 5).toFinset ↔ _
  rw [List.mem_toFinset, answer_mem_iff, denotation]
  simp

theorem certified_origin_agrees_with_actual_joint (world : Nat)
    (profile : MinervaOrder.FutureEvidence.Behavior
      (Minerva.Affect.ScheduleBank.values Bool) world) :
    (patterned true).1 = (⟨descriptor (packet true),
      (StableFormation.formedJoint (A := Minerva.Affect.ScheduleBank.values Bool)
        (packet true).continuation_return world profile).2.down⟩ : Packet .ordinal) :=
  (formedJoint_actual (packet true) world profile).2.symm

theorem admission_and_work_remain_separate :
    (packet true).call.before = 8#usize ∧ (packet true).afterCollect = 3#usize ∧
      (packet true).after = 2#usize ∧
      dependent_sequential.Program.new (packet true).call.program.source captures 8#usize =
        ok (.Ok (packet true).call.program, 0#usize) ∧
      dependent_sequential.run (packet true).call.program.source true captures 8#usize 8#usize =
        ok (.Ok (packet true).completion, 0#usize, 2#usize) := by
  have admitted : dependent_sequential.Program.new (packet true).call.program.source captures 8#usize =
      ok (.Ok (packet true).call.program, 0#usize) := by
    rw [_root_.DependentPayload.Sequential.new_exact]
    rfl
  exact ⟨rfl, rfl, rfl, admitted, (packet true).admitted_return admitted⟩

private theorem collected_exhausted :
    dependent_payload.continuation.collect .One 5#usize 5#usize =
      ok (.Ok collected, 0#usize) := by
  rw [dependent_payload.continuation.collect, _root_.DependentPayload.Collection.collect_exact]
  rfl

private def refusalWitness :
    ActualReturn.RefusalPrefix .One 5#usize guard 0#usize 1#usize true captures 5#usize
      (.Tail collected (.One false)) 0#usize :=
  .finish collected 0#usize true (selection false) _ 0#usize collected_exhausted
    (by simp [guard, vav_core.core.evaluate]) (selected_returned false) (by
      rw [dependent_payload.continuation.Selection.finish, _root_.DependentPayload.Continuation.advance_exact]
      rfl)

/-- A real generated tail refusal retains its prefix but supplies no continuation packet. -/
theorem generated_refusal_cannot_supply_packet :
    dependent_sequential.Program.run
        ⟨ActualReturn.source .One 5#usize guard 0#usize 1#usize, captures⟩ true 5#usize =
      ok (.Err (.Effect (.Tail collected (.One false))), 0#usize) ∧
      ¬∃ candidate : ClosedContinuation.Packet,
        candidate.call = ⟨.One, 5#usize, guard, 0#usize, 1#usize, true, captures, 5#usize⟩ :=
  ⟨ActualReturn.refusal_prefix_program refusalWitness,
    ClosedContinuation.no_packet_of_refusal (ActualReturn.refusal_prefix_program refusalWitness)⟩

/-- Mathematical source admission cannot furnish a missing successful generated producer return. -/
theorem raw_admission_does_not_supply_producer_return :
    (∃ checked, PacketContinuation.Program.admit rawCode = .ok checked) ∧
      ¬∃ returned : ClosedContinuation.Packet,
        returned.call = ⟨.One, 5#usize, guard, 0#usize, 1#usize, true, captures, 5#usize⟩ ∧
        ∃ summary, admitSummary returned rawCode = .ok summary := by
  refine ⟨raw_admitted, ?_⟩
  rintro ⟨returned, same, summary, accepted⟩
  exact generated_refusal_cannot_supply_packet.2 ⟨returned, same⟩

end Minerva.Verification.DependentPayload.Sequential.PacketContinuationExamples

/-- info: 'Minerva.Verification.DependentPayload.Sequential.PacketContinuationExamples.actual_children_and_widths' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.PacketContinuationExamples.actual_children_and_widths

/-- info: 'Minerva.Verification.DependentPayload.Sequential.PacketContinuationExamples.coherent_fields_do_not_authenticate_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.PacketContinuationExamples.coherent_fields_do_not_authenticate_success

/-- info: 'Minerva.Verification.DependentPayload.Sequential.PacketContinuationExamples.typed_values_have_actual_dependent_widths' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.PacketContinuationExamples.typed_values_have_actual_dependent_widths

/-- info: 'Minerva.Verification.DependentPayload.Sequential.PacketContinuationExamples.ordered_duplicate_and_max_timing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.PacketContinuationExamples.ordered_duplicate_and_max_timing

/-- info: 'Minerva.Verification.DependentPayload.Sequential.PacketContinuationExamples.pre_advance_origin_and_width_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.PacketContinuationExamples.pre_advance_origin_and_width_rejected

/-- info: 'Minerva.Verification.DependentPayload.Sequential.PacketContinuationExamples.altered_coordinate_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.PacketContinuationExamples.altered_coordinate_rejected

/-- info: 'Minerva.Verification.DependentPayload.Sequential.PacketContinuationExamples.release_sorting_and_duplicate_erasure_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.PacketContinuationExamples.release_sorting_and_duplicate_erasure_rejected

/-- info: 'Minerva.Verification.DependentPayload.Sequential.PacketContinuationExamples.premature_captured_release_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.PacketContinuationExamples.premature_captured_release_rejected

/-- info: 'Minerva.Verification.DependentPayload.Sequential.PacketContinuationExamples.all_endpoints_retain_complete_return' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.PacketContinuationExamples.all_endpoints_retain_complete_return

/-- info: 'Minerva.Verification.DependentPayload.Sequential.PacketContinuationExamples.certified_members_retain_packet_origin_and_width' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.PacketContinuationExamples.certified_members_retain_packet_origin_and_width

/-- info: 'Minerva.Verification.DependentPayload.Sequential.PacketContinuationExamples.foreign_return_packet_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.PacketContinuationExamples.foreign_return_packet_rejected

/-- info: 'Minerva.Verification.DependentPayload.Sequential.PacketContinuationExamples.nonidentity_host_keeps_actual_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.PacketContinuationExamples.nonidentity_host_keeps_actual_origin

/-- info: 'Minerva.Verification.DependentPayload.Sequential.PacketContinuationExamples.certified_origin_agrees_with_actual_joint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.PacketContinuationExamples.certified_origin_agrees_with_actual_joint

/-- info: 'Minerva.Verification.DependentPayload.Sequential.PacketContinuationExamples.admission_and_work_remain_separate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.PacketContinuationExamples.admission_and_work_remain_separate

/-- info: 'Minerva.Verification.DependentPayload.Sequential.PacketContinuationExamples.generated_refusal_cannot_supply_packet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.PacketContinuationExamples.generated_refusal_cannot_supply_packet

/-- info: 'Minerva.Verification.DependentPayload.Sequential.PacketContinuationExamples.raw_admission_certifies_actual_children' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.PacketContinuationExamples.raw_admission_certifies_actual_children

/-- info: 'Minerva.Verification.DependentPayload.Sequential.PacketContinuationExamples.raw_admission_retains_order_duplicates_and_timing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.PacketContinuationExamples.raw_admission_retains_order_duplicates_and_timing

/-- info: 'Minerva.Verification.DependentPayload.Sequential.PacketContinuationExamples.raw_admission_retains_all_endpoint_answers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.PacketContinuationExamples.raw_admission_retains_all_endpoint_answers

/-- info: 'Minerva.Verification.DependentPayload.Sequential.PacketContinuationExamples.direct_origin_and_sort_errors' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.PacketContinuationExamples.direct_origin_and_sort_errors

/-- info: 'Minerva.Verification.DependentPayload.Sequential.PacketContinuationExamples.nested_captured_error_path' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.PacketContinuationExamples.nested_captured_error_path

/-- info: 'Minerva.Verification.DependentPayload.Sequential.PacketContinuationExamples.refused_raw_cannot_create_accepted_result' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.PacketContinuationExamples.refused_raw_cannot_create_accepted_result

/-- info: 'Minerva.Verification.DependentPayload.Sequential.PacketContinuationExamples.raw_admission_does_not_supply_producer_return' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.PacketContinuationExamples.raw_admission_does_not_supply_producer_return
