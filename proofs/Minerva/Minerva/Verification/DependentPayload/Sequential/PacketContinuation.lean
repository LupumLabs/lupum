import Minerva.Verification.DependentPayload.Sequential.ClosedContinuation
import Minerva.Affect.DependentCode.ScheduledAdmission
import Minerva.Affect.DependentCode.ScheduledCertificate
import Minerva.Affect.ScheduleBank.Host

/-! Whole dependent continuations over the actual generated advancement packet. -/

namespace Minerva.Verification.DependentPayload.Sequential.PacketContinuation

open Aeneas Aeneas.Std Result CategoryTheory
open Minerva.Affect.DependentCode
open MinervaOrder.FutureEvidence
open scoped Classical

universe u

def context : Context := [⟨.ordinal, .root⟩]

def contextFormed : CtxOK context := .append .nil .root

def fieldTyping : Has context (.field 0) (.value .ordinal .root) :=
  .field rfl .root

def originExpr : Expr := .pack .ordinal .root (.field 0)

def originTyping : Has context originExpr (.read (.packet .ordinal)) :=
  .pack .root fieldTyping

def descriptor (packet : ClosedContinuation.Packet) : Fin 3 :=
  (_root_.DependentPayload.Collection.decode packet.completion.selected).1

def actualOrdinal (packet : ClosedContinuation.Packet) : Packet .ordinal :=
  _root_.DependentPayload.Continuation.decode packet.completion.advanced

theorem actualOrdinal_origin (packet : ClosedContinuation.Packet) :
    (actualOrdinal packet).1 = descriptor packet := by
  exact congrArg Sigma.fst packet.prefix.checked.2.2

/-- The lookup carries the complete returned advancement before any origin law is used. -/
def returnedEnv : BareEnv context ClosedContinuation.Packet where
  root := descriptor
  packet family level _ lookup packet := by
    cases level with
    | zero =>
      cases family with
      | ordinal => exact actualOrdinal packet
      | bits => simp [context] at lookup
    | succ level => simp [context] at lookup

private theorem lookup_fields {family : Family} {level : Nat} {origin : Expr}
    (lookup : context[level]? = some ⟨family, origin⟩) :
    family = .ordinal ∧ level = 0 ∧ origin = .root := by
  cases level with
  | zero =>
    change some (⟨.ordinal, .root⟩ : FieldDecl) = some ⟨family, origin⟩ at lookup
    have same := Option.some.inj lookup
    exact ⟨(congrArg FieldDecl.family same).symm, rfl,
      (congrArg FieldDecl.origin same).symm⟩
  | succ level => simp [context] at lookup

/-- Generated return evidence supplies field coherence; the raw record shape does not. -/
theorem returnedEnv_laws : EnvLaws returnedEnv := by
  constructor
  intro family level origin lookup typing packet
  obtain ⟨rfl, rfl, rfl⟩ := lookup_fields lookup
  cases typing
  exact actualOrdinal_origin packet

theorem field_actual (packet : ClosedContinuation.Packet) :
    evalOperation fieldTyping returnedEnv packet = actualOrdinal packet := rfl

theorem origin_actual (packet : ClosedContinuation.Packet) :
    evalOperation originTyping returnedEnv packet = actualOrdinal packet := rfl

/-- Reassembling the transported child recovers the exact returned whole packet. -/
theorem child_packet_actual (packet : ClosedContinuation.Packet) :
    (⟨descriptor packet, packet.child⟩ : Packet .ordinal) = actualOrdinal packet := by
  apply Sigma.ext (actualOrdinal_origin packet).symm
  unfold ClosedContinuation.Packet.child _root_.DependentPayload.Continuation.Checked.value
    actualOrdinal
  exact eqRec_heq_iff_heq.mpr HEq.rfl

variable {C : Type u} [Category.{u} C] {A : C ⥤ Type u}

theorem formedJoint_actual (packet : ClosedContinuation.Packet) (world : C)
    (profile : Behavior A world) :
    (StableFormation.formedJoint (A := A) packet.continuation_return world profile).1.down = packet.parent ∧
      (⟨descriptor packet,
        (StableFormation.formedJoint (A := A) packet.continuation_return world profile).2.down⟩ :
          Packet .ordinal) = actualOrdinal packet :=
  ⟨packet.formedJoint_agreement world profile |>.1, child_packet_actual packet⟩

/-- Captured constructor data produces new whole bits packets over the actual ordinal. -/
abbrev Program := Scheduled.Program context .bits originExpr

/-- Check supplied raw code in the context of the complete actual returned ordinal. -/
def Program.admit (raw : Scheduled.Code) :
    Except Scheduled.Admission.Error {program : Program // program.raw = raw} :=
  Scheduled.Admission.admit context .bits originExpr raw

theorem Program.admit_complete (program : Program) :
    ∃ checked, Program.admit program.raw = .ok checked :=
  Scheduled.Admission.admit_complete program

abbrev Summary (packet : ClosedContinuation.Packet) (program : Program) :=
  Scheduled.Summary program returnedEnv packet

def Summary.certified (packet : ClosedContinuation.Packet) (program : Program) :
    Summary packet program :=
  Scheduled.Program.certified program returnedEnv packet

/-- Admission and independent replay certification need only raw code and the actual return. -/
def admitSummary (packet : ClosedContinuation.Packet) (raw : Scheduled.Code) :
    Except Scheduled.Admission.Error
      (Σ checked : {program : Program // program.raw = raw}, Summary packet checked.val) :=
  match Program.admit raw with
  | .error error => .error error
  | .ok checked => .ok ⟨checked, Summary.certified packet checked.val⟩

theorem admitSummary_ok {packet : ClosedContinuation.Packet} {raw : Scheduled.Code}
    {checked : {program : Program // program.raw = raw}}
    (admitted : Program.admit raw = .ok checked) :
    admitSummary packet raw = .ok ⟨checked, Summary.certified packet checked.val⟩ := by
  simp only [admitSummary, admitted]

theorem admitSummary_error {packet : ClosedContinuation.Packet} {raw : Scheduled.Code}
    {error : Scheduled.Admission.Error} (refused : Program.admit raw = .error error) :
    admitSummary packet raw = .error error := by
  simp only [admitSummary, refused]

theorem admitSummary_complete (packet : ClosedContinuation.Packet) (program : Program) :
    ∃ summary, admitSummary packet program.raw = .ok summary := by
  obtain ⟨checked, admitted⟩ := Program.admit_complete program
  exact ⟨⟨checked, Summary.certified packet checked.val⟩, admitSummary_ok admitted⟩

/-- A refused raw source has no admitted program from which an accepted summary can be made. -/
theorem admitSummary_refused_iff (packet : ClosedContinuation.Packet) (raw : Scheduled.Code) :
    (∃ error, admitSummary packet raw = .error error) ↔
      ¬∃ program : Program, program.raw = raw := by
  constructor
  · rintro ⟨error, refused⟩ ⟨program, same⟩
    subst raw
    obtain ⟨summary, accepted⟩ := admitSummary_complete packet program
    rw [accepted] at refused
    cases refused
  · intro impossible
    cases admitted : Program.admit raw with
    | error error => exact ⟨error, admitSummary_error admitted⟩
    | ok checked => exact False.elim (impossible ⟨checked.val, checked.property⟩)

/-- The complete original invocation and its return evidence accompany every new value. -/
structure Answer where
  packet : ClosedContinuation.Packet
  value : Packet .bits

def answerBank {packet : ClosedContinuation.Packet} {program : Program}
    (summary : Summary packet program) : Minerva.Affect.ScheduleBank.Bank Answer :=
  Minerva.Affect.ScheduleBank.Bank.map (fun value => ⟨packet, value⟩) summary.bank

/-- Independent replay binds all ordered endpoint answers to this captured program and return. -/
theorem query_sound {packet : ClosedContinuation.Packet} {program : Program}
    (summary : Summary packet program) (endpoint : Nat) :
    summary.bank.query endpoint = Scheduled.queryDen program.formed returnedEnv packet endpoint :=
  Scheduled.query_sound summary endpoint

theorem query_origin {packet : ClosedContinuation.Packet} {program : Program}
    (summary : Summary packet program) {endpoint : Nat} {value : Packet .bits}
    (member : value ∈ summary.bank.query endpoint) : value.1 = actualOrdinal packet := by
  rw [query_sound summary endpoint] at member
  exact Scheduled.queryDen_origin program.formed originTyping returnedEnv returnedEnv_laws
    packet endpoint member

theorem tagged_query_sound {packet : ClosedContinuation.Packet} {program : Program}
    (summary : Summary packet program) (endpoint : Nat) :
    (answerBank summary).query endpoint =
      (Scheduled.queryDen program.formed returnedEnv packet endpoint).map
        (fun value => (⟨packet, value⟩ : Answer)) := by
  rw [answerBank, Minerva.Affect.ScheduleBank.Bank.query_map, query_sound summary endpoint]

theorem answer_mem_iff {packet : ClosedContinuation.Packet} {program : Program}
    (summary : Summary packet program) (endpoint : Nat) (answer : Answer) :
    answer ∈ (answerBank summary).query endpoint ↔
      answer.packet = packet ∧
        answer.value ∈ Scheduled.queryDen program.formed returnedEnv packet endpoint := by
  rw [tagged_query_sound summary endpoint]
  constructor
  · intro member
    obtain ⟨value, retained, same⟩ := List.mem_map.mp member
    cases same
    exact ⟨rfl, retained⟩
  · rintro ⟨same, retained⟩
    refine List.mem_map.mpr ⟨answer.value, retained, ?_⟩
    cases answer with
    | mk actual value => cases same; rfl

theorem answer_packet {packet : ClosedContinuation.Packet} {program : Program}
    (summary : Summary packet program) {endpoint : Nat} {answer : Answer}
    (member : answer ∈ (answerBank summary).query endpoint) : answer.packet = packet :=
  ((answer_mem_iff summary endpoint answer).mp member).1

theorem answer_origin {packet : ClosedContinuation.Packet} {program : Program}
    (summary : Summary packet program) {endpoint : Nat} {answer : Answer}
    (member : answer ∈ (answerBank summary).query endpoint) :
    answer.value.1 = actualOrdinal packet :=
  Scheduled.queryDen_origin program.formed originTyping returnedEnv returnedEnv_laws
    packet endpoint ((answer_mem_iff summary endpoint answer).mp member).2

theorem answer_width {packet : ClosedContinuation.Packet} {program : Program}
    (summary : Summary packet program) {endpoint : Nat} {answer : Answer}
    (member : answer ∈ (answerBank summary).query endpoint) :
    answer.value.1.2.val + 1 = packet.child.val + 1 := by
  have origin := congrArg (fun ordinal : Packet .ordinal => ordinal.2.val + 1)
    (answer_origin summary member)
  exact origin.trans (congrArg (fun value : Nat => value + 1) packet.child_actual.1.symm)

/-- Successful admission retains the exact source and replayed ordered answers at every endpoint. -/
theorem admitSummary_sound {packet : ClosedContinuation.Packet} {raw : Scheduled.Code}
    {summary : Σ checked : {program : Program // program.raw = raw}, Summary packet checked.val}
    (_admitted : admitSummary packet raw = .ok summary) :
    summary.1.val.raw = raw ∧
      Scheduled.Replay.verify summary.1.val.formed returnedEnv packet
        summary.2.bank summary.2.certificate = true ∧
      ∀ endpoint,
        summary.2.bank.query endpoint =
          Scheduled.queryDen summary.1.val.formed returnedEnv packet endpoint ∧
        (answerBank summary.2).query endpoint =
          (Scheduled.queryDen summary.1.val.formed returnedEnv packet endpoint).map
            (fun value => (⟨packet, value⟩ : Answer)) :=
  ⟨summary.1.property, summary.2.accepted,
    fun endpoint => ⟨query_sound summary.2 endpoint, tagged_query_sound summary.2 endpoint⟩⟩

/-- Every admitted answer carries the whole actual generated return and its child-dependent width. -/
theorem admitSummary_answers {packet : ClosedContinuation.Packet} {raw : Scheduled.Code}
    {summary : Σ checked : {program : Program // program.raw = raw}, Summary packet checked.val}
    (_admitted : admitSummary packet raw = .ok summary) {endpoint : Nat} {answer : Answer}
    (member : answer ∈ (answerBank summary.2).query endpoint) :
    answer.packet = packet ∧ answer.value.1 = actualOrdinal packet ∧
      answer.value.1.2.val + 1 = packet.child.val + 1 :=
  ⟨answer_packet summary.2 member, answer_origin summary.2 member, answer_width summary.2 member⟩

theorem answer_formedJoint_origin {packet : ClosedContinuation.Packet} {program : Program}
    (summary : Summary packet program) {endpoint : Nat} {answer : Answer}
    (member : answer ∈ (answerBank summary).query endpoint) (world : C)
    (profile : Behavior A world) :
    answer.value.1 = (⟨descriptor packet,
      (StableFormation.formedJoint (A := A) packet.continuation_return world profile).2.down⟩ :
        Packet .ordinal) :=
  (answer_origin summary member).trans (formedJoint_actual packet world profile).2.symm

theorem host_app {packet : ClosedContinuation.Packet} {program : Program}
    (summary : Summary packet program) {anchor endpoint : Nat} (arrow : anchor ⟶ endpoint) :
    ((answerBank summary).behavior anchor).app arrow =
      ((Scheduled.queryDen program.formed returnedEnv packet endpoint).map
        (fun value => (⟨packet, value⟩ : Answer))).toFinset := by
  classical
  rw [Minerva.Affect.ScheduleBank.Bank.behavior_app, tagged_query_sound summary endpoint]

theorem observe_true {packet : ClosedContinuation.Packet} {program : Program}
    (summary : Summary packet program) (predicate : Answer → Bool) (anchor : Nat) :
    Minerva.Affect.ScheduleBank.Bank.observe predicate (answerBank summary) = true ↔
      ∃ endpoint, ∃ _arrow : anchor ⟶ endpoint,
        ∃ value ∈ Scheduled.queryDen program.formed returnedEnv packet endpoint,
          predicate ⟨packet, value⟩ = true := by
  classical
  rw [Minerva.Affect.ScheduleBank.Bank.observe_host_true (answerBank summary) predicate anchor]
  constructor
  · rintro ⟨endpoint, arrow, answer, member, accepted⟩
    rw [host_app summary arrow] at member
    obtain ⟨value, retained, same⟩ := List.mem_map.mp (List.mem_toFinset.mp member)
    cases same
    exact ⟨endpoint, arrow, value, retained, accepted⟩
  · rintro ⟨endpoint, arrow, value, retained, accepted⟩
    refine ⟨endpoint, arrow, ⟨packet, value⟩, ?_, accepted⟩
    rw [host_app summary arrow]
    exact List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨value, retained, (rfl : (⟨packet, value⟩ : Answer) = ⟨packet, value⟩)⟩)

theorem observe_false {packet : ClosedContinuation.Packet} {program : Program}
    (summary : Summary packet program) (predicate : Answer → Bool) (anchor : Nat) :
    Minerva.Affect.ScheduleBank.Bank.observe predicate (answerBank summary) = false ↔
      ¬∃ endpoint, ∃ _arrow : anchor ⟶ endpoint,
        ∃ value ∈ Scheduled.queryDen program.formed returnedEnv packet endpoint,
          predicate ⟨packet, value⟩ = true := by
  rw [← observe_true summary predicate anchor]
  cases Minerva.Affect.ScheduleBank.Bank.observe predicate (answerBank summary) <;> simp

end Minerva.Verification.DependentPayload.Sequential.PacketContinuation

/-- info: 'Minerva.Verification.DependentPayload.Sequential.PacketContinuation.context' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.PacketContinuation.context

/-- info: 'Minerva.Verification.DependentPayload.Sequential.PacketContinuation.contextFormed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.PacketContinuation.contextFormed

/-- info: 'Minerva.Verification.DependentPayload.Sequential.PacketContinuation.fieldTyping' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.PacketContinuation.fieldTyping

/-- info: 'Minerva.Verification.DependentPayload.Sequential.PacketContinuation.originExpr' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.PacketContinuation.originExpr

/-- info: 'Minerva.Verification.DependentPayload.Sequential.PacketContinuation.originTyping' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.PacketContinuation.originTyping

/-- info: 'Minerva.Verification.DependentPayload.Sequential.PacketContinuation.descriptor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.PacketContinuation.descriptor

/-- info: 'Minerva.Verification.DependentPayload.Sequential.PacketContinuation.actualOrdinal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.PacketContinuation.actualOrdinal

/-- info: 'Minerva.Verification.DependentPayload.Sequential.PacketContinuation.actualOrdinal_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.PacketContinuation.actualOrdinal_origin

/-- info: 'Minerva.Verification.DependentPayload.Sequential.PacketContinuation.returnedEnv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.PacketContinuation.returnedEnv

/-- info: 'Minerva.Verification.DependentPayload.Sequential.PacketContinuation.returnedEnv_laws' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.PacketContinuation.returnedEnv_laws

/-- info: 'Minerva.Verification.DependentPayload.Sequential.PacketContinuation.field_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.PacketContinuation.field_actual

/-- info: 'Minerva.Verification.DependentPayload.Sequential.PacketContinuation.origin_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.PacketContinuation.origin_actual

/-- info: 'Minerva.Verification.DependentPayload.Sequential.PacketContinuation.child_packet_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.PacketContinuation.child_packet_actual

/-- info: 'Minerva.Verification.DependentPayload.Sequential.PacketContinuation.formedJoint_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.PacketContinuation.formedJoint_actual

/-- info: 'Minerva.Verification.DependentPayload.Sequential.PacketContinuation.Program' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.PacketContinuation.Program

/-- info: 'Minerva.Verification.DependentPayload.Sequential.PacketContinuation.Summary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.PacketContinuation.Summary

/-- info: 'Minerva.Verification.DependentPayload.Sequential.PacketContinuation.Summary.certified' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.PacketContinuation.Summary.certified

/-- info: 'Minerva.Verification.DependentPayload.Sequential.PacketContinuation.Answer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.PacketContinuation.Answer

/-- info: 'Minerva.Verification.DependentPayload.Sequential.PacketContinuation.answerBank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.PacketContinuation.answerBank

/-- info: 'Minerva.Verification.DependentPayload.Sequential.PacketContinuation.query_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.PacketContinuation.query_sound

/-- info: 'Minerva.Verification.DependentPayload.Sequential.PacketContinuation.query_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.PacketContinuation.query_origin

/-- info: 'Minerva.Verification.DependentPayload.Sequential.PacketContinuation.tagged_query_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.PacketContinuation.tagged_query_sound

/-- info: 'Minerva.Verification.DependentPayload.Sequential.PacketContinuation.answer_mem_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.PacketContinuation.answer_mem_iff

/-- info: 'Minerva.Verification.DependentPayload.Sequential.PacketContinuation.answer_packet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.PacketContinuation.answer_packet

/-- info: 'Minerva.Verification.DependentPayload.Sequential.PacketContinuation.answer_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.PacketContinuation.answer_origin

/-- info: 'Minerva.Verification.DependentPayload.Sequential.PacketContinuation.answer_width' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.PacketContinuation.answer_width

/-- info: 'Minerva.Verification.DependentPayload.Sequential.PacketContinuation.answer_formedJoint_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.PacketContinuation.answer_formedJoint_origin

/-- info: 'Minerva.Verification.DependentPayload.Sequential.PacketContinuation.host_app' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.PacketContinuation.host_app

/-- info: 'Minerva.Verification.DependentPayload.Sequential.PacketContinuation.observe_true' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.PacketContinuation.observe_true

/-- info: 'Minerva.Verification.DependentPayload.Sequential.PacketContinuation.observe_false' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.PacketContinuation.observe_false

/-- info: 'Minerva.Verification.DependentPayload.Sequential.PacketContinuation.Program.admit' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.PacketContinuation.Program.admit

/-- info: 'Minerva.Verification.DependentPayload.Sequential.PacketContinuation.Program.admit_complete' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.PacketContinuation.Program.admit_complete

/-- info: 'Minerva.Verification.DependentPayload.Sequential.PacketContinuation.admitSummary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.PacketContinuation.admitSummary

/-- info: 'Minerva.Verification.DependentPayload.Sequential.PacketContinuation.admitSummary_ok' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.PacketContinuation.admitSummary_ok

/-- info: 'Minerva.Verification.DependentPayload.Sequential.PacketContinuation.admitSummary_error' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.PacketContinuation.admitSummary_error

/-- info: 'Minerva.Verification.DependentPayload.Sequential.PacketContinuation.admitSummary_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.PacketContinuation.admitSummary_complete

/-- info: 'Minerva.Verification.DependentPayload.Sequential.PacketContinuation.admitSummary_refused_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.PacketContinuation.admitSummary_refused_iff

/-- info: 'Minerva.Verification.DependentPayload.Sequential.PacketContinuation.admitSummary_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.PacketContinuation.admitSummary_sound

/-- info: 'Minerva.Verification.DependentPayload.Sequential.PacketContinuation.admitSummary_answers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.PacketContinuation.admitSummary_answers
