import Minerva.Verification.DependentPayload.Sequential.ActualReturn
import Minerva.Verification.DependentPayload.StableFormation
import Minerva.Affect.ScheduleBank.Certificate
import Minerva.Affect.ScheduleBank.Host

/-! Closed continuations selected by actual generated returns, retaining their full call and packet. -/

namespace Minerva.Verification.DependentPayload.Sequential.ClosedContinuation

open Aeneas Aeneas.Std Result CategoryTheory
open dependent_payload.collection dependent_payload.continuation
open MinervaOrder.FutureEvidence
open scoped Classical

universe u

/-- Complete inputs to the generated collection, guard, selection and advancement. -/
structure Call where
  input : Input
  capacity : Usize
  guard : dependent_sequential.dispatcher.core.Term
  left : Usize
  right : Usize
  head : Bool
  captures : Slice Bool
  before : Usize

def Call.program (call : Call) : dependent_sequential.Program :=
  ⟨ActualReturn.source call.input call.capacity call.guard call.left call.right, call.captures⟩

/-- Return evidence indexes every retained field by the complete invocation. -/
structure Packet where
  call : Call
  completion : Completion
  after : Usize
  «prefix» : ActualReturn.SuccessPrefix call.input call.capacity call.guard call.left call.right
    call.head call.captures call.before completion after

def Packet.ofPrefix {input : Input} {capacity : Usize}
    {guard : dependent_sequential.dispatcher.core.Term} {left right : Usize} {head : Bool}
    {captures : Slice Bool} {before after : Usize} {completed : Completion}
    (w : ActualReturn.SuccessPrefix input capacity guard left right head captures before completed after) :
    Packet :=
  ⟨⟨input, capacity, guard, left, right, head, captures, before⟩, completed, after, w⟩

def Packet.index (packet : Packet) : Usize :=
  ActualReturn.chosenIndex packet.prefix.decision packet.call.left packet.call.right

def Packet.afterCollect (packet : Packet) : Usize := packet.prefix.afterCollect

def Packet.parent (packet : Packet) : StableFormation.Parent :=
  StableFormation.parentOf packet.index packet.completion

def Packet.width (packet : Packet) : Nat :=
  (_root_.DependentPayload.Collection.decode packet.completion.selected).1.val + 2

/-- This value is transported from the actual returned advance. -/
def Packet.child (packet : Packet) : Fin packet.width := packet.prefix.checked.value

/-- Captured finite source data with an exact lookup bound. -/
structure Table (width : Nat) where
  sources : List Minerva.Affect.ScheduleBank.Source
  length_eq : sources.length = width

def Table.get {width : Nat} (table : Table width) (index : Fin width) :
    Minerva.Affect.ScheduleBank.Source :=
  table.sources[index.val]'(by simpa only [table.length_eq] using index.isLt)

def sourceFor (packet : Packet) (table : Table packet.width) : Minerva.Affect.ScheduleBank.Source :=
  table.get packet.child

/-- Independent replay acceptance is bound to this actual source selection. -/
structure Summary (packet : Packet) (table : Table packet.width) where
  bank : Minerva.Affect.ScheduleBank.Bank Bool
  certificate : Minerva.Affect.ScheduleBank.Replay.Certificate
  accepted : Minerva.Affect.ScheduleBank.Replay.verify (sourceFor packet table) bank certificate = true

def Summary.certified (packet : Packet) (table : Table packet.width) : Summary packet table :=
  let source := sourceFor packet table
  ⟨source.compile, source.certificate, source.verify_certificate⟩

/-- Every answer retains the actual packet, including its return evidence. -/
structure Answer where
  packet : Packet
  value : Bool

def answerBank {packet : Packet} {table : Table packet.width} (summary : Summary packet table) :
    Minerva.Affect.ScheduleBank.Bank Answer :=
  Minerva.Affect.ScheduleBank.Bank.map (fun value => ⟨packet, value⟩) summary.bank

theorem Packet.program_return (packet : Packet) :
    dependent_sequential.Program.run packet.call.program packet.call.head packet.call.before =
      ok (.Ok packet.completion, packet.after) :=
  ActualReturn.success_prefix_program packet.prefix

/-- Admission retains its own validation allowance, separately from effect work. -/
theorem Packet.admitted_return (packet : Packet) {validation afterValidation : Usize}
    (admitted : dependent_sequential.Program.new packet.call.program.source packet.call.captures validation =
      ok (.Ok packet.call.program, afterValidation)) :
    dependent_sequential.run packet.call.program.source packet.call.head packet.call.captures
      validation packet.call.before = ok (.Ok packet.completion, afterValidation, packet.after) :=
  ActualReturn.success_prefix_run admitted packet.prefix

theorem Packet.continuation_return (packet : Packet) :
    dependent_payload.continuation.run packet.call.input packet.call.capacity packet.index packet.call.before =
      ok (.Ok packet.completion, packet.after) := packet.prefix.continuation_return

theorem Packet.packet_association (packet : Packet) :
    packet.prefix.selected.collected = packet.prefix.collected ∧
      packet.completion.collected = packet.prefix.collected ∧
      packet.completion.selected = packet.prefix.selected.selected := packet.prefix.packet_association

theorem Packet.parent_checked (packet : Packet) :
    StableFormation.ParentChecked packet.call.input packet.parent :=
  ⟨packet.prefix.checked.1, packet.prefix.checked.2.1⟩

theorem Packet.work (packet : Packet) :
    packet.afterCollect.val = packet.call.before.val -
        (_root_.DependentPayload.Collection.required packet.call.input).val ∧
      (_root_.DependentPayload.Collection.required packet.call.input).val < packet.call.before.val ∧
      packet.after.val = packet.call.before.val -
        (_root_.DependentPayload.Collection.required packet.call.input).val - 1 :=
  ⟨packet.prefix.collected_work, packet.prefix.work⟩

private theorem transported_val {first second : Fin 3} (same : first = second)
    (value : Fin (first.val + 2)) : (same ▸ value).val = value.val := by
  cases same
  rfl

theorem Packet.child_actual (packet : Packet) :
    packet.child.val = (_root_.DependentPayload.Continuation.decode packet.completion.advanced).2.val ∧
      packet.child.val = (_root_.DependentPayload.Collection.decode packet.completion.selected).2.val + 1 := by
  have actual : packet.child.val =
      (_root_.DependentPayload.Continuation.decode packet.completion.advanced).2.val := by
    unfold Packet.child _root_.DependentPayload.Continuation.Checked.value
    exact transported_val _ _
  have advanced := congrArg (fun payload => payload.2.val) packet.prefix.checked.2.2
  exact ⟨actual, actual.trans advanced⟩

variable {C : Type u} [Category.{u} C] {A : C ⥤ Type u}

theorem Packet.formedJoint_agreement (packet : Packet) (world : C) (profile : Behavior A world) :
    (StableFormation.formedJoint (A := A) packet.continuation_return world profile).1.down = packet.parent ∧
      (StableFormation.formedJoint (A := A) packet.continuation_return world profile).2.down = packet.child :=
  ⟨rfl, rfl⟩

theorem sourceFor_formedJoint (packet : Packet) (table : Table packet.width)
    (world : C) (profile : Behavior A world) :
    sourceFor packet table = table.get
      (StableFormation.formedJoint (A := A) packet.continuation_return world profile).2.down := rfl

/-- Replay establishes the complete ordered answer at every endpoint. -/
theorem query_sound {packet : Packet} {table : Table packet.width} (summary : Summary packet table)
    (endpoint : Nat) :
    Minerva.Affect.ScheduleBank.Bank.query summary.bank endpoint = (sourceFor packet table).queryDen endpoint :=
  Minerva.Affect.ScheduleBank.Replay.verify_sound (sourceFor packet table) summary.bank
    summary.certificate summary.accepted endpoint

theorem tagged_query_sound {packet : Packet} {table : Table packet.width} (summary : Summary packet table)
    (endpoint : Nat) :
    Minerva.Affect.ScheduleBank.Bank.query (answerBank summary) endpoint =
      ((sourceFor packet table).queryDen endpoint).map (fun value => (⟨packet, value⟩ : Answer)) := by
  rw [answerBank, Minerva.Affect.ScheduleBank.Bank.query_map, query_sound summary endpoint]

theorem answer_mem_iff {packet : Packet} {table : Table packet.width} (summary : Summary packet table)
    (endpoint : Nat) (answer : Answer) :
    answer ∈ Minerva.Affect.ScheduleBank.Bank.query (answerBank summary) endpoint ↔
      answer.packet = packet ∧ answer.value ∈ (sourceFor packet table).queryDen endpoint := by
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

theorem answer_packet {packet : Packet} {table : Table packet.width} (summary : Summary packet table)
    {endpoint : Nat} {answer : Answer}
    (member : answer ∈ Minerva.Affect.ScheduleBank.Bank.query (answerBank summary) endpoint) :
    answer.packet = packet := ((answer_mem_iff summary endpoint answer).mp member).1

/-- Host support agrees at arbitrary outgoing arrows; the list law retains order and duplicates. -/
theorem host_app {packet : Packet} {table : Table packet.width} (summary : Summary packet table)
    {anchor endpoint : Nat} (arrow : anchor ⟶ endpoint) :
    ((answerBank summary).behavior anchor).app arrow =
      (((sourceFor packet table).queryDen endpoint).map (fun value => (⟨packet, value⟩ : Answer))).toFinset := by
  classical
  rw [Minerva.Affect.ScheduleBank.Bank.behavior_app, tagged_query_sound summary endpoint]

theorem observe_true {packet : Packet} {table : Table packet.width} (summary : Summary packet table)
    (predicate : Answer → Bool) (anchor : Nat) :
    Minerva.Affect.ScheduleBank.Bank.observe predicate (answerBank summary) = true ↔
      ∃ endpoint, ∃ _arrow : anchor ⟶ endpoint,
        ∃ value ∈ (sourceFor packet table).queryDen endpoint, predicate ⟨packet, value⟩ = true := by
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
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨value, retained, rfl⟩)

theorem observe_false {packet : Packet} {table : Table packet.width} (summary : Summary packet table)
    (predicate : Answer → Bool) (anchor : Nat) :
    Minerva.Affect.ScheduleBank.Bank.observe predicate (answerBank summary) = false ↔
      ¬∃ endpoint, ∃ _arrow : anchor ⟶ endpoint,
        ∃ value ∈ (sourceFor packet table).queryDen endpoint, predicate ⟨packet, value⟩ = true := by
  rw [← observe_true summary predicate anchor]
  cases Minerva.Affect.ScheduleBank.Bank.observe predicate (answerBank summary) <;> simp

/-- A missing generated success cannot supply a packet for that invocation. -/
theorem no_packet_of_refusal {call : Call} {error : dependent_sequential.ExecutionError} {after : Usize}
    (refused : dependent_sequential.Program.run call.program call.head call.before = ok (.Err error, after)) :
    ¬∃ packet : Packet, packet.call = call := by
  rintro ⟨packet, same⟩
  have returned := packet.program_return
  rw [same, refused] at returned
  cases returned

theorem no_packet_of_failure {call : Call} {error : Aeneas.Std.Error}
    (failed : dependent_sequential.Program.run call.program call.head call.before = fail error) :
    ¬∃ packet : Packet, packet.call = call := by
  rintro ⟨packet, same⟩
  have returned := packet.program_return
  rw [same, failed] at returned
  cases returned

theorem no_packet_of_divergence {call : Call}
    (diverged : dependent_sequential.Program.run call.program call.head call.before = div) :
    ¬∃ packet : Packet, packet.call = call := by
  rintro ⟨packet, same⟩
  have returned := packet.program_return
  rw [same, diverged] at returned
  cases returned

end Minerva.Verification.DependentPayload.Sequential.ClosedContinuation

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ClosedContinuation.Call' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ClosedContinuation.Call

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ClosedContinuation.Call.program' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ClosedContinuation.Call.program

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ClosedContinuation.Packet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ClosedContinuation.Packet

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ClosedContinuation.Packet.ofPrefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ClosedContinuation.Packet.ofPrefix

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ClosedContinuation.Packet.index' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ClosedContinuation.Packet.index

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ClosedContinuation.Packet.afterCollect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ClosedContinuation.Packet.afterCollect

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ClosedContinuation.Packet.parent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ClosedContinuation.Packet.parent

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ClosedContinuation.Packet.width' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ClosedContinuation.Packet.width

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ClosedContinuation.Packet.child' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ClosedContinuation.Packet.child

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ClosedContinuation.Table' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ClosedContinuation.Table

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ClosedContinuation.Table.get' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ClosedContinuation.Table.get

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ClosedContinuation.sourceFor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ClosedContinuation.sourceFor

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ClosedContinuation.Summary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ClosedContinuation.Summary

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ClosedContinuation.Summary.certified' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ClosedContinuation.Summary.certified

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ClosedContinuation.Answer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ClosedContinuation.Answer

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ClosedContinuation.answerBank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ClosedContinuation.answerBank

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ClosedContinuation.Packet.program_return' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ClosedContinuation.Packet.program_return

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ClosedContinuation.Packet.admitted_return' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ClosedContinuation.Packet.admitted_return

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ClosedContinuation.Packet.continuation_return' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ClosedContinuation.Packet.continuation_return

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ClosedContinuation.Packet.packet_association' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ClosedContinuation.Packet.packet_association

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ClosedContinuation.Packet.parent_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ClosedContinuation.Packet.parent_checked

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ClosedContinuation.Packet.work' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ClosedContinuation.Packet.work

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ClosedContinuation.Packet.child_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ClosedContinuation.Packet.child_actual

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ClosedContinuation.Packet.formedJoint_agreement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ClosedContinuation.Packet.formedJoint_agreement

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ClosedContinuation.sourceFor_formedJoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ClosedContinuation.sourceFor_formedJoint

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ClosedContinuation.query_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ClosedContinuation.query_sound

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ClosedContinuation.tagged_query_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ClosedContinuation.tagged_query_sound

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ClosedContinuation.answer_mem_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ClosedContinuation.answer_mem_iff

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ClosedContinuation.answer_packet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ClosedContinuation.answer_packet

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ClosedContinuation.host_app' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ClosedContinuation.host_app

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ClosedContinuation.observe_true' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ClosedContinuation.observe_true

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ClosedContinuation.observe_false' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ClosedContinuation.observe_false

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ClosedContinuation.no_packet_of_refusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ClosedContinuation.no_packet_of_refusal

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ClosedContinuation.no_packet_of_failure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ClosedContinuation.no_packet_of_failure

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ClosedContinuation.no_packet_of_divergence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ClosedContinuation.no_packet_of_divergence
