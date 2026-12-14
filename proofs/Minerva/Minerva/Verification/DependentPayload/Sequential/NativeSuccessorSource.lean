import Minerva.Verification.DependentPayload.Sequential.NativePacketPair
import Minerva.Verification.DependentPayload.Sequential.RecursivePacketContinuation

/-! The actual first packet alone selects a closed source for the native
successor's ordinal. A prediction is pure data, not another returned packet. -/

namespace Minerva.Verification.DependentPayload.Sequential.NativeSuccessorSource

open Aeneas Aeneas.Std Result
open dependent_payload.continuation
open Minerva.Affect.DependentCode

/-- All successful first returns have a positive advanced child below four. -/
theorem child_cases (first : ClosedContinuation.Packet) :
    first.child.val = 1 ∨ first.child.val = 2 ∨ first.child.val = 3 := by
  have positive := first.child_actual.2
  have same := first.child_actual.1
  have upper := ActualPacketContext.nextIndex_lt_four first.completion
  change (_root_.DependentPayload.Continuation.decode first.completion.advanced).2.val < 4 at upper
  omega

/-- The finite table is determined before observing the second outcome. -/
def prediction (first : ClosedContinuation.Packet) : Σ descriptor : Tri, Fin descriptor.width :=
  if first.child.val = 1 then ⟨.one, ⟨2, by decide⟩⟩
  else if first.child.val = 2 then ⟨.two, ⟨1, by decide⟩⟩
  else ⟨.two, ⟨2, by decide⟩⟩

private def interpretPrediction : (Σ descriptor : Tri, Fin descriptor.width) → Packet .ordinal
  | ⟨.zero, child⟩ => ⟨(0 : Fin 3), child⟩
  | ⟨.one, child⟩ => ⟨(1 : Fin 3), child⟩
  | ⟨.two, child⟩ => ⟨(2 : Fin 3), child⟩

def predictedPacket (first : ClosedContinuation.Packet) : Packet .ordinal :=
  interpretPrediction (prediction first)

private theorem eval_prediction {ctx : Context} {carrier : Type}
    (value : Σ descriptor : Tri, Fin descriptor.width) (env : BareEnv ctx carrier) (point : carrier) :
    evalOperation (.ordinalConst value.1 value.2.val value.2.isLt) env point = interpretPrediction value := by
  rcases value with ⟨descriptor, child⟩
  cases descriptor <;> rfl

theorem literal_value (first : ClosedContinuation.Packet) :
    evalOperation (.ordinalConst (prediction first).1 (prediction first).2.val (prediction first).2.isLt)
      (CompletedPacketContext.snapshot first).env () = predictedPacket first :=
  eval_prediction _ _ _

theorem second_index (first second : ClosedContinuation.Packet)
    (linked : second.call = ActualPacketContext.nextCall first.completion first.after) :
    second.index.val = first.child.val := by
  have left := congrArg ClosedContinuation.Call.left linked
  have right := congrArg ClosedContinuation.Call.right linked
  change (ActualReturn.chosenIndex second.prefix.decision second.call.left second.call.right).val = _
  cases second.prefix.decision
  · exact (congrArg (fun index : Usize => index.val) right).trans first.child_actual.1.symm
  · exact (congrArg (fun index : Usize => index.val) left).trans first.child_actual.1.symm

/-- Native collection, actual lookup and actual advancement determine every
successful successor, including descriptor crossings. -/
theorem actual_next (first second : ClosedContinuation.Packet)
    (linked : second.call = ActualPacketContext.nextCall first.completion first.after) :
    PacketContinuation.actualOrdinal second = predictedPacket first := by
  have rows := second.prefix.checked.1.2
  have input : second.call.input = .One := by rw [linked]; rfl
  rw [input] at rows
  have selected := second.prefix.checked.2.1
  change second.completion.collected.values.val[second.index.val]? = some second.completion.selected at selected
  rw [rows, second_index first second linked] at selected
  have advanced := second.prefix.checked.2.2
  rcases child_cases first with one | two | three
  · rw [one] at selected
    change some (dependent_payload.collection.Payload.One true) = some second.completion.selected at selected
    rw [← Option.some.inj selected] at advanced
    have predicted : prediction first = ⟨.one, ⟨2, by decide⟩⟩ := by simp [prediction, one]
    have expected : predictedPacket first = (⟨(1 : Fin 3), (2 : Fin 3)⟩ : Packet .ordinal) := by
      unfold predictedPacket
      rw [predicted]
      rfl
    exact advanced.trans expected.symm
  · rw [two] at selected
    change some (dependent_payload.collection.Payload.Two .Zero) = some second.completion.selected at selected
    rw [← Option.some.inj selected] at advanced
    have predicted : prediction first = ⟨.two, ⟨1, by decide⟩⟩ := by simp [prediction, two]
    have expected : predictedPacket first = (⟨(2 : Fin 3), (1 : Fin 4)⟩ : Packet .ordinal) := by
      unfold predictedPacket
      rw [predicted]
      rfl
    exact advanced.trans expected.symm
  · rw [three] at selected
    change some (dependent_payload.collection.Payload.Two .One) = some second.completion.selected at selected
    rw [← Option.some.inj selected] at advanced
    have predicted : prediction first = ⟨.two, ⟨2, by decide⟩⟩ := by simp [prediction, three]
    have expected : predictedPacket first = (⟨(2 : Fin 3), (2 : Fin 4)⟩ : Packet .ordinal) := by
      unfold predictedPacket
      rw [predicted]
      rfl
    exact advanced.trans expected.symm

theorem allowance (first second : ClosedContinuation.Packet)
    (linked : second.call = ActualPacketContext.nextCall first.completion first.after) :
    second.call.before = first.after ∧ second.after.val + 6 = first.after.val := by
  have before : second.call.before = first.after := by rw [linked]; rfl
  have input : second.call.input = .One := by rw [linked]; rfl
  have work := second.prefix.work
  rw [input, before] at work
  change 5 < first.after.val ∧ second.after.val = first.after.val - 5 - 1 at work
  exact ⟨before, by omega⟩

def origin (first : ClosedContinuation.Packet) : Expr := .tri (prediction first).1

def source (first : ClosedContinuation.Packet) (release : Nat) : Scheduled.Code :=
  .emit release (.ordinalConst (prediction first).1 (prediction first).2.val)

def producer (first : ClosedContinuation.Packet) (release : Nat) :
    Scheduled.Formed PacketContinuation.context .ordinal (origin first) (source first release) :=
  .emit (.ordinalConst (prediction first).1 (prediction first).2.val (prediction first).2.isLt)

/-- The source depends on the first actual packet and static release only. -/
def program (first : ClosedContinuation.Packet) (release : Nat) : RecursivePacketContinuation.Program where
  raw := .call .ordinal (origin first) (source first release) .done
  context := PacketContinuation.contextFormed
  formed := .call (.tri (prediction first).1) (producer first release) .done

end Minerva.Verification.DependentPayload.Sequential.NativeSuccessorSource

/-- info: 'Minerva.Verification.DependentPayload.Sequential.NativeSuccessorSource.child_cases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NativeSuccessorSource.child_cases
/-- info: 'Minerva.Verification.DependentPayload.Sequential.NativeSuccessorSource.prediction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NativeSuccessorSource.prediction
/-- info: 'Minerva.Verification.DependentPayload.Sequential.NativeSuccessorSource.predictedPacket' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NativeSuccessorSource.predictedPacket
/-- info: 'Minerva.Verification.DependentPayload.Sequential.NativeSuccessorSource.literal_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NativeSuccessorSource.literal_value
/-- info: 'Minerva.Verification.DependentPayload.Sequential.NativeSuccessorSource.second_index' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NativeSuccessorSource.second_index
/-- info: 'Minerva.Verification.DependentPayload.Sequential.NativeSuccessorSource.actual_next' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NativeSuccessorSource.actual_next
/-- info: 'Minerva.Verification.DependentPayload.Sequential.NativeSuccessorSource.allowance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NativeSuccessorSource.allowance
/-- info: 'Minerva.Verification.DependentPayload.Sequential.NativeSuccessorSource.origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NativeSuccessorSource.origin
/-- info: 'Minerva.Verification.DependentPayload.Sequential.NativeSuccessorSource.source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NativeSuccessorSource.source
/-- info: 'Minerva.Verification.DependentPayload.Sequential.NativeSuccessorSource.producer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NativeSuccessorSource.producer
/-- info: 'Minerva.Verification.DependentPayload.Sequential.NativeSuccessorSource.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NativeSuccessorSource.program
