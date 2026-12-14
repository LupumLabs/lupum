import Minerva.Verification.Desc.PreparedReceiverBridge

namespace Minerva.Verification.Desc.PreparedReceiver

open Aeneas Aeneas.Std
open affectio
open Minerva.Verification.Issy

def zeroIndex : Usize := Usize.ofNatCore 0 (Nat.two_pow_pos _)

def oneIndex : Usize := Usize.ofNatCore 1
  (Nat.one_lt_two_pow (Nat.ne_zero_of_lt System.Platform.numBits_pos))

private theorem singleton_bound : 1 ≤ Usize.max := by
  rcases System.Platform.numBits_eq with bits | bits <;>
    simp only [Usize.max, Usize.numBits, UScalarTy.numBits, bits] <;> decide

def sampleEvent : desc.Event := .Write zeroIndex true

def sampleHeader : Descriptor := _root_.Desc.Prepared.Observed.Descriptor.empty 10

def sampleSource : Source :=
  ⟨.before, 20, .allocated 1000 1 (by decide) (by decide),
    ⟨[sampleEvent], singleton_bound⟩⟩

/-- Every real compartment is populated. Equal-valued foreign borrowers retain
IDs0/1/2; the selected reservation at offset3 is a different occurrence. -/
def foreignFrame : Context :=
  ⟨[(7, .mutable ⟨0⟩ (.atom (.header sampleHeader)))],
    [[(17, .mutable ⟨1⟩ (.atom (.header sampleHeader)))]],
    [.mutable ⟨2⟩ (.atom (.header sampleHeader))],
    [.loan ⟨0⟩, .loan ⟨1⟩, .loan ⟨2⟩], 3⟩

theorem foreign_frame_allowed : FrameOK 3 foreignFrame := by
  refine ⟨?_, rfl⟩
  intro slot member
  simp only [controlled, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

def sampleReply : IndexReply (atIndex 3 sampleHeader sampleSource zeroIndex foreignFrame) :=
  ⟨sampleEvent, rfl⟩

theorem nonempty_offset_prefix :
    runToIndex _root_.Desc.Prepared.ReceiverProgram.program
      (entry 3 sampleHeader sampleSource zeroIndex foreignFrame) =
        some (atIndex 3 sampleHeader sampleSource zeroIndex foreignFrame) ∧
    resumeIndex (atIndex 3 sampleHeader sampleSource zeroIndex foreignFrame) sampleReply =
      some (atPush 3 sampleHeader sampleSource zeroIndex sampleEvent foreignFrame) :=
  ⟨entry_to_index 3 sampleHeader sampleSource zeroIndex foreignFrame foreign_frame_allowed (by decide),
    normal_index_to_pending 3 sampleHeader sampleSource zeroIndex foreignFrame sampleReply⟩

theorem equal_valued_foreign_borrowers_retained :
    BorrowLoans.getLocal 7 (pendingContext 3 sampleHeader sampleSource zeroIndex sampleEvent foreignFrame).locals =
      some (.mutable ⟨0⟩ (.atom (.header sampleHeader))) ∧
    (pendingContext 3 sampleHeader sampleSource zeroIndex sampleEvent foreignFrame).callers = foreignFrame.callers ∧
    (pendingContext 3 sampleHeader sampleSource zeroIndex sampleEvent foreignFrame).roots = foreignFrame.roots ∧
    (pendingContext 3 sampleHeader sampleSource zeroIndex sampleEvent foreignFrame).dummies.drop 5 =
      foreignFrame.dummies := by
  exact ⟨rfl, rfl, rfl, rfl⟩

def occupiedFrame : Context :=
  { foreignFrame with locals := (8, .bottom) :: foreignFrame.locals }

/-- A contract rejection, independently of the executable refusal below. -/
theorem occupied_slot_contract_rejected : ¬ FrameOK 3 occupiedFrame := by
  intro allowed
  have impossible := allowed.vacant 8 (by decide)
  cases impossible

theorem occupied_slot_execution_unavailable :
    runToIndex _root_.Desc.Prepared.ReceiverProgram.program
      (entry 3 sampleHeader sampleSource zeroIndex occupiedFrame) = none := by
  rfl

def collisionFrame : Context :=
  { foreignFrame with roots := .loan ⟨3⟩ :: foreignFrame.roots }

theorem colliding_id_execution_unavailable :
    runToIndex _root_.Desc.Prepared.ReceiverProgram.program
      (entry 3 sampleHeader sampleSource zeroIndex collisionFrame) = none := by
  rfl

theorem source_identity_conflict_unavailable :
    runToIndex _root_.Desc.Prepared.ReceiverProgram.program
      (entry 3 sampleHeader { sampleSource with identity := 10 } zeroIndex foreignFrame) = none := by
  rfl

theorem copy_before_normal_index_unavailable :
    ordinary (.copyElement 22 10 (.deref (.local 14)))
      (indexContext 3 sampleHeader sampleSource zeroIndex foreignFrame) = none := by
  rfl

theorem copy_wrong_reference_unavailable :
    ordinary (.copyElement 22 10 (.deref (.local 13)))
      (indexContext 3 sampleHeader sampleSource zeroIndex foreignFrame) = none := by
  rfl

theorem consumed_receiver_cannot_dispatch :
    dispatch 9 10 8 (pendingContext 3 sampleHeader sampleSource zeroIndex sampleEvent foreignFrame) = none := by
  rfl

theorem missing_readiness_cannot_dispatch :
    dispatch 9 10 8
      ⟨[(9, .reserved ⟨3⟩), (10, .atom (.event sampleEvent)), (8, .bottom),
        (3, .atom (.cursor zeroIndex)), (11, .atom (.cursor zeroIndex)), (12, .bottom)],
        [], [], [], 4⟩ = none := by
  rfl

theorem out_of_range_reply_rejected :
    ¬ Nonempty (IndexReply (atIndex 3 sampleHeader sampleSource oneIndex foreignFrame)) := by
  intro ⟨reply⟩
  have impossible := reply.read
  cases impossible

def deepValue : Nat → Value
  | 0 => .atom (.header sampleHeader)
  | n + 1 => .record 0 [deepValue n]

theorem depth_exhausted_freshness_fails_closed :
    BorrowLoans.fresh { foreignFrame with roots := [deepValue 64] } = none := by
  rfl

theorem reservation_stays_suspended :
    BorrowLoans.getLocal 9 (indexContext 3 sampleHeader sampleSource zeroIndex foreignFrame).locals =
      some (.reserved ⟨3⟩) ∧
    BorrowLoans.getLocal 1 (pendingContext 3 sampleHeader sampleSource zeroIndex sampleEvent foreignFrame).locals =
      some (.shared ⟨3⟩ (.atom (.header sampleHeader))) := by
  exact ⟨rfl, rfl⟩

theorem exceptional_routes_retained :
    (atIndex 3 sampleHeader sampleSource zeroIndex foreignFrame).unwind = .abort .undefinedBehavior ∧
    pushUnwind = .conditionalDrop 52 (.local 1)
      (.storageDead 12 (.storageDead 2 (.storageDead 1 .resume)))
      (.storageDead 12 (.storageDead 2 (.storageDead 1 (.storageDead 14
        (.storageDead 13 (.abort .unwindTerminate)))))) := by
  exact ⟨rfl, rfl⟩

end Minerva.Verification.Desc.PreparedReceiver

/-- info: 'Minerva.Verification.Desc.PreparedReceiver.foreign_frame_allowed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedReceiver.foreign_frame_allowed

/-- info: 'Minerva.Verification.Desc.PreparedReceiver.nonempty_offset_prefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedReceiver.nonempty_offset_prefix

/-- info: 'Minerva.Verification.Desc.PreparedReceiver.equal_valued_foreign_borrowers_retained' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedReceiver.equal_valued_foreign_borrowers_retained

/-- info: 'Minerva.Verification.Desc.PreparedReceiver.occupied_slot_contract_rejected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedReceiver.occupied_slot_contract_rejected

/-- info: 'Minerva.Verification.Desc.PreparedReceiver.occupied_slot_execution_unavailable' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedReceiver.occupied_slot_execution_unavailable

/-- info: 'Minerva.Verification.Desc.PreparedReceiver.colliding_id_execution_unavailable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedReceiver.colliding_id_execution_unavailable

/-- info: 'Minerva.Verification.Desc.PreparedReceiver.source_identity_conflict_unavailable' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedReceiver.source_identity_conflict_unavailable

/-- info: 'Minerva.Verification.Desc.PreparedReceiver.copy_before_normal_index_unavailable' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedReceiver.copy_before_normal_index_unavailable

/-- info: 'Minerva.Verification.Desc.PreparedReceiver.copy_wrong_reference_unavailable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedReceiver.copy_wrong_reference_unavailable

/-- info: 'Minerva.Verification.Desc.PreparedReceiver.consumed_receiver_cannot_dispatch' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedReceiver.consumed_receiver_cannot_dispatch

/-- info: 'Minerva.Verification.Desc.PreparedReceiver.missing_readiness_cannot_dispatch' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedReceiver.missing_readiness_cannot_dispatch

/-- info: 'Minerva.Verification.Desc.PreparedReceiver.out_of_range_reply_rejected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedReceiver.out_of_range_reply_rejected

/-- info: 'Minerva.Verification.Desc.PreparedReceiver.depth_exhausted_freshness_fails_closed' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedReceiver.depth_exhausted_freshness_fails_closed

/-- info: 'Minerva.Verification.Desc.PreparedReceiver.reservation_stays_suspended' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedReceiver.reservation_stays_suspended

/-- info: 'Minerva.Verification.Desc.PreparedReceiver.exceptional_routes_retained' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedReceiver.exceptional_routes_retained
