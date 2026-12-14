import Minerva.Verification.KripkeJoinTransfer
import Minerva.Process.Deadlock.ReceiptRelation

/-! Closed generated-call controls for the resident-evidence suffix. Native
entry, dispatch and resource-release availability are not supplied by these calls. -/

namespace Minerva.Verification.KripkeJoinTransferExamples

open Aeneas Aeneas.Std Result
open minerva MinervaOrder.Spine Minerva.Process.Deadlock
open Minerva.Verification.KripkeJoinTransfer

private def zeroThreads : alloc.vec.Vec (alloc.vec.Vec deadlock.join.Op) :=
  ⟨[⟨[.Acquire 0#u16, .Join 1#u8, .Release 0#u16], by scalar_tac⟩,
    ⟨[.Acquire 1#u16, .Release 1#u16], by scalar_tac⟩], by scalar_tac⟩

private def twoThreads : alloc.vec.Vec (alloc.vec.Vec deadlock.join.Op) :=
  ⟨[⟨[.Acquire 0#u16, .Join 2#u8, .Join 3#u8, .Join 1#u8, .Release 0#u16], by scalar_tac⟩,
    ⟨[.Acquire 1#u16, .Release 1#u16], by scalar_tac⟩,
    ⟨[.Join 4#u8], by scalar_tac⟩, ⟨[.Join 5#u8], by scalar_tac⟩,
    ⟨[], by scalar_tac⟩, ⟨[], by scalar_tac⟩], by scalar_tac⟩

private def mutexRanks : Slice Std.U32 := ⟨[1#u32, 3#u32], by scalar_tac⟩
private def zeroRanks : Slice Std.U32 := ⟨[0#u32, 2#u32], by scalar_tac⟩
private def twoRanks : Slice Std.U32 :=
  ⟨[0#u32, 2#u32, 4#u32, 4#u32, 5#u32, 5#u32], by scalar_tac⟩

private theorem threadsWF_of_checks (threads : alloc.vec.Vec (alloc.vec.Vec deadlock.join.Op))
    (locks : ℕ)
    (lengths : ∀ i : Fin threads.val.length, threads.val[i.val].val.length ≤ 4096)
    (checks : ∀ i : Fin threads.val.length, ∀ k : Fin threads.val[i.val].val.length,
      Kripke.Join.checkRef ⟨0#u8, 0#u16⟩
        (Kripke.Join.heldAfter locks (threads.val[i.val].val.take k.val))
        threads.val[i.val].val[k.val] locks threads.val.length = .Ok ()) :
    Kripke.Join.ThreadsWF locks threads.val.length threads.val threads.val.length := by
  intro i hi ops hops
  cases Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hops)
  refine ⟨lengths ⟨i, hi⟩, fun k hk op hop => ?_⟩
  cases Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans hop)
  exact checks ⟨i, hi⟩ ⟨k, hk⟩

private theorem zeroWF :
    Kripke.Join.ThreadsWF 2 zeroThreads.val.length zeroThreads.val zeroThreads.val.length :=
  threadsWF_of_checks zeroThreads 2 (by decide)
    (by intro i k; fin_cases i <;> fin_cases k <;> rfl)

private theorem twoWF :
    Kripke.Join.ThreadsWF 2 twoThreads.val.length twoThreads.val twoThreads.val.length :=
  threadsWF_of_checks twoThreads 2 (by decide)
    (by intro i k; fin_cases i <;> fin_cases k <;> rfl)

private theorem zero_program (balance : deadlock.Balance)
    (linearity : deadlock.join.JoinLinearity)
    (valid : Kripke.Join.Valid ⟨zeroThreads, 2#u16, balance, linearity⟩) :
    KripkeJoin.program ⟨zeroThreads, 2#u16, balance, linearity⟩ valid = ReceiptScripts.program 0 := by
  funext thread
  fin_cases thread <;> rfl

private theorem two_program (balance : deadlock.Balance)
    (linearity : deadlock.join.JoinLinearity)
    (valid : Kripke.Join.Valid ⟨twoThreads, 2#u16, balance, linearity⟩) :
    KripkeJoin.program ⟨twoThreads, 2#u16, balance, linearity⟩ valid = ReceiptScripts.program 2 := by
  funext thread
  fin_cases thread <;> rfl

private theorem zero_rank (balance : deadlock.Balance)
    (linearity : deadlock.join.JoinLinearity)
    (shape : Kripke.Join.Order.RankShape ⟨zeroThreads, 2#u16, balance, linearity⟩
      mutexRanks.val zeroRanks.val) :
    KripkeJoinOrder.rank ⟨zeroThreads, 2#u16, balance, linearity⟩
      mutexRanks.val zeroRanks.val shape = ReceiptScripts.rank 0 := by
  funext resource
  cases resource with
  | inl lock => fin_cases lock <;> rfl
  | inr thread => fin_cases thread <;> rfl

private theorem two_rank (balance : deadlock.Balance)
    (linearity : deadlock.join.JoinLinearity)
    (shape : Kripke.Join.Order.RankShape ⟨twoThreads, 2#u16, balance, linearity⟩
      mutexRanks.val twoRanks.val) :
    KripkeJoinOrder.rank ⟨twoThreads, 2#u16, balance, linearity⟩
      mutexRanks.val twoRanks.val shape = ReceiptScripts.rank 2 := by
  funext resource
  cases resource with
  | inl lock => fin_cases lock <;> rfl
  | inr thread => fin_cases thread <;> rfl

private theorem zero_calls : ∃ balance linearity,
    deadlock.join.Programs.new 2#usize zeroThreads =
      ok (.Ok ⟨zeroThreads, 2#u16, balance, linearity⟩) ∧
    deadlock.join.order.check_order ⟨zeroThreads, 2#u16, balance, linearity⟩
      mutexRanks zeroRanks = ok (.Ok ()) := by
  obtain ⟨⟨stored, locks, balance, linearity⟩, constructed, storedEqual, locksEqual⟩ :=
    new_complete_of_threadsWF 2#usize zeroThreads (by decide) (by scalar_tac) zeroWF
  dsimp only at storedEqual locksEqual
  subst stored
  have exactLocks : locks = 2#u16 := UScalar.eq_of_val_eq locksEqual
  subst locks
  let p : deadlock.join.Programs := ⟨zeroThreads, 2#u16, balance, linearity⟩
  let valid := (KripkeJoinAdmission.built_of_new p constructed).valid
  have projected := zero_program balance linearity valid
  have shape : Kripke.Join.Order.RankShape p mutexRanks.val zeroRanks.val := by
    constructor <;> rfl
  have ordered : Kripke.Join.Order.Ordered p mutexRanks.val zeroRanks.val := by
    apply (KripkeJoinOrder.ordered_iff p valid _ _ shape).mpr
    rw [projected]
    change Join.Order.ResourceOrdered
      (fun first second => KripkeJoinOrder.rank p mutexRanks.val zeroRanks.val shape first <
        KripkeJoinOrder.rank p mutexRanks.val zeroRanks.val shape second) (ReceiptScripts.program 0)
    rw [zero_rank balance linearity shape]
    exact ReceiptScripts.resourceOrdered 0
  refine ⟨balance, linearity, constructed, ?_⟩
  apply (Kripke.Join.Order.check_order_success_iff p mutexRanks zeroRanks valid).mpr
  refine ⟨shape, (KripkeJoinAdmission.balanced_iff p constructed).mpr ?_,
    (KripkeJoinAdmission.joinLinear_iff p constructed).mpr ?_, ordered⟩
  · rw [projected]
    exact ReceiptScripts.balanced 0
  · rw [projected]
    exact ReceiptScripts.joinLinear 0

private theorem two_calls : ∃ balance linearity,
    deadlock.join.Programs.new 2#usize twoThreads =
      ok (.Ok ⟨twoThreads, 2#u16, balance, linearity⟩) ∧
    deadlock.join.order.check_order ⟨twoThreads, 2#u16, balance, linearity⟩
      mutexRanks twoRanks = ok (.Ok ()) := by
  obtain ⟨⟨stored, locks, balance, linearity⟩, constructed, storedEqual, locksEqual⟩ :=
    new_complete_of_threadsWF 2#usize twoThreads (by decide) (by scalar_tac) twoWF
  dsimp only at storedEqual locksEqual
  subst stored
  have exactLocks : locks = 2#u16 := UScalar.eq_of_val_eq locksEqual
  subst locks
  let p : deadlock.join.Programs := ⟨twoThreads, 2#u16, balance, linearity⟩
  let valid := (KripkeJoinAdmission.built_of_new p constructed).valid
  have projected := two_program balance linearity valid
  have shape : Kripke.Join.Order.RankShape p mutexRanks.val twoRanks.val := by
    constructor <;> rfl
  have ordered : Kripke.Join.Order.Ordered p mutexRanks.val twoRanks.val := by
    apply (KripkeJoinOrder.ordered_iff p valid _ _ shape).mpr
    rw [projected]
    change Join.Order.ResourceOrdered
      (fun first second => KripkeJoinOrder.rank p mutexRanks.val twoRanks.val shape first <
        KripkeJoinOrder.rank p mutexRanks.val twoRanks.val shape second) (ReceiptScripts.program 2)
    rw [two_rank balance linearity shape]
    exact ReceiptScripts.resourceOrdered 2
  refine ⟨balance, linearity, constructed, ?_⟩
  apply (Kripke.Join.Order.check_order_success_iff p mutexRanks twoRanks valid).mpr
  refine ⟨shape, (KripkeJoinAdmission.balanced_iff p constructed).mpr ?_,
    (KripkeJoinAdmission.joinLinear_iff p constructed).mpr ?_, ordered⟩
  · rw [projected]
    exact ReceiptScripts.balanced 2
  · rw [projected]
    exact ReceiptScripts.joinLinear 2

private def zeroStored : deadlock.join.Programs := ⟨zeroThreads, 2#u16, .Balanced, .Linear⟩
private def twoStored : deadlock.join.Programs := ⟨twoThreads, 2#u16, .Balanced, .Linear⟩

private theorem zero_checked :
    deadlock.join.Programs.new 2#usize zeroThreads = ok (.Ok zeroStored) ∧
    deadlock.join.order.check_order zeroStored mutexRanks zeroRanks = ok (.Ok ()) := by
  obtain ⟨balance, linearity, constructed, checked⟩ := zero_calls
  have accepted := (Kripke.Join.Order.check_order_success_iff _ mutexRanks zeroRanks
    (KripkeJoinAdmission.built_of_new _ constructed).valid).mp checked
  have balanced : balance = .Balanced := accepted.2.1
  have linear : linearity = .Linear := accepted.2.2.1
  subst balance
  subst linearity
  exact ⟨constructed, checked⟩

private theorem two_checked :
    deadlock.join.Programs.new 2#usize twoThreads = ok (.Ok twoStored) ∧
    deadlock.join.order.check_order twoStored mutexRanks twoRanks = ok (.Ok ()) := by
  obtain ⟨balance, linearity, constructed, checked⟩ := two_calls
  have accepted := (Kripke.Join.Order.check_order_success_iff _ mutexRanks twoRanks
    (KripkeJoinAdmission.built_of_new _ constructed).valid).mp checked
  have balanced : balance = .Balanced := accepted.2.1
  have linear : linearity = .Linear := accepted.2.2.1
  subst balance
  subst linearity
  exact ⟨constructed, checked⟩

/-- Actual successful calls certify both retained releases when the roster has no remotes. -/
theorem zero_actual_service_certificate :
    deadlock.join.Programs.new 2#usize zeroThreads = ok (.Ok zeroStored) ∧
    deadlock.join.order.check_order zeroStored mutexRanks zeroRanks = ok (.Ok ()) ∧
    DeadlockFree (ReceiptSuffix.service 0) ReceiptSuffix.Final (ReceiptSuffix.entry 0) := by
  obtain ⟨constructed, checked⟩ := zero_checked
  refine ⟨constructed, checked, ?_⟩
  have projected : KripkeJoin.program zeroStored
      (KripkeJoinAdmission.built_of_new zeroStored constructed).valid = ReceiptScripts.program 0 :=
    zero_program .Balanced .Linear (KripkeJoinAdmission.built_of_new zeroStored constructed).valid
  apply ordered_protocol_deadlockFree zeroStored constructed mutexRanks zeroRanks checked
    (ReceiptSuffix.service 0) ReceiptSuffix.Final (ReceiptSuffix.entry 0) ReceiptRelation.Represents
  · intro current reached
    rw [projected]
    exact ReceiptRelation.endpoint_coverage reached
  · intro current script reached scriptReached represented terminal
    rw [projected] at scriptReached
    exact ReceiptRelation.blocking reached scriptReached represented terminal
  · intro current script reached scriptReached represented terminal finished
    rw [projected] at scriptReached
    exact ReceiptRelation.finality reached scriptReached represented terminal finished

/-- Two remote commitments use the exact generated family and its closed service relation. -/
theorem two_actual_service_certificate :
    deadlock.join.Programs.new 2#usize twoThreads = ok (.Ok twoStored) ∧
    deadlock.join.order.check_order twoStored mutexRanks twoRanks = ok (.Ok ()) ∧
    DeadlockFree (ReceiptSuffix.service 2) ReceiptSuffix.Final (ReceiptSuffix.entry 2) := by
  obtain ⟨constructed, checked⟩ := two_checked
  refine ⟨constructed, checked, ?_⟩
  have projected : KripkeJoin.program twoStored
      (KripkeJoinAdmission.built_of_new twoStored constructed).valid = ReceiptScripts.program 2 :=
    two_program .Balanced .Linear (KripkeJoinAdmission.built_of_new twoStored constructed).valid
  apply ordered_protocol_deadlockFree twoStored constructed mutexRanks twoRanks checked
    (ReceiptSuffix.service 2) ReceiptSuffix.Final (ReceiptSuffix.entry 2) ReceiptRelation.Represents
  · intro current reached
    rw [projected]
    exact ReceiptRelation.endpoint_coverage reached
  · intro current script reached scriptReached represented terminal
    rw [projected] at scriptReached
    exact ReceiptRelation.blocking reached scriptReached represented terminal
  · intro current script reached scriptReached represented terminal finished
    rw [projected] at scriptReached
    exact ReceiptRelation.finality reached scriptReached represented terminal finished

end Minerva.Verification.KripkeJoinTransferExamples

/-- info: 'Minerva.Verification.KripkeJoinTransferExamples.zero_actual_service_certificate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeJoinTransferExamples.zero_actual_service_certificate

/-- info: 'Minerva.Verification.KripkeJoinTransferExamples.two_actual_service_certificate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeJoinTransferExamples.two_actual_service_certificate
