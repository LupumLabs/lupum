import Minerva.Verification.DependentPayload.WriterTurnover

set_option autoImplicit false

/-! Two existing producer profiles restore the same scalar and spend six work units.
Repeated mathematical receipt data may coincide; explicit credit does not grant
fresh runtime invocation identity, current authority, or environmental service. -/

namespace Minerva.Verification.DependentPayload.WriterTurnoverExamples

open Aeneas Aeneas.Std Result
open dependent_payload.collection (Input)
open dependent_payload.continuation (Completion)
open dependent_writer (Packet)
open WriterTurnover
open scoped BigOperators

private def pCompletion : Completion :=
  ⟨⟨.One, _root_.DependentPayload.Collection.vector .One⟩, .One false, .One .One⟩

private def qCompletion : Completion :=
  ⟨⟨.Two, _root_.DependentPayload.Collection.vector .Two⟩, .Two .Zero, .Two .One⟩

private def pPacket : Packet := ⟨0#usize, pCompletion⟩
private def qPacket : Packet := ⟨2#usize, qCompletion⟩

private theorem pRun : dependent_payload.continuation.run .One 5#usize 0#usize 8#usize =
    ok (.Ok pCompletion, 2#usize) := by
  rw [_root_.DependentPayload.Continuation.run_exact]
  rfl

private theorem qRun : dependent_payload.continuation.run .Two 5#usize 2#usize 8#usize =
    ok (.Ok qCompletion, 2#usize) := by
  rw [_root_.DependentPayload.Continuation.run_exact]
  rfl

private def pReceipt : WriterHandoff.Receipt .One 5#usize 0#usize 8#usize 1#u32 where
  owner := WriterCorrespondence.pending pPacket 1#u32
  back := WriterCorrespondence.productionBack 1#u32
  after := 2#usize
  returned := WriterCorrespondence.produce_exact 1#u32 pRun

private def qReceipt : WriterHandoff.Receipt .Two 5#usize 2#usize 8#usize 1#u32 where
  owner := WriterCorrespondence.pending qPacket 1#u32
  back := WriterCorrespondence.productionBack 1#u32
  after := 2#usize
  returned := WriterCorrespondence.produce_exact 1#u32 qRun

private def exitAllowance : Fin 2 → Usize := Fin.cases 8#usize (fun _ => 2#usize)

private def exitReceipts : Receipts (fun _ : Fin 1 => Input.One) (fun _ => 5#usize)
    (fun _ => 0#usize) exitAllowance (fun _ => 1#u32) :=
  Fin.cases pReceipt (fun impossible => Fin.elim0 impossible)

private theorem exitAllowanceLinked : AllowanceLinked exitReceipts (fun _ => 0) := by
  intro i
  exact Fin.cases (by rfl) (fun impossible => Fin.elim0 impossible) i

private theorem exitStoreLinked : StoreLinked exitReceipts := by
  intro i
  refine Fin.cases ?_ (fun impossible => Fin.elim0 impossible) i
  apply UScalar.eq_of_val_eq
  rfl

private def inputAt (position : Nat) : Input := if position % 2 = 0 then .One else .Two
private def indexAt (position : Nat) : Usize := if position % 2 = 0 then 0#usize else 2#usize
private def completionAt (position : Nat) : Completion :=
  if position % 2 = 0 then pCompletion else qCompletion

private theorem runAt (position : Nat) :
    dependent_payload.continuation.run (inputAt position) 5#usize (indexAt position) 8#usize =
      ok (.Ok (completionAt position), 2#usize) := by
  by_cases even : position % 2 = 0
  · simpa only [inputAt, indexAt, completionAt, if_pos even] using pRun
  · simpa only [inputAt, indexAt, completionAt, if_neg even] using qRun

/-- The alternating profile is supplied explicitly, rather than selected by the native packet. -/
private def receiptsAt : InfiniteReceipts inputAt (fun _ => 5#usize) indexAt
    (fun _ => 8#usize) (fun _ => 1#u32) := fun position => {
  owner := WriterCorrespondence.pending ⟨indexAt position, completionAt position⟩ 1#u32
  back := WriterCorrespondence.productionBack 1#u32
  after := 2#usize
  returned := WriterCorrespondence.produce_exact 1#u32 (runAt position)
}

private theorem actualAfter (position : Nat) : (receiptsAt position).after = 2#usize := rfl

private theorem actualScalar (position : Nat) :
    WriterModel.numeral (receiptsAt position).owner.packet.completion = 1#u32 := by
  change WriterModel.numeral (completionAt position) = 1#u32
  unfold completionAt
  split
  all_goals
    apply UScalar.eq_of_val_eq
    rfl

private def twoInput : Fin 2 → Input := Fin.cases .One (Fin.cases .Two Fin.elim0)
private def twoIndex : Fin 2 → Usize := Fin.cases 0#usize (Fin.cases 2#usize Fin.elim0)

private def twoReceipts : Receipts twoInput (fun _ => 5#usize) twoIndex
    (fun _ => 8#usize) (fun _ => 1#u32) :=
  Fin.cases pReceipt (Fin.cases qReceipt (fun impossible => Fin.elim0 impossible))

private theorem twoAllowanceLinked : AllowanceLinked twoReceipts (fun _ => 6) := by
  intro i
  exact Fin.cases (by rfl)
    (fun j => Fin.cases (by rfl) (fun impossible => Fin.elim0 impossible) j) i

private theorem twoStoreLinked : StoreLinked twoReceipts := by
  intro i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun impossible => Fin.elim0 impossible) j) i
  all_goals
    apply UScalar.eq_of_val_eq
    rfl

private theorem twoAfter (i : Fin 2) : (twoReceipts i).after = 2#usize :=
  Fin.cases rfl (fun j => Fin.cases rfl (fun impossible => Fin.elim0 impossible) j) i

private theorem twoCost (i : Fin 2) : cost (twoInput i) = 6 := by
  have balance := receipt_allowance (twoReceipts i)
  rw [twoAfter] at balance
  change 2 + cost (twoInput i) = 8 at balance
  omega

private theorem actualCost (position : Nat) : cost (inputAt position) = 6 := by
  have balance := receipt_allowance (receiptsAt position)
  rw [actualAfter] at balance
  change 2 + cost (inputAt position) = 8 at balance
  omega

private theorem allowanceLinked : InfiniteAllowanceLinked receiptsAt (fun _ => 6) := by
  intro position
  rw [actualAfter]
  rfl

private theorem storeLinked : InfiniteStoreLinked receiptsAt := by
  intro position
  exact (actualScalar position).symm

/-- One supplied call ends with allowance two and store one, without a final-boundary receipt. -/
theorem finite_exit_needs_no_successor_receipt :
    (exitReceipts 0).after = 2#usize ∧
      AllowanceLinked exitReceipts (fun _ => 0) ∧ StoreLinked exitReceipts ∧
      (2 : Nat) + cost Input.One = 8 ∧
      ∃ next writeBack releaseBack,
        dependent_writer.produce .One 5#usize 0#usize 8#usize 1#u32 =
          ok (.Ok (exitReceipts 0).owner, (exitReceipts 0).back, 2#usize) ∧
        dependent_writer.Produced.write (exitReceipts 0).owner = ok (.Written next, writeBack) ∧
        dependent_writer.Written.release next = ok (.Released (exitReceipts 0).owner.packet, releaseBack) ∧
        (exitReceipts 0).back
          (.Ok (writeBack (.Written (releaseBack (.Released (exitReceipts 0).owner.packet))))) = 1#u32 := by
  refine ⟨rfl, exitAllowanceLinked, exitStoreLinked, ?_, ?_⟩
  · have conserved := finite_conservation exitReceipts (fun _ => 0) exitAllowanceLinked
    change (2 : Nat) + (∑ _i : Fin 1, cost Input.One) = 8 + (∑ _i : Fin 1, (0 : Nat)) at conserved
    simpa using conserved
  · exact store_link_realization exitReceipts exitStoreLinked 0

/-- Every position retains actual production and both actual callback phase returns. -/
theorem each_actual_callback_chain_returns_one (position : Nat) :
    ∃ next writeBack releaseBack,
      dependent_writer.produce (inputAt position) 5#usize (indexAt position) 8#usize 1#u32 =
        ok (.Ok (receiptsAt position).owner, (receiptsAt position).back, (receiptsAt position).after) ∧
      dependent_writer.Produced.write (receiptsAt position).owner = ok (.Written next, writeBack) ∧
      dependent_writer.Written.release next = ok (.Released (receiptsAt position).owner.packet, releaseBack) ∧
      (receiptsAt position).back
        (.Ok (writeBack (.Written (releaseBack (.Released (receiptsAt position).owner.packet))))) = 1#u32 :=
  store_link_realization (prefixReceipts receiptsAt (position + 1))
    (prefix_store_linked receiptsAt storeLinked (position + 1)) (Fin.last position)

theorem two_calls_with_explicit_credit :
    twoReceipts 0 = pReceipt ∧ twoReceipts 1 = qReceipt ∧
      (twoReceipts 0).after = 2#usize ∧ (twoReceipts 1).after = 2#usize ∧
      AllowanceLinked twoReceipts (fun _ => 6) ∧ StoreLinked twoReceipts ∧
      (∑ i : Fin 2, cost (twoInput i)) = 12 ∧
      (8 : Nat) + (∑ i : Fin 2, cost (twoInput i)) = 8 + (∑ _i : Fin 2, 6) := by
  refine ⟨rfl, rfl, twoAfter 0, twoAfter 1, twoAllowanceLinked, twoStoreLinked, ?_, ?_⟩
  · simp [twoCost]
  · exact finite_conservation twoReceipts (fun _ => 6) twoAllowanceLinked

/-- Arbitrary finite prefixes are genuine supplied returns with exactly six credits per call. -/
theorem arbitrary_prefix_accounting (length : Nat) :
    AllowanceLinked (prefixReceipts receiptsAt length) (fun _ => 6) ∧
      StoreLinked (prefixReceipts receiptsAt length) ∧
      (∑ i : Fin length, cost (inputAt i.val)) = 6 * length ∧
      (∑ _i : Fin length, 6) = 6 * length ∧
      (8 : Nat) + (∑ i : Fin length, cost (inputAt i.val)) = 8 + (∑ _i : Fin length, 6) := by
  refine ⟨prefix_allowance_linked receiptsAt (fun _ => 6) allowanceLinked length,
    prefix_store_linked receiptsAt storeLinked length, ?_, ?_,
    infinite_prefix_conservation receiptsAt (fun _ => 6) allowanceLinked length⟩
  · simp [actualCost, Nat.mul_comm]
  · simp [Nat.mul_comm]

/-- Resetting eight after a return of two requires exactly six declared credits. -/
theorem every_reset_requires_six (length : Nat) (credit : Fin length → Nat)
    (linked : AllowanceLinked (prefixReceipts receiptsAt length) credit) (i : Fin length) :
    credit i = 6 := by
  have replenished := linked i
  change (8 : Nat) = (receiptsAt i.val).after.val + credit i at replenished
  rw [actualAfter] at replenished
  change (8 : Nat) = 2 + credit i at replenished
  omega

theorem reset_without_credit_rejected :
    ¬ AllowanceLinked (prefixReceipts receiptsAt 1) (fun _ => 0) := by
  intro linked
  have impossible := every_reset_requires_six 1 (fun _ => 0) linked 0
  omega

private def wrongStore : Fin 2 → U32 := Fin.cases 1#u32 (fun _ => 91#u32)

private def wrongStoreReceipts : Receipts (fun _ : Fin 1 => Input.One) (fun _ => 5#usize)
    (fun _ => 0#usize) (fun _ => 8#usize) wrongStore := by
  intro i
  have unique : i = 0 := Subsingleton.elim _ _
  subst i
  exact pReceipt

theorem successor_store_91_rejected : ¬ StoreLinked wrongStoreReceipts := by
  intro linked
  have wrong := congrArg UScalar.val (linked 0)
  change (91 : Nat) = 1 at wrong
  omega

/-- Distinct list positions can retain equal complete receipt data under lawful credit.
Accounting therefore supplies no fresh runtime invocation or one-use entry authority. -/
theorem equal_receipt_data_at_distinct_positions :
    (0 : Nat) ≠ 2 ∧ receiptsAt 0 = receiptsAt 2 ∧
      InfiniteAllowanceLinked receiptsAt (fun _ => 6) ∧ InfiniteStoreLinked receiptsAt :=
  ⟨by decide, rfl, allowanceLinked, storeLinked⟩

theorem zero_credit_infinite_family_rejected :
    ¬ InfiniteAllowanceLinked receiptsAt (fun _ => 0) :=
  no_infinite_zero_credit receiptsAt

theorem supplied_family_needs_unbounded_credit (target : Nat) :
    target ≤ ∑ _i : Fin (8 + target), 6 :=
  unbounded_cumulative_credit receiptsAt (fun _ => 6) allowanceLinked target

end Minerva.Verification.DependentPayload.WriterTurnoverExamples

/-- info: 'Minerva.Verification.DependentPayload.WriterTurnoverExamples.finite_exit_needs_no_successor_receipt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterTurnoverExamples.finite_exit_needs_no_successor_receipt

/-- info: 'Minerva.Verification.DependentPayload.WriterTurnoverExamples.each_actual_callback_chain_returns_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterTurnoverExamples.each_actual_callback_chain_returns_one

/-- info: 'Minerva.Verification.DependentPayload.WriterTurnoverExamples.two_calls_with_explicit_credit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterTurnoverExamples.two_calls_with_explicit_credit

/-- info: 'Minerva.Verification.DependentPayload.WriterTurnoverExamples.arbitrary_prefix_accounting' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterTurnoverExamples.arbitrary_prefix_accounting

/-- info: 'Minerva.Verification.DependentPayload.WriterTurnoverExamples.every_reset_requires_six' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterTurnoverExamples.every_reset_requires_six

/-- info: 'Minerva.Verification.DependentPayload.WriterTurnoverExamples.reset_without_credit_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterTurnoverExamples.reset_without_credit_rejected

/-- info: 'Minerva.Verification.DependentPayload.WriterTurnoverExamples.successor_store_91_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterTurnoverExamples.successor_store_91_rejected

/-- info: 'Minerva.Verification.DependentPayload.WriterTurnoverExamples.equal_receipt_data_at_distinct_positions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterTurnoverExamples.equal_receipt_data_at_distinct_positions

/-- info: 'Minerva.Verification.DependentPayload.WriterTurnoverExamples.zero_credit_infinite_family_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterTurnoverExamples.zero_credit_infinite_family_rejected

/-- info: 'Minerva.Verification.DependentPayload.WriterTurnoverExamples.supplied_family_needs_unbounded_credit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterTurnoverExamples.supplied_family_needs_unbounded_credit
