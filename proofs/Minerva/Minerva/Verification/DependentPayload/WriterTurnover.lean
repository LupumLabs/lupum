import Minerva.Verification.DependentPayload.WriterHandoff
import Mathlib.Algebra.BigOperators.Fin

set_option autoImplicit false

/-! Successive generated returns can thread restored scalars and explicit work credit.
The bounded family stores the existing receipts, not invocation or cell identities.
These contracts supply neither a recurring execution nor entry authority or service. -/

namespace Minerva.Verification.DependentPayload.WriterTurnover

open Aeneas Aeneas.Std Result
open dependent_payload.collection (Input)
open dependent_writer (Produced Written)
open scoped BigOperators

/-- Every successful producer spends collection work and its dependent tail unit. -/
def cost (input : Input) : Nat := (_root_.DependentPayload.Collection.required input).val + 1

/-- Exactly the supplied finite prefix, with one more allowance and scalar boundary. -/
abbrev Receipts {n : Nat} (input : Fin n → Input) (capacity index : Fin n → Usize)
    (allowance : Fin (n + 1) → Usize) (store : Fin (n + 1) → U32) :=
  (i : Fin n) → WriterHandoff.Receipt (input i) (capacity i) (index i)
    (allowance i.castSucc) (store i.castSucc)

variable {n : Nat} {input : Fin n → Input} {capacity index : Fin n → Usize}
  {allowance : Fin (n + 1) → Usize} {store : Fin (n + 1) → U32}

/-- Credit is declared at each boundary; the actual returned allowance is retained. -/
def AllowanceLinked (receipts : Receipts input capacity index allowance store)
    (credit : Fin n → Nat) : Prop :=
  ∀ i, (allowance i.succ).val = (receipts i).after.val + credit i

/-- The next call starts from the scalar restored by the completed preceding call. -/
def StoreLinked (receipts : Receipts input capacity index allowance store) : Prop :=
  ∀ i, store i.succ = WriterModel.numeral (receipts i).owner.packet.completion

theorem receipt_allowance {callInput : Input} {callCapacity callIndex remaining : Usize}
    {before : U32} (receipt : WriterHandoff.Receipt callInput callCapacity callIndex remaining before) :
    receipt.after.val + cost callInput = remaining.val := by
  obtain ⟨completion, returned, _, _, _, _⟩ :=
    WriterCorrespondence.produce_actual receipt.returned
  have spent := _root_.DependentPayload.Continuation.success_work returned
  dsimp only [cost]
  omega

/-- Callback witnesses certify supplied returns; no family of owners is chosen from proofs. -/
theorem store_link_realization (receipts : Receipts input capacity index allowance store)
    (linked : StoreLinked receipts) (i : Fin n) :
    ∃ next writeBack releaseBack,
      dependent_writer.produce (input i) (capacity i) (index i)
        (allowance i.castSucc) (store i.castSucc) =
          ok (.Ok (receipts i).owner, (receipts i).back, (receipts i).after) ∧
      dependent_writer.Produced.write (receipts i).owner = ok (.Written next, writeBack) ∧
      dependent_writer.Written.release next = ok (.Released (receipts i).owner.packet, releaseBack) ∧
      (receipts i).back (.Ok (writeBack (.Written (releaseBack (.Released (receipts i).owner.packet))))) =
        store i.succ := by
  obtain ⟨next, writeBack, releaseBack, written, released, restored, _, _, _, _, _⟩ :=
    WriterCorrespondence.complete_from_return (receipts i).returned
  exact ⟨next, writeBack, releaseBack, (receipts i).returned, written, released,
    restored.trans (linked i).symm⟩

/-- Finite accounting does not require another successful call after this prefix. -/
theorem finite_conservation (receipts : Receipts input capacity index allowance store)
    (credit : Fin n → Nat) (linked : AllowanceLinked receipts credit) :
    (allowance (Fin.last n)).val + ∑ i : Fin n, cost (input i) =
      (allowance 0).val + ∑ i : Fin n, credit i := by
  have balances :
      (∑ i : Fin n, (allowance i.succ).val) + (∑ i : Fin n, cost (input i)) =
        (∑ i : Fin n, (allowance i.castSucc).val) + (∑ i : Fin n, credit i) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have spent := receipt_allowance (receipts i)
    have replenished := linked i
    omega
  have boundaries :
      (∑ i : Fin n, (allowance i.castSucc).val) + (allowance (Fin.last n)).val =
        (allowance 0).val + ∑ i : Fin n, (allowance i.succ).val := by
    exact (Fin.sum_univ_castSucc (fun i : Fin (n + 1) => (allowance i).val)).symm.trans
      (Fin.sum_univ_succ (fun i : Fin (n + 1) => (allowance i).val))
  omega

theorem call_bound (receipts : Receipts input capacity index allowance store)
    (credit : Fin n → Nat) (linked : AllowanceLinked receipts credit) :
    n ≤ (allowance 0).val + ∑ i : Fin n, credit i := by
  have spent := finite_conservation receipts credit linked
  have calls : n ≤ ∑ i : Fin n, cost (input i) := by
    calc
      n = ∑ _i : Fin n, 1 := by simp
      _ ≤ ∑ i : Fin n, cost (input i) := by
        apply Finset.sum_le_sum
        intro i _
        exact Nat.succ_le_succ (Nat.zero_le _)
  omega

theorem no_credit_bound (receipts : Receipts input capacity index allowance store)
    (linked : AllowanceLinked receipts (fun _ => 0)) : n ≤ (allowance 0).val := by
  simpa using call_bound receipts (fun _ => 0) linked

/-- An infinite family is supplied data, not a recorded runtime execution. -/
abbrev InfiniteReceipts (input : Nat → Input) (capacity index allowance : Nat → Usize)
    (store : Nat → U32) :=
  (i : Nat) → WriterHandoff.Receipt (input i) (capacity i) (index i) (allowance i) (store i)

variable {streamInput : Nat → Input} {streamCapacity streamIndex streamAllowance : Nat → Usize}
  {streamStore : Nat → U32}

def InfiniteAllowanceLinked
    (receipts : InfiniteReceipts streamInput streamCapacity streamIndex streamAllowance streamStore)
    (credit : Nat → Nat) : Prop :=
  ∀ i, (streamAllowance (i + 1)).val = (receipts i).after.val + credit i

def InfiniteStoreLinked
    (receipts : InfiniteReceipts streamInput streamCapacity streamIndex streamAllowance streamStore) : Prop :=
  ∀ i, streamStore (i + 1) = WriterModel.numeral (receipts i).owner.packet.completion

def prefixReceipts
    (receipts : InfiniteReceipts streamInput streamCapacity streamIndex streamAllowance streamStore)
    (length : Nat) : Receipts (fun i : Fin length => streamInput i.val)
      (fun i => streamCapacity i.val) (fun i => streamIndex i.val)
      (fun i => streamAllowance i.val) (fun i => streamStore i.val) :=
  fun i => receipts i.val

theorem prefix_allowance_linked
    (receipts : InfiniteReceipts streamInput streamCapacity streamIndex streamAllowance streamStore)
    (credit : Nat → Nat) (linked : InfiniteAllowanceLinked receipts credit) (length : Nat) :
    AllowanceLinked (prefixReceipts receipts length) (fun i => credit i.val) := by
  intro i
  exact linked i.val

theorem prefix_store_linked
    (receipts : InfiniteReceipts streamInput streamCapacity streamIndex streamAllowance streamStore)
    (linked : InfiniteStoreLinked receipts) (length : Nat) :
    StoreLinked (prefixReceipts receipts length) := by
  intro i
  exact linked i.val

theorem infinite_prefix_conservation
    (receipts : InfiniteReceipts streamInput streamCapacity streamIndex streamAllowance streamStore)
    (credit : Nat → Nat) (linked : InfiniteAllowanceLinked receipts credit) (length : Nat) :
    (streamAllowance length).val + ∑ i : Fin length, cost (streamInput i.val) =
      (streamAllowance 0).val + ∑ i : Fin length, credit i.val :=
  finite_conservation (prefixReceipts receipts length) (fun i => credit i.val)
    (prefix_allowance_linked receipts credit linked length)

theorem no_infinite_zero_credit
    (receipts : InfiniteReceipts streamInput streamCapacity streamIndex streamAllowance streamStore) :
    ¬ InfiniteAllowanceLinked receipts (fun _ => 0) := by
  intro linked
  have bounded := no_credit_bound (prefixReceipts receipts ((streamAllowance 0).val + 1))
    (prefix_allowance_linked receipts (fun _ => 0) linked ((streamAllowance 0).val + 1))
  exact Nat.not_succ_le_self _ bounded

/-- Successful supplied families require unbounded cumulative declared credit. -/
theorem unbounded_cumulative_credit
    (receipts : InfiniteReceipts streamInput streamCapacity streamIndex streamAllowance streamStore)
    (credit : Nat → Nat) (linked : InfiniteAllowanceLinked receipts credit) (target : Nat) :
    target ≤ ∑ i : Fin ((streamAllowance 0).val + target), credit i.val := by
  have bounded := call_bound (prefixReceipts receipts ((streamAllowance 0).val + target))
    (fun i => credit i.val)
    (prefix_allowance_linked receipts credit linked ((streamAllowance 0).val + target))
  change (streamAllowance 0).val + target ≤
    (streamAllowance 0).val + ∑ i : Fin ((streamAllowance 0).val + target), credit i.val at bounded
  exact Nat.le_of_add_le_add_left bounded

end Minerva.Verification.DependentPayload.WriterTurnover

/-- info: 'Minerva.Verification.DependentPayload.WriterTurnover.cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterTurnover.cost

/-- info: 'Minerva.Verification.DependentPayload.WriterTurnover.Receipts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterTurnover.Receipts

/-- info: 'Minerva.Verification.DependentPayload.WriterTurnover.AllowanceLinked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterTurnover.AllowanceLinked

/-- info: 'Minerva.Verification.DependentPayload.WriterTurnover.StoreLinked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterTurnover.StoreLinked

/-- info: 'Minerva.Verification.DependentPayload.WriterTurnover.receipt_allowance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterTurnover.receipt_allowance

/-- info: 'Minerva.Verification.DependentPayload.WriterTurnover.store_link_realization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterTurnover.store_link_realization

/-- info: 'Minerva.Verification.DependentPayload.WriterTurnover.finite_conservation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterTurnover.finite_conservation

/-- info: 'Minerva.Verification.DependentPayload.WriterTurnover.call_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterTurnover.call_bound

/-- info: 'Minerva.Verification.DependentPayload.WriterTurnover.no_credit_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterTurnover.no_credit_bound

/-- info: 'Minerva.Verification.DependentPayload.WriterTurnover.InfiniteReceipts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterTurnover.InfiniteReceipts

/-- info: 'Minerva.Verification.DependentPayload.WriterTurnover.InfiniteAllowanceLinked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterTurnover.InfiniteAllowanceLinked

/-- info: 'Minerva.Verification.DependentPayload.WriterTurnover.InfiniteStoreLinked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterTurnover.InfiniteStoreLinked

/-- info: 'Minerva.Verification.DependentPayload.WriterTurnover.prefixReceipts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterTurnover.prefixReceipts

/-- info: 'Minerva.Verification.DependentPayload.WriterTurnover.prefix_allowance_linked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterTurnover.prefix_allowance_linked

/-- info: 'Minerva.Verification.DependentPayload.WriterTurnover.prefix_store_linked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterTurnover.prefix_store_linked

/-- info: 'Minerva.Verification.DependentPayload.WriterTurnover.infinite_prefix_conservation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterTurnover.infinite_prefix_conservation

/-- info: 'Minerva.Verification.DependentPayload.WriterTurnover.no_infinite_zero_credit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterTurnover.no_infinite_zero_credit

/-- info: 'Minerva.Verification.DependentPayload.WriterTurnover.unbounded_cumulative_credit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterTurnover.unbounded_cumulative_credit
