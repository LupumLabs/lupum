import Intuitif.Funs
import Intuit.Memory

/-!
Actual owned-record transitions from the runnable retry example. Refusal occurs
before any output write. Receipt validation compares a state coordinate and value;
it does not authenticate an owner or confer execution authority.
-/

namespace Minerva.Verification.Intuitif.Runtime

open Aeneas Aeneas.Std Result WP intuitif_capture

def required : runtime.Observation → Std.Usize
  | .Primary => 2#usize
  | .Replica => 1#usize

def primaryValue (owner : runtime.Owner) : Bool :=
  owner.primary.val.getD 0 false && owner.primary.val.getD 1 false

def recorded (state : runtime.State) : runtime.Observation → Option Bool
  | .Primary => state.primary
  | .Replica => state.replica

theorem validate_exact (receipt : runtime.Receipt) (state : runtime.State) :
    runtime_validate receipt state = ok true ↔ recorded state receipt.observation = some receipt.value := by
  cases receipt with
  | mk observation value =>
    cases observation with
    | Primary => cases coordinate : state.primary <;> cases value <;>
        simp [runtime_validate, runtime.Receipt.validate, recorded, coordinate]
    | Replica => cases coordinate : state.replica <;> cases value <;>
        simp [runtime_validate, runtime.Receipt.validate, recorded, coordinate]

theorem refusal (owner : runtime.Owner) (observation : runtime.Observation) (output : Slice Bool)
    (short : output.val.length < (required observation).val) :
    runtime_observe owner observation output =
      ok (.Refused owner (.Storage (required observation) (Slice.len output)), output) := by
  cases observation with
  | Primary =>
    have failed : Slice.len output < 2#usize := by
      simp only [required] at short
      scalar_tac
    simp only [runtime_observe, runtime.Owner.observe, required, bind_tc_ok, failed, ite_true]
  | Replica =>
    have failed : Slice.len output < 1#usize := by
      simp only [required] at short
      scalar_tac
    simp only [runtime_observe, runtime.Owner.observe, required, bind_tc_ok, failed, ite_true]

theorem array_index (values : Array Bool 2#usize) (index : Std.Usize) (inside : index.val < 2) :
    Array.index_usize values index = ok (values.val.getD index.val false) := by
  obtain ⟨value, execution, content⟩ := spec_imp_exists
    (Array.index_usize_spec values index (by simpa using inside))
  rw [execution, content]
  rw [List.getD, List.getElem?_eq_getElem (show index.val < values.val.length by simpa using inside)]
  rfl

theorem primary (owner : runtime.Owner) (output : Slice Bool) (capacity : 2 ≤ output.val.length) :
    runtime_observe owner .Primary output =
      ok (.Observed { owner with state := { owner.state with primary := some (primaryValue owner) } }
        ⟨.Primary, primaryValue owner⟩,
        (output.setAtNat 0 (owner.primary.val.getD 0 false)).setAtNat 1 (owner.primary.val.getD 1 false)) := by
  have notShort : ¬ Slice.len output < 2#usize := by scalar_tac
  have zeroBound : 0 < output.val.length := by omega
  have oneBound : 1 < output.val.length := by omega
  have firstLength : (output.setAtNat 0 (owner.primary.val.getD 0 false)).val.length = output.val.length := by
    simp only [Slice.setAtNat, List.length_set]
  simp only [runtime_observe, runtime.Owner.observe, bind_tc_ok, notShort, ite_false]
  rw [array_index owner.primary 0#usize (by decide)]
  simp only [bind_tc_ok, UScalar.ofNatCore_val_eq]
  rw [Intuit.slice_update output 0#usize _ (by exact zeroBound)]
  simp only [bind_tc_ok]
  rw [array_index owner.primary 1#usize (by decide)]
  simp only [bind_tc_ok, UScalar.ofNatCore_val_eq]
  rw [Intuit.slice_update _ 1#usize _ (by
    simpa only [UScalar.ofNatCore_val_eq, Slice.setAtNat, List.length_set] using oneBound)]
  simp only [bind_tc_ok, UScalar.ofNatCore_val_eq]
  have zero : ((output.setAtNat 0 (owner.primary.val.getD 0 false)).setAtNat 1
      (owner.primary.val.getD 1 false)).val.getD 0 false = owner.primary.val.getD 0 false := by
    rw [Intuit.updated_value _ 1 0 _ (by rw [firstLength]; exact oneBound), if_neg (by decide),
      Intuit.updated_value _ 0 0 _ zeroBound, if_pos rfl]
  have one : ((output.setAtNat 0 (owner.primary.val.getD 0 false)).setAtNat 1
      (owner.primary.val.getD 1 false)).val.getD 1 false = owner.primary.val.getD 1 false := by
    rw [Intuit.updated_value _ 1 1 _ (by rw [firstLength]; exact oneBound), if_pos rfl]
  rw [Intuit.slice_index _ 0#usize false (by
    simpa only [UScalar.ofNatCore_val_eq, Slice.setAtNat, List.length_set] using zeroBound)]
  simp only [bind_tc_ok, UScalar.ofNatCore_val_eq, zero]
  cases head : owner.primary.val.getD 0 false
  · simp only [head, Bool.false_eq_true, ite_false, primaryValue, Bool.false_and]
  · simp only [ite_true]
    simp only [head] at one
    rw [Intuit.slice_index _ 1#usize false (by
      simpa only [UScalar.ofNatCore_val_eq, Slice.setAtNat, List.length_set] using oneBound)]
    simp only [bind_tc_ok, UScalar.ofNatCore_val_eq, one, primaryValue, head, Bool.true_and]

theorem replica (owner : runtime.Owner) (output : Slice Bool) (capacity : 1 ≤ output.val.length) :
    runtime_observe owner .Replica output =
      ok (.Observed { owner with state := { owner.state with replica := some owner.replica } }
        ⟨.Replica, owner.replica⟩, output.setAtNat 0 owner.replica) := by
  have notShort : ¬ Slice.len output < 1#usize := by scalar_tac
  have zeroBound : 0 < output.val.length := by omega
  simp only [runtime_observe, runtime.Owner.observe, bind_tc_ok, notShort, ite_false]
  rw [Intuit.slice_update output 0#usize _ zeroBound]
  simp only [bind_tc_ok, UScalar.ofNatCore_val_eq]
  rw [Intuit.slice_index _ 0#usize false (by
    simpa only [UScalar.ofNatCore_val_eq, Slice.setAtNat, List.length_set] using zeroBound)]
  simp only [bind_tc_ok, UScalar.ofNatCore_val_eq]
  rw [Intuit.updated_value _ 0 0 _ zeroBound, if_pos rfl]

theorem run (owner : runtime.Owner) (observation : runtime.Observation) (output : Slice Bool) :
    ∃ transition updated, runtime_observe owner observation output = ok (transition, updated) ∧
      Intuit.Preserves output updated 0 (required observation).val ∧
      match transition with
      | .Refused returned (.Storage needed available) =>
          returned = owner ∧ needed = required observation ∧ available = Slice.len output ∧
            output.val.length < (required observation).val ∧ updated = output
      | .Observed returned receipt =>
          returned.primary = owner.primary ∧ returned.replica = owner.replica ∧
            receipt.observation = observation ∧ runtime_validate receipt returned.state = ok true := by
  by_cases short : output.val.length < (required observation).val
  · exact ⟨_, _, refusal owner observation output short, Intuit.preserves_refl _ _ _,
      rfl, rfl, rfl, short, rfl⟩
  · cases observation with
    | Primary =>
      have capacity : 2 ≤ output.val.length := by simpa [required] using Nat.le_of_not_gt short
      refine ⟨_, _, primary owner output capacity, ?_, rfl, rfl, rfl, ?_⟩
      · apply Intuit.preserves_update _
        · apply Intuit.preserves_update _ (Intuit.preserves_refl _ _ _) (by omega) (by simp [required]) (by omega)
        · omega
        · simp [required]
        · simpa using (by omega : 1 < output.val.length)
      · exact (validate_exact _ _).mpr rfl
    | Replica =>
      have capacity : 1 ≤ output.val.length := by simpa [required] using Nat.le_of_not_gt short
      refine ⟨_, _, replica owner output capacity, ?_, rfl, rfl, rfl, ?_⟩
      · exact Intuit.preserves_update _ (Intuit.preserves_refl _ _ _) (by omega) (by simp [required]) (by omega)
      · exact (validate_exact _ _).mpr rfl

theorem receipt_at_returned_state (owner : runtime.Owner) (observation : runtime.Observation)
    (output updated : Slice Bool) (returned : runtime.Owner) (receipt : runtime.Receipt)
    (execution : runtime_observe owner observation output = ok (.Observed returned receipt, updated)) :
    receipt.observation = observation ∧ runtime_validate receipt returned.state = ok true := by
  obtain ⟨transition, after, actual, _, checked⟩ := run owner observation output
  have same := Result.ok.inj (actual.symm.trans execution)
  cases same
  exact checked.2.2

end Minerva.Verification.Intuitif.Runtime

/-- info: 'Minerva.Verification.Intuitif.Runtime.required' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Runtime.required

/-- info: 'Minerva.Verification.Intuitif.Runtime.primaryValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Runtime.primaryValue

/-- info: 'Minerva.Verification.Intuitif.Runtime.recorded' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Runtime.recorded

/-- info: 'Minerva.Verification.Intuitif.Runtime.validate_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Runtime.validate_exact

/-- info: 'Minerva.Verification.Intuitif.Runtime.refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Runtime.refusal

/-- info: 'Minerva.Verification.Intuitif.Runtime.array_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Runtime.array_index

/-- info: 'Minerva.Verification.Intuitif.Runtime.primary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Runtime.primary

/-- info: 'Minerva.Verification.Intuitif.Runtime.replica' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Runtime.replica

/-- info: 'Minerva.Verification.Intuitif.Runtime.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Runtime.run

/-- info: 'Minerva.Verification.Intuitif.Runtime.receipt_at_returned_state' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Runtime.receipt_at_returned_state
