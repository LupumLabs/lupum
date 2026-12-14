import Minerva.Verification.Issy.SharedBoundsFutureWitnesses
import Minerva.Intuit.WeightedObserver.Execution

/-! Complete generated returns instantiate the scalar observer policy. A receipt
refines the existing request/reply pair by returned-owner validity. It adds no
runtime identity or native decoding claim. -/

namespace Minerva.Verification.Issy.SharedBoundsWeightedExecution

open Aeneas Aeneas.Std issy_lifecycle bounds shared_bounds
open SharedBoundsFutureCore
open Minerva.Intuit.WeightedObserver

abbrev Receipt := { event : Event // SharedBoundsGenerated.Valid event.2.owner }

def returnedOwner (receipt : Receipt) : State :=
  ⟨receipt.val.2.owner, receipt.property⟩

def actualReceipt (source : State) (request : Request) : Receipt :=
  ⟨SharedBoundsFutureWitnesses.actualEvent source request,
    SharedBoundsGenerated.complete_valid source.val source.property request⟩

def present (source : State) : Finset (Fin 2) :=
  Finset.univ.filter (fun atom => if atom = 0 then left source = true else right source = true)

@[simp] theorem mem_present (source : State) (atom : Fin 2) :
    atom ∈ present source ↔ atoms atom source := by simp [present, atoms]

def unitCost : Cost (Fin 2) where
  weight _ := 1
  positive _ := by decide

/-- Accepted identity and non-acquiring updates are neutral but still charged. -/
def effect (source : State) (receipt : Receipt) : Effect (Fin 2) :=
  match receipt.val.2.invocation.decision with
  | .Refused _ => .refused
  | .Accepted =>
      match receipt.val.1.side with
      | .Left =>
          if left source = false ∧ SharedBoundsGenerated.leftMembership receipt.val.2.owner = true
          then .acquire 0 else .neutral
      | .Right =>
          if right source = false ∧ SharedBoundsGenerated.rightMembership receipt.val.2.owner = true
          then .acquire 1 else .neutral

def execution : Execution (Fin 2) State Receipt where
  present := present
  credit := credits
  returns source receipt := SharedBounds.invoke source.val receipt.val.1 = .ok receipt.val.2
  returnedOwner := returnedOwner
  effect := effect

theorem actual_return (source : State) (request : Request) :
    execution.returns source (actualReceipt source request) :=
  SharedBoundsGenerated.invoke_complete source.val request

theorem receipt_exact (source : State) (receipt : Receipt)
    (actual : execution.returns source receipt) :
    receipt = actualReceipt source receipt.val.1 := by
  apply Subtype.ext
  exact Prod.ext rfl (SharedBoundsGenerated.returned_exact _ _ _ actual)

theorem request_retained (source : State) (receipt : Receipt)
    (actual : execution.returns source receipt) :
    receipt.val.2.invocation.request = receipt.val.1 :=
  SharedBoundsGenerated.request_retained _ _ _ actual

@[simp] theorem actual_owner (source : State) (request : Request) :
    returnedOwner (actualReceipt source request) = afterCall source request := rfl

theorem step_iff (source target : State) (receipt : Receipt) :
    execution.calls.step source receipt target ↔ calls.step source receipt.val target := by
  simp only [Execution.calls, execution, SharedBoundsFutureCore.calls]
  constructor
  · rintro ⟨actual, rfl⟩
    exact ⟨actual, rfl⟩
  · rintro ⟨actual, owner⟩
    exact ⟨actual, Subtype.ext owner⟩

theorem path_forget {source target : State} {receipts : List Receipt}
    (path : execution.calls.Path receipts source target) :
    calls.Path (receipts.map Subtype.val) source target := by
  induction path with
  | nil source => exact .nil source
  | cons actual _ ih => exact .cons ((step_iff _ _ _).mp actual) ih

theorem path_refine {source target : State} {events : List Event}
    (path : calls.Path events source target) :
    ∃ receipts : List Receipt, receipts.map Subtype.val = events ∧
      execution.calls.Path receipts source target := by
  induction path with
  | nil source => exact ⟨[], rfl, .nil source⟩
  | @cons event source middle target events actual _ ih =>
      obtain ⟨receipts, forget, tail⟩ := ih
      have valid : SharedBoundsGenerated.Valid event.2.owner := by
        rw [← actual.2]
        exact middle.property
      exact ⟨⟨event, valid⟩ :: receipts, by simp [forget],
        .cons ((step_iff _ _ _).mpr actual) tail⟩

theorem reach_iff (source target : State) :
    execution.calls.Reach source target ↔ calls.Reach source target := by
  constructor
  · intro reachable
    obtain ⟨receipts, path⟩ := execution.calls.reach_iff_path.mp reachable
    exact (path_forget path).reach
  · intro reachable
    obtain ⟨events, path⟩ := calls.reach_iff_path.mp reachable
    obtain ⟨receipts, _, refined⟩ := path_refine path
    exact refined.reach

private theorem present_eq (source target : State)
    (sameLeft : left target = left source) (sameRight : right target = right source) :
    present target = present source := by
  ext atom
  simp only [mem_present, atoms, sameLeft, sameRight]

private theorem present_insert_left (source target : State)
    (missing : left source = false) (added : left target = true)
    (sameRight : right target = right source) :
    present target = insert 0 (present source) := by
  ext atom
  fin_cases atom <;> simp [mem_present, atoms, missing, added, sameRight]

private theorem present_insert_right (source target : State)
    (missing : right source = false) (added : right target = true)
    (sameLeft : left target = left source) :
    present target = insert 1 (present source) := by
  ext atom
  fin_cases atom <;> simp [mem_present, atoms, missing, added, sameLeft]

private theorem actual_covered (source : State) (request : Request) :
    match effect source (actualReceipt source request) with
    | .acquire atom =>
        atom ∉ present source ∧
        present (afterCall source request) = insert atom (present source) ∧
        credits (afterCall source request) + unitCost.weight atom = credits source
    | .neutral =>
        present (afterCall source request) = present source ∧
        credits (afterCall source request) ≤ credits source
    | .refused =>
        present (afterCall source request) = present source ∧
        credits (afterCall source request) = credits source := by
  cases reason : SharedBoundsGenerated.refusalReason source.val request with
  | some refusal =>
      simp [effect, actualReceipt, SharedBoundsFutureWitnesses.actualEvent,
        SharedBoundsGenerated.complete, reason, afterCall]
  | none =>
      have admitted := (SharedBoundsGenerated.reason_none_iff source.val request).mp reason
      have positive : 0 < credits source := by
        have nonzero : credits source ≠ 0 := by
          intro zero
          apply admitted.2.2.2
          apply UScalar.eq_of_val_eq
          simpa [credits] using zero
        omega
      have balance : credits (afterCall source request) + 1 = credits source := by
        have exactCredit := SharedBoundsGenerated.credit_exact source.val request
          (SharedBoundsGenerated.complete source.val request)
          (SharedBoundsGenerated.invoke_complete source.val request)
        simp only [reason, if_true] at exactCredit
        change (SharedBoundsGenerated.complete source.val request).owner.allowance.remaining.val + 1 =
          source.val.allowance.remaining.val
        have rawPositive : 0 < source.val.allowance.remaining.val := positive
        omega
      have preserved := step_membership source (afterCall source request)
        (SharedBoundsFutureWitnesses.actualEvent source request) (actual_step source request)
      have other := SharedBoundsGenerated.other_component_unchanged source.val request
        (SharedBoundsGenerated.complete source.val request)
        (SharedBoundsGenerated.invoke_complete source.val request)
      cases side : request.side with
      | Left =>
          simp only [side] at other
          have sameRight : right (afterCall source request) = right source := by
            simpa [right, afterCall, SharedBoundsGenerated.rightMembership] using
              congrArg (fun b : Bounds => decide (BoundsExpansion.Member b (9#u32))) other
          have selectedEffect : effect source (actualReceipt source request) =
              if left source = false ∧ left (afterCall source request) = true
              then .acquire 0 else .neutral := by
            simp [effect, actualReceipt, SharedBoundsFutureWitnesses.actualEvent,
              SharedBoundsGenerated.complete, reason, side, left, afterCall]
          rw [selectedEffect]
          cases before : left source <;> cases after : left (afterCall source request)
          · simp only [Bool.false_eq_true, and_false, ↓reduceIte]
            exact ⟨present_eq source _ (after.trans before.symm) sameRight, by omega⟩
          · simp only [and_self, ↓reduceIte]
            exact ⟨by simp [mem_present, atoms, before],
              present_insert_left source _ before after sameRight, balance⟩
          · exact False.elim (by simpa [after] using preserved.1 before)
          · simp only [Bool.true_eq_false, false_and, ↓reduceIte]
            exact ⟨present_eq source _ (after.trans before.symm) sameRight, by omega⟩
      | Right =>
          simp only [side] at other
          have sameLeft : left (afterCall source request) = left source := by
            simpa [left, afterCall, SharedBoundsGenerated.leftMembership] using
              congrArg (fun b : Bounds => decide (BoundsExpansion.Member b (5#u32))) other
          have selectedEffect : effect source (actualReceipt source request) =
              if right source = false ∧ right (afterCall source request) = true
              then .acquire 1 else .neutral := by
            simp [effect, actualReceipt, SharedBoundsFutureWitnesses.actualEvent,
              SharedBoundsGenerated.complete, reason, side, right, afterCall]
          rw [selectedEffect]
          cases before : right source <;> cases after : right (afterCall source request)
          · simp only [Bool.false_eq_true, and_false, ↓reduceIte]
            exact ⟨present_eq source _ sameLeft (after.trans before.symm), by omega⟩
          · simp only [and_self, ↓reduceIte]
            exact ⟨by simp [mem_present, atoms, before],
              present_insert_right source _ before after sameLeft, balance⟩
          · exact False.elim (by simpa [after] using preserved.2 before)
          · simp only [Bool.true_eq_false, false_and, ↓reduceIte]
            exact ⟨present_eq source _ sameLeft (after.trans before.symm), by omega⟩

theorem covered : execution.Covered unitCost := by
  intro source receipt actual
  have exactReceipt := receipt_exact source receipt actual
  have policy := actual_covered source receipt.val.1
  rw [← actual_owner, ← exactReceipt] at policy
  cases selectedEffect : effect source receipt <;>
    simpa only [execution, selectedEffect] using policy

end Minerva.Verification.Issy.SharedBoundsWeightedExecution


/-- info: 'Minerva.Verification.Issy.SharedBoundsWeightedExecution.mem_present' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsWeightedExecution.mem_present

/-- info: 'Minerva.Verification.Issy.SharedBoundsWeightedExecution.actual_return' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsWeightedExecution.actual_return

/-- info: 'Minerva.Verification.Issy.SharedBoundsWeightedExecution.receipt_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsWeightedExecution.receipt_exact

/-- info: 'Minerva.Verification.Issy.SharedBoundsWeightedExecution.request_retained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsWeightedExecution.request_retained

/-- info: 'Minerva.Verification.Issy.SharedBoundsWeightedExecution.actual_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsWeightedExecution.actual_owner

/-- info: 'Minerva.Verification.Issy.SharedBoundsWeightedExecution.step_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsWeightedExecution.step_iff

/-- info: 'Minerva.Verification.Issy.SharedBoundsWeightedExecution.path_forget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsWeightedExecution.path_forget

/-- info: 'Minerva.Verification.Issy.SharedBoundsWeightedExecution.path_refine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsWeightedExecution.path_refine

/-- info: 'Minerva.Verification.Issy.SharedBoundsWeightedExecution.reach_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsWeightedExecution.reach_iff

/-- info: 'Minerva.Verification.Issy.SharedBoundsWeightedExecution.covered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsWeightedExecution.covered
