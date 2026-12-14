import Minerva.Intuit.WeightedObserver.Realization

/-! A pure complete-return execution for independent weighted acquisitions.
Requests and effects remain in each receipt. This mathematical model supplies
its own return equations; it makes no claim about native execution or custody. -/

namespace Minerva.Intuit.WeightedObserver.Canonical

universe u

structure State (Atom : Type u) where
  present : Finset Atom
  credit : Nat

inductive Request (Atom : Type u)
  | acquire (atom : Atom)
  | unitNeutral
  | refuse

structure Receipt (Atom : Type u) where
  request : Request Atom
  effect : Effect Atom
  returnedOwner : State Atom

variable {Atom : Type u} [DecidableEq Atom]

/-- Every request returns its actual request, effect, and resulting state. -/
def invoke (w : Cost Atom) (source : State Atom) (request : Request Atom) : Receipt Atom :=
  match request with
  | .acquire atom =>
      if atom ∉ source.present ∧ w.weight atom ≤ source.credit then
        ⟨request, .acquire atom, ⟨insert atom source.present, source.credit - w.weight atom⟩⟩
      else
        ⟨request, .refused, source⟩
  | .unitNeutral =>
      if 0 < source.credit then
        ⟨request, .neutral, ⟨source.present, source.credit - 1⟩⟩
      else
        ⟨request, .refused, source⟩
  | .refuse => ⟨request, .refused, source⟩

def execution (w : Cost Atom) : Execution Atom (State Atom) (Receipt Atom) where
  present := State.present
  credit := State.credit
  returns source receipt := receipt = invoke w source receipt.request
  returnedOwner := Receipt.returnedOwner
  effect _ := Receipt.effect

theorem invoke_request (w : Cost Atom) (source : State Atom) (request : Request Atom) :
    (invoke w source request).request = request := by
  cases request with
  | acquire atom => simp only [invoke]; split <;> rfl
  | unitNeutral => simp only [invoke]; split <;> rfl
  | refuse => rfl

theorem returns_invoke (w : Cost Atom) (source : State Atom) (request : Request Atom) :
    (execution w).returns source (invoke w source request) := by
  change invoke w source request = invoke w source (invoke w source request).request
  rw [invoke_request]

theorem return_for_request (w : Cost Atom) (source : State Atom) (request : Request Atom)
    (receipt : Receipt Atom) (actual : (execution w).returns source receipt)
    (retained : receipt.request = request) : receipt = invoke w source request := by
  change receipt = invoke w source receipt.request at actual
  simpa only [retained] using actual

theorem deterministic (w : Cost Atom) (source : State Atom) (request : Request Atom)
    (first second : Receipt Atom) (firstActual : (execution w).returns source first)
    (secondActual : (execution w).returns source second)
    (firstRequest : first.request = request) (secondRequest : second.request = request) :
    first = second := by
  exact (return_for_request w source request first firstActual firstRequest).trans
    (return_for_request w source request second secondActual secondRequest).symm

private theorem invoke_policy (w : Cost Atom) (source : State Atom) (request : Request Atom) :
    match (invoke w source request).effect with
    | .acquire atom =>
        atom ∉ source.present ∧
        (invoke w source request).returnedOwner.present = insert atom source.present ∧
        (invoke w source request).returnedOwner.credit + w.weight atom = source.credit
    | .neutral =>
        (invoke w source request).returnedOwner.present = source.present ∧
        (invoke w source request).returnedOwner.credit ≤ source.credit
    | .refused =>
        (invoke w source request).returnedOwner.present = source.present ∧
        (invoke w source request).returnedOwner.credit = source.credit := by
  cases request with
  | acquire atom =>
      by_cases enabled : atom ∉ source.present ∧ w.weight atom ≤ source.credit
      · simp [invoke, enabled]
      · simp [invoke, enabled]
  | unitNeutral =>
      by_cases positive : 0 < source.credit
      · simp [invoke, positive]
      · simp [invoke, positive]
  | refuse => simp [invoke]

theorem covered (w : Cost Atom) : (execution w).Covered w := by
  intro source receipt actual
  change receipt = invoke w source receipt.request at actual
  generalize retained : receipt.request = request at actual
  change match receipt.effect with
    | .acquire atom =>
        atom ∉ source.present ∧
        receipt.returnedOwner.present = insert atom source.present ∧
        receipt.returnedOwner.credit + w.weight atom = source.credit
    | .neutral =>
        receipt.returnedOwner.present = source.present ∧
        receipt.returnedOwner.credit ≤ source.credit
    | .refused =>
        receipt.returnedOwner.present = source.present ∧
        receipt.returnedOwner.credit = source.credit
  rw [actual]
  exact invoke_policy w source request

theorem uniform (w : Cost Atom) : (execution w).Uniform w := by
  intro source atom missing affordable
  change atom ∉ source.present at missing
  change w.weight atom ≤ source.credit at affordable
  refine ⟨invoke w source (.acquire atom), returns_invoke w source _, ?_⟩
  simp [execution, invoke, missing, affordable]

theorem unitDrain (w : Cost Atom) : (execution w).UnitDrain := by
  intro source positive
  change 0 < source.credit at positive
  refine ⟨invoke w source .unitNeutral, returns_invoke w source _, ?_, ?_, ?_⟩
  · simp [execution, invoke, positive]
  · simp [execution, invoke, positive]
  · simpa [execution, invoke, positive] using Nat.sub_add_cancel (show 1 ≤ source.credit by omega)

variable [Fintype Atom]

theorem predecessor (w : Cost Atom) : (execution w).PredecessorCoverage w :=
  (execution w).predecessor_of_unitDrain w (unitDrain w)

theorem forces_exact (w : Cost Atom) (source : State Atom)
    (formula : MinervaOrder.Intuitionistic.Formula Atom) :
    ((execution w).model w (covered w)).Forces ⟨source⟩ formula ↔
      (WeightedObserver.model w).Forces (w.classify source.present source.credit) formula :=
  (execution w).forces_exact w (covered w) (uniform w) (predecessor w) ⟨source⟩ formula

end Minerva.Intuit.WeightedObserver.Canonical

/-- info: 'Minerva.Intuit.WeightedObserver.Canonical.invoke_request' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Canonical.invoke_request

/-- info: 'Minerva.Intuit.WeightedObserver.Canonical.returns_invoke' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Canonical.returns_invoke

/-- info: 'Minerva.Intuit.WeightedObserver.Canonical.return_for_request' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Canonical.return_for_request

/-- info: 'Minerva.Intuit.WeightedObserver.Canonical.deterministic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Canonical.deterministic

/-- info: 'Minerva.Intuit.WeightedObserver.Canonical.covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Canonical.covered

/-- info: 'Minerva.Intuit.WeightedObserver.Canonical.uniform' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Canonical.uniform

/-- info: 'Minerva.Intuit.WeightedObserver.Canonical.unitDrain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Canonical.unitDrain

/-- info: 'Minerva.Intuit.WeightedObserver.Canonical.predecessor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Canonical.predecessor

/-- info: 'Minerva.Intuit.WeightedObserver.Canonical.forces_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Canonical.forces_exact
