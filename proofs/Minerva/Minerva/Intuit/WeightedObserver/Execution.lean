import Minerva.Intuit.WeightedObserver.Frame
import MinervaOrder.IntuitionisticSpine

/-! Complete returns determine successor custody. The state carrier may already
be an invariant subtype; this module does not establish native correspondence. -/

namespace Minerva.Intuit.WeightedObserver

universe u v r

inductive Effect (Atom : Type u)
  | acquire (atom : Atom)
  | neutral
  | refused

/-- `Return` retains the caller's complete record, including request and payload. -/
structure Execution (Atom : Type u) (State : Type v) (Return : Type r) where
  present : State → Finset Atom
  credit : State → Nat
  returns : State → Return → Prop
  returnedOwner : Return → State
  effect : State → Return → Effect Atom

namespace Execution

variable {Atom : Type u} [Fintype Atom] [DecidableEq Atom]
variable {State : Type v} {Return : Type r}
variable (e : Execution Atom State Return) (w : Cost Atom)

def calls : MinervaOrder.Spine.LTS State Return where
  step source receipt target := e.returns source receipt ∧ target = e.returnedOwner receipt

/-- This policy excludes bundles, refill, removal, and cheaper acquisitions. -/
def Covered : Prop := ∀ source receipt, e.returns source receipt →
  match e.effect source receipt with
  | .acquire atom =>
      atom ∉ e.present source ∧
      e.present (e.returnedOwner receipt) = insert atom (e.present source) ∧
      e.credit (e.returnedOwner receipt) + w.weight atom = e.credit source
  | .neutral =>
      e.present (e.returnedOwner receipt) = e.present source ∧
      e.credit (e.returnedOwner receipt) ≤ e.credit source
  | .refused =>
      e.present (e.returnedOwner receipt) = e.present source ∧
      e.credit (e.returnedOwner receipt) = e.credit source

/-- Realization is required at every representative, including returned states. -/
def Uniform : Prop := ∀ source atom, atom ∉ e.present source →
  w.weight atom ≤ e.credit source → ∃ receipt,
    e.returns source receipt ∧ e.effect source receipt = .acquire atom

/-- A sufficient implementation policy, stronger than classified descent. -/
def UnitDrain : Prop := ∀ source, 0 < e.credit source → ∃ receipt,
  e.returns source receipt ∧ e.effect source receipt = .neutral ∧
  e.present (e.returnedOwner receipt) = e.present source ∧
  e.credit (e.returnedOwner receipt) + 1 = e.credit source

def Accounting (source target : State) : Prop :=
  e.present source ⊆ e.present target ∧
  w.sum (e.present target \ e.present source) + e.credit target ≤ e.credit source

theorem step_accounting (covered : e.Covered w) {source target : State}
    {receipt : Return} (actual : e.calls.step source receipt target) :
    e.Accounting w source target := by
  rcases actual with ⟨returned, rfl⟩
  have policy := covered source receipt returned
  cases effect : e.effect source receipt with
  | acquire atom =>
      rw [effect] at policy
      rcases policy with ⟨missing, present, credit⟩
      constructor
      · rw [present]
        exact Finset.subset_insert _ _
      · rw [present, Finset.insert_sdiff_cancel missing]
        simpa [Cost.sum, Nat.add_comm] using le_of_eq credit
  | neutral =>
      rw [effect] at policy
      simpa [Accounting, policy.1, Cost.sum] using policy.2
  | refused =>
      rw [effect] at policy
      simp [Accounting, policy.1, policy.2, Cost.sum]

omit [Fintype Atom] in
theorem accounting_trans {source middle target : State}
    (first : e.Accounting w source middle) (second : e.Accounting w middle target) :
    e.Accounting w source target := by
  refine ⟨first.1.trans second.1, ?_⟩
  rw [w.sum_sdiff_add first.1 second.1]
  have firstBudget := first.2
  have secondBudget := second.2
  omega

theorem path_accounting (covered : e.Covered w) {source target : State}
    {receipts : List Return} (path : e.calls.Path receipts source target) :
    e.Accounting w source target := by
  induction path with
  | nil source => simp [Accounting, Cost.sum]
  | cons actual _ ih => exact e.accounting_trans w (e.step_accounting w covered actual) ih

theorem reach_accounting (covered : e.Covered w) {source target : State}
    (reachable : e.calls.Reach source target) : e.Accounting w source target := by
  obtain ⟨receipts, path⟩ := e.calls.reach_iff_path.mp reachable
  exact e.path_accounting w covered path

abbrev World := MinervaOrder.Intuitionistic.SpineFrame.World e.calls

def classifier (covered : e.Covered w) : e.World →o WeightedObserver.World w where
  toFun source := w.classify (e.present source.state) (e.credit source.state)
  monotone' _ _ reachable :=
    let accounting := e.reach_accounting w covered reachable
    w.classify_mono accounting.1 accounting.2

def model (covered : e.Covered w) : MinervaOrder.Intuitionistic.Model e.World Atom :=
  MinervaOrder.Intuitionistic.SpineFrame.model e.calls (fun atom source => atom ∈ e.present source)
    (fun _ _ _ reachable member => (e.reach_accounting w covered reachable).1 member)

theorem atom_iff (covered : e.Covered w) (source : State) (atom : Atom) :
    (e.model w covered).Forces ⟨source⟩ (.atom atom) ↔ atom ∈ e.present source := Iff.rfl

end Execution
end Minerva.Intuit.WeightedObserver

/-- info: 'Minerva.Intuit.WeightedObserver.Execution.step_accounting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Execution.step_accounting
/-- info: 'Minerva.Intuit.WeightedObserver.Execution.accounting_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Execution.accounting_trans
/-- info: 'Minerva.Intuit.WeightedObserver.Execution.path_accounting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Execution.path_accounting
/-- info: 'Minerva.Intuit.WeightedObserver.Execution.reach_accounting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Execution.reach_accounting
/-- info: 'Minerva.Intuit.WeightedObserver.Execution.atom_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Execution.atom_iff
