import Minerva.Intuit.WeightedObserver.Execution
import MinervaOrder.IntuitionisticTransport

/-! Rooted lifting follows actual complete returns. Classified predecessor
coverage is weaker than reaching every exact raw balance. -/

namespace Minerva.Intuit.WeightedObserver.Execution

universe u v r

variable {Atom : Type u} [Fintype Atom] [DecidableEq Atom]
variable {State : Type v} {Return : Type r}
variable (e : Execution Atom State Return) (w : Cost Atom)

/-- The predecessor is the previous distinct critical sum, not one less credit. -/
def PredecessorCoverage : Prop := ∀ source,
  0 < w.floor (e.present source) (e.credit source) → ∃ target receipts,
    e.calls.Path receipts source target ∧ e.present target = e.present source ∧
    w.floor (e.present target) (e.credit target) =
      w.floor (e.present source) (w.floor (e.present source) (e.credit source) - 1)

omit [Fintype Atom] [DecidableEq Atom] in
theorem drain_budget (unit : e.UnitDrain) (source : State) (goal : Nat)
    (below : goal ≤ e.credit source) :
    ∃ target receipts, e.calls.Path receipts source target ∧
      e.present target = e.present source ∧ e.credit target = goal := by
  have descend : ∀ amount, ∀ source : State, ∀ goal,
      e.credit source = goal + amount → ∃ target receipts,
        e.calls.Path receipts source target ∧
        e.present target = e.present source ∧ e.credit target = goal := by
    intro amount
    induction amount with
    | zero =>
        intro source goal credit
        exact ⟨source, [], .nil source, rfl, by simpa using credit⟩
    | succ amount ih =>
        intro source goal credit
        obtain ⟨receipt, returned, _, sameMask, nextCredit⟩ := unit source (by omega)
        obtain ⟨target, receipts, path, targetMask, targetCredit⟩ :=
          ih (e.returnedOwner receipt) goal (by omega)
        exact ⟨target, receipt :: receipts, .cons ⟨returned, rfl⟩ path,
          targetMask.trans sameMask, targetCredit⟩
  exact descend (e.credit source - goal) source goal (by omega)

theorem predecessor_of_unitDrain (unit : e.UnitDrain) : e.PredecessorCoverage w := by
  intro source positive
  let threshold := w.floor (e.present source)
    (w.floor (e.present source) (e.credit source) - 1)
  have below : threshold ≤ e.credit source := by
    have first := w.floor_le (e.present source) (w.floor (e.present source) (e.credit source) - 1)
    have second := w.floor_le (e.present source) (e.credit source)
    dsimp [threshold]
    omega
  obtain ⟨target, receipts, path, sameMask, credit⟩ := e.drain_budget unit source threshold below
  refine ⟨target, receipts, path, sameMask, ?_⟩
  rw [sameMask, credit]
  exact w.floor_eq_of_mem (w.floor_mem _ _)

omit [Fintype Atom] in
theorem acquire_set (covered : e.Covered w) (uniform : e.Uniform w)
    (source : State) (wanted : Finset Atom)
    (missing : ∀ atom ∈ wanted, atom ∉ e.present source)
    (affordable : w.sum wanted ≤ e.credit source) :
    ∃ target receipts, e.calls.Path receipts source target ∧
      e.present target = e.present source ∪ wanted ∧
      e.credit target + w.sum wanted = e.credit source := by
  induction wanted using Finset.induction_on generalizing source with
  | empty => exact ⟨source, [], .nil source, by simp, by simp [Cost.sum]⟩
  | @insert atom wanted absent ih =>
      have atomMissing := missing atom (Finset.mem_insert_self _ _)
      have cost : w.weight atom + w.sum wanted ≤ e.credit source := by
        simpa [w.sum_insert absent] using affordable
      obtain ⟨receipt, returned, effect⟩ := uniform source atom atomMissing (by omega)
      have policy := covered source receipt returned
      rw [effect] at policy
      rcases policy with ⟨_, present, credit⟩
      have remainingMissing : ∀ other ∈ wanted, other ∉ e.present (e.returnedOwner receipt) := by
        intro other member
        rw [present]
        simp only [Finset.mem_insert, not_or]
        exact ⟨fun equal => absent (equal ▸ member), missing other (Finset.mem_insert_of_mem member)⟩
      obtain ⟨target, receipts, path, targetPresent, targetCredit⟩ :=
        ih (e.returnedOwner receipt) remainingMissing (by omega)
      refine ⟨target, receipt :: receipts, .cons ⟨returned, rfl⟩ path, ?_, ?_⟩
      · rw [targetPresent, present]
        ext other
        simp only [Finset.mem_union, Finset.mem_insert]
        tauto
      · rw [w.sum_insert absent]
        omega

theorem drain_class (predecessor : e.PredecessorCoverage w) (source : State)
    (threshold : Nat) (critical : threshold ∈ w.critical (e.present source))
    (below : threshold ≤ w.floor (e.present source) (e.credit source)) :
    ∃ target receipts, e.calls.Path receipts source target ∧
      e.present target = e.present source ∧
      w.floor (e.present target) (e.credit target) = threshold := by
  have descend : ∀ level, ∀ source : State,
      w.floor (e.present source) (e.credit source) = level →
      ∀ threshold, threshold ∈ w.critical (e.present source) → threshold ≤ level →
      ∃ target receipts, e.calls.Path receipts source target ∧
        e.present target = e.present source ∧
        w.floor (e.present target) (e.credit target) = threshold := by
    intro level
    induction level using Nat.strong_induction_on with
    | h level ih =>
        intro source levelEq threshold critical below
        by_cases same : threshold = level
        · exact ⟨source, [], .nil source, rfl, levelEq.trans same.symm⟩
        · have positive : 0 < w.floor (e.present source) (e.credit source) := by omega
          obtain ⟨middle, first, firstPath, sameMask, middleFloor⟩ := predecessor source positive
          have lower : w.floor (e.present middle) (e.credit middle) < level := by
            rw [middleFloor, levelEq]
            have bounded := w.floor_le (e.present source) (level - 1)
            omega
          have targetBelow : threshold ≤ w.floor (e.present middle) (e.credit middle) := by
            rw [middleFloor, levelEq]
            exact (w.floor_critical_iff critical).mpr (by omega)
          obtain ⟨target, second, secondPath, targetMask, targetFloor⟩ :=
            ih _ lower middle rfl threshold (sameMask ▸ critical) targetBelow
          exact ⟨target, first ++ second, firstPath.append secondPath,
            targetMask.trans sameMask, targetFloor⟩
  exact descend _ source rfl threshold critical below

theorem rooted_path_lift (covered : e.Covered w) (uniform : e.Uniform w)
    (predecessor : e.PredecessorCoverage w) (source : State)
    (target : WeightedObserver.World w)
    (future : w.classify (e.present source) (e.credit source) ≤ target) :
    ∃ next receipts, e.calls.Path receipts source next ∧
      w.classify (e.present next) (e.credit next) = target := by
  have preserve : e.present source ⊆ target.present := future.1
  have budget := future.2
  have raw : w.sum (target.present \ e.present source) + target.threshold ≤ e.credit source :=
    budget.trans (w.floor_le _ _)
  obtain ⟨middle, first, firstPath, middlePresent, middleCredit⟩ :=
    e.acquire_set w covered uniform source (target.present \ e.present source)
      (fun _ member => (Finset.mem_sdiff.mp member).2) (by omega)
  have mask : e.present middle = target.present := by
    rw [middlePresent, Finset.union_sdiff_of_subset preserve]
  have thresholdBelow : target.threshold ≤ w.floor (e.present middle) (e.credit middle) := by
    rw [mask]
    exact (w.floor_critical_iff target.critical).mpr (by omega)
  obtain ⟨next, second, secondPath, nextMask, nextThreshold⟩ :=
    e.drain_class w predecessor middle target.threshold (mask ▸ target.critical) thresholdBelow
  refine ⟨next, first ++ second, firstPath.append secondPath, ?_⟩
  apply WeightedObserver.World.ext
  · exact nextMask.trans mask
  · exact nextThreshold

theorem classifier_uplift (covered : e.Covered w) (uniform : e.Uniform w)
    (predecessor : e.PredecessorCoverage w) :
    MinervaOrder.ResidualReindexing.UpLift (e.classifier w covered) := by
  intro source target future
  obtain ⟨next, receipts, path, image⟩ :=
    e.rooted_path_lift w covered uniform predecessor source.state target future
  exact ⟨⟨next⟩, path.reach, image⟩

theorem model_pullback (covered : e.Covered w) :
    e.model w covered = (WeightedObserver.model w).pullback (e.classifier w covered) := by
  unfold model MinervaOrder.Intuitionistic.SpineFrame.model
    MinervaOrder.Intuitionistic.Model.pullback
  apply congrArg MinervaOrder.Intuitionistic.Model.mk
  funext atom
  apply SetLike.ext
  intro source
  rfl

theorem forces_exact (covered : e.Covered w) (uniform : e.Uniform w)
    (predecessor : e.PredecessorCoverage w) (source : e.World)
    (formula : MinervaOrder.Intuitionistic.Formula Atom) :
    (e.model w covered).Forces source formula ↔
      (WeightedObserver.model w).Forces (e.classifier w covered source) formula := by
  rw [e.model_pullback w covered]
  exact MinervaOrder.Intuitionistic.Model.forces_pullback_iff
    (WeightedObserver.model w) (e.classifier w covered)
    (e.classifier_uplift w covered uniform predecessor) formula source

end Minerva.Intuit.WeightedObserver.Execution

/-- info: 'Minerva.Intuit.WeightedObserver.Execution.drain_budget' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Execution.drain_budget
/-- info: 'Minerva.Intuit.WeightedObserver.Execution.predecessor_of_unitDrain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Execution.predecessor_of_unitDrain
/-- info: 'Minerva.Intuit.WeightedObserver.Execution.acquire_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Execution.acquire_set
/-- info: 'Minerva.Intuit.WeightedObserver.Execution.drain_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Execution.drain_class
/-- info: 'Minerva.Intuit.WeightedObserver.Execution.rooted_path_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Execution.rooted_path_lift
/-- info: 'Minerva.Intuit.WeightedObserver.Execution.classifier_uplift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Execution.classifier_uplift
/-- info: 'Minerva.Intuit.WeightedObserver.Execution.model_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Execution.model_pullback
/-- info: 'Minerva.Intuit.WeightedObserver.Execution.forces_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Execution.forces_exact
