import Minerva.Intuit.WeightedObserver.Principal.Frame
import Minerva.Intuit.WeightedObserver.GlobalMenu

/-! Principal-menu paths preserve the actual potential residue. Rooted lifting
acquires first, then drains the actual returned owner by the minimum demand. -/

namespace Minerva.Intuit.WeightedObserver.Menu

def Principal (menu : Menu) (nonempty : menu.demands.Nonempty) : Prop :=
  ∀ demand ∈ menu.demands, menu.minimum nonempty ∣ demand

end Minerva.Intuit.WeightedObserver.Menu

namespace Minerva.Intuit.WeightedObserver.Principal.Execution

universe u v r

variable {Atom : Type u} [Fintype Atom] [DecidableEq Atom]
variable {State : Type v} {Return : Type r}
variable (e : WeightedObserver.Execution Atom State Return) (w : Cost Atom) (menu : Menu)
variable (nonempty : menu.demands.Nonempty)

omit [Fintype Atom] in
theorem step_potential (policy : e.GlobalMenu w menu) (principal : menu.Principal nonempty)
    {source target : State} {receipt : Return} (actual : e.calls.step source receipt target) :
    ∃ amount, potential w (e.present target) (e.credit target) +
      menu.minimum nonempty * amount = potential w (e.present source) (e.credit source) := by
  rcases actual with ⟨returned, rfl⟩
  have covered := policy.covered source receipt returned
  cases effect : e.effect source receipt with
  | acquire atom =>
      rw [effect] at covered
      rcases covered with ⟨missing, present, credit⟩
      refine ⟨0, ?_⟩
      simp only [Nat.mul_zero, Nat.add_zero, potential, present, w.sum_insert missing]
      omega
  | neutral =>
      rw [effect] at covered
      obtain ⟨demand, member, credit⟩ := policy.spending source receipt returned effect
      obtain ⟨amount, charge⟩ := principal demand member
      refine ⟨amount, ?_⟩
      simp only [potential, covered.1]
      omega
  | refused =>
      rw [effect] at covered
      exact ⟨0, by simp only [Nat.mul_zero, Nat.add_zero, potential, covered.1, covered.2]⟩

omit [Fintype Atom] in
theorem path_potential (policy : e.GlobalMenu w menu) (principal : menu.Principal nonempty)
    {source target : State} {receipts : List Return} (path : e.calls.Path receipts source target) :
    ∃ amount, potential w (e.present target) (e.credit target) +
      menu.minimum nonempty * amount = potential w (e.present source) (e.credit source) := by
  induction path with
  | nil source => exact ⟨0, by simp⟩
  | cons actual tail ih =>
      obtain ⟨first, spent⟩ := step_potential e w menu nonempty policy principal actual
      obtain ⟨rest, remaining⟩ := ih
      refine ⟨first + rest, ?_⟩
      rw [Nat.mul_add]
      omega

omit [Fintype Atom] in
theorem path_coordinates (policy : e.GlobalMenu w menu) (principal : menu.Principal nonempty)
    {source target : State} {receipts : List Return} (path : e.calls.Path receipts source target) :
    potential w (e.present source) (e.credit source) % menu.minimum nonempty =
      potential w (e.present target) (e.credit target) % menu.minimum nonempty ∧
    potential w (e.present target) (e.credit target) / menu.minimum nonempty ≤
      potential w (e.present source) (e.credit source) / menu.minimum nonempty := by
  obtain ⟨amount, spent⟩ := path_potential e w menu nonempty policy principal path
  rw [← spent, Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ (menu.minimum_positive nonempty)]
  exact ⟨rfl, Nat.le_add_right _ _⟩

def classifier (policy : e.GlobalMenu w menu) (principal : menu.Principal nonempty) :
    e.World →o Principal.World w (menu.minimum nonempty) where
  toFun source := classify w (menu.minimum nonempty) (menu.minimum_positive nonempty)
    (e.present source.state) (e.credit source.state)
  monotone' _ _ reachable := by
    obtain ⟨receipts, path⟩ := e.calls.reach_iff_path.mp reachable
    have coordinates := path_coordinates e w menu nonempty policy principal path
    exact classify_mono w _ (menu.minimum_positive nonempty)
      (e.path_accounting w policy.covered path).1 coordinates.1 coordinates.2

theorem rooted_path_lift (policy : e.GlobalMenu w menu) (uniform : e.Uniform w)
    (source : State) (target : Principal.World w (menu.minimum nonempty))
    (future : classify w (menu.minimum nonempty) (menu.minimum_positive nonempty)
      (e.present source) (e.credit source) ≤ target) :
    ∃ next receipts, e.calls.Path receipts source next ∧
      classify w (menu.minimum nonempty) (menu.minimum_positive nonempty)
        (e.present next) (e.credit next) = target := by
  let d := menu.minimum nonempty
  let E := potential w (e.present source) (e.credit source)
  let rho := E % d
  let q := E / d
  have positive : 0 < d := menu.minimum_positive nonempty
  have residue : rho < d := Nat.mod_lt E positive
  have decomposition : E = rho + d * q := (Nat.mod_add_div E d).symm
  have nested : e.present source ⊆ target.present := future.2.1
  have below : target.threshold ≤ q := future.2.2.trans
    (classify_threshold_le w d positive (e.present source) (e.credit source))
  have same : target.sector = sectorOf w d rho := future.1.symm
  have legal : boundary w d rho target.present ≤ target.threshold := by
    have lower := table_legal w d positive target.member
    rw [same, boundary_sector w d positive residue] at lower
    exact lower
  have affordable : w.sum target.present ≤ rho + d * target.threshold :=
    (boundary_le_iff w d positive rho target.threshold target.present).mp legal
  have cost : w.sum target.present = w.sum (e.present source) +
      w.sum (target.present \ e.present source) := by
    simpa only [Finset.sdiff_empty] using
      w.sum_sdiff_add (Finset.empty_subset (e.present source)) nested
  have product := Nat.mul_le_mul_left d below
  have acquireAffordable : w.sum (target.present \ e.present source) ≤ e.credit source := by
    dsimp [E, potential] at decomposition
    omega
  obtain ⟨middle, first, firstPath, middlePresent, middleCredit⟩ :=
    e.acquire_set w policy.covered uniform source (target.present \ e.present source)
      (fun _ member => (Finset.mem_sdiff.mp member).2) acquireAffordable
  have mask : e.present middle = target.present := by
    rw [middlePresent, Finset.union_sdiff_of_subset nested]
  have middlePotential : potential w (e.present middle) (e.credit middle) = E := by
    dsimp [E, potential]
    rw [mask, cost]
    omega
  let goal := rho + d * target.threshold - w.sum target.present
  have goalPotential : goal + w.sum target.present = rho + d * target.threshold :=
    Nat.sub_add_cancel affordable
  have splitProduct : d * target.threshold + d * (q - target.threshold) = d * q := by
    rw [← Nat.mul_add, Nat.add_sub_of_le below]
  have credit : e.credit middle = goal + d * (q - target.threshold) := by
    dsimp [potential] at middlePotential
    rw [mask] at middlePotential
    omega
  obtain ⟨next, second, secondPath, nextMask, nextCredit⟩ :=
    e.drain_menu_multiple w menu policy (menu.minimum_mem nonempty)
      (q - target.threshold) middle goal credit
  have nextPresent : e.present next = target.present := nextMask.trans mask
  have nextPotential : potential w (e.present next) (e.credit next) =
      rho + d * target.threshold := by
    simpa only [potential, nextPresent, nextCredit] using goalPotential
  have member : target.threshold ∈ table w d (sectorOf w d rho) target.present := by
    rw [← same]
    exact target.member
  refine ⟨next, first ++ second, firstPath.append secondPath, ?_⟩
  rw [nextPresent]
  have classified := classify_eq w d positive residue (by simpa only [nextPresent] using nextPotential) member
  simpa only [← same] using classified

theorem classifier_uplift (policy : e.GlobalMenu w menu) (principal : menu.Principal nonempty)
    (uniform : e.Uniform w) :
    MinervaOrder.ResidualReindexing.UpLift (classifier e w menu nonempty policy principal) := by
  intro source target future
  obtain ⟨next, receipts, path, image⟩ :=
    rooted_path_lift e w menu nonempty policy uniform source.state target future
  exact ⟨⟨next⟩, path.reach, image⟩

theorem model_pullback (policy : e.GlobalMenu w menu) (principal : menu.Principal nonempty) :
    e.model w policy.covered = (Principal.model w (menu.minimum nonempty)).pullback
      (classifier e w menu nonempty policy principal) := by
  unfold WeightedObserver.Execution.model MinervaOrder.Intuitionistic.SpineFrame.model
    MinervaOrder.Intuitionistic.Model.pullback
  apply congrArg MinervaOrder.Intuitionistic.Model.mk
  funext atom
  apply SetLike.ext
  intro source
  rfl

theorem forces_exact (policy : e.GlobalMenu w menu) (principal : menu.Principal nonempty)
    (uniform : e.Uniform w) (source : e.World) (formula : MinervaOrder.Intuitionistic.Formula Atom) :
    (e.model w policy.covered).Forces source formula ↔
      (Principal.model w (menu.minimum nonempty)).Forces
        (classifier e w menu nonempty policy principal source) formula := by
  rw [model_pullback e w menu nonempty policy principal]
  exact MinervaOrder.Intuitionistic.Model.forces_pullback_iff
    (Principal.model w (menu.minimum nonempty)) (classifier e w menu nonempty policy principal)
    (classifier_uplift e w menu nonempty policy principal uniform) formula source

theorem classifier_surjective (policy : e.GlobalMenu w menu) (principal : menu.Principal nonempty)
    (readback : e.ReadbackComplete) :
    Function.Surjective (classifier e w menu nonempty policy principal) := by
  intro target
  obtain ⟨source, present, credit⟩ := readback target.present
    (representative_credit w (menu.minimum nonempty) target)
  refine ⟨⟨source⟩, ?_⟩
  change classify w (menu.minimum nonempty) (menu.minimum_positive nonempty)
    (e.present source) (e.credit source) = target
  rw [present, credit]
  exact classify_representative w _ (menu.minimum_positive nonempty) target

end Minerva.Intuit.WeightedObserver.Principal.Execution

/--
info: 'Minerva.Intuit.WeightedObserver.Principal.Execution.step_potential' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Principal.Execution.step_potential
/--
info: 'Minerva.Intuit.WeightedObserver.Principal.Execution.path_potential' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Principal.Execution.path_potential
/--
info: 'Minerva.Intuit.WeightedObserver.Principal.Execution.path_coordinates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Principal.Execution.path_coordinates
/--
info: 'Minerva.Intuit.WeightedObserver.Principal.Execution.rooted_path_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Principal.Execution.rooted_path_lift
/--
info: 'Minerva.Intuit.WeightedObserver.Principal.Execution.classifier_uplift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Principal.Execution.classifier_uplift
/--
info: 'Minerva.Intuit.WeightedObserver.Principal.Execution.model_pullback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Principal.Execution.model_pullback
/--
info: 'Minerva.Intuit.WeightedObserver.Principal.Execution.forces_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Principal.Execution.forces_exact
/--
info: 'Minerva.Intuit.WeightedObserver.Principal.Execution.classifier_surjective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Principal.Execution.classifier_surjective
