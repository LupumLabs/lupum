import Minerva.Experiments.WeightedFrames.SubsetGap

/-!
# The residual observation on three weighted atoms

The original observation `θ = ¬c ∧ ((a ∨ b) ∨ ¬(a ∧ b))` has an empty-mask cutoff
at the sum of the first two costs when that sum is below the cost of `c`. On nonempty
masks its truth agrees with `¬c`. The ordinary unary ladder uses the original forcing
order and bottom. A listed demand no larger than the cost of `c` suffices for the
nonempty index classification.

The relative ladder used for the close-subset-sum theorem and empty-mask growth are
separate results. This module identifies the successor observations used there.
-/

namespace Minerva.Experiments.WeightedFrames.ResidualObservation

open MinervaOrder.Intuitionistic
open Minerva.Intuit.WeightedObserver
open Minerva.Intuit.WeightedObserver.NeutralSpending (BudgetAccess)

abbrev a : Fin 3 := 0
abbrev b : Fin 3 := 1
abbrev c : Fin 3 := 2

/-- The first two atoms must both be present for this formula. -/
def pair : Formula (Fin 3) := .and (.atom a) (.atom b)

/-- The fixed original-language observation. -/
def theta : Formula (Fin 3) := .and (Formula.atom c).neg (.or (.or (.atom a) (.atom b)) pair.neg)

/-- The threshold detected by the pair on the empty mask. -/
def pairCost (w : Cost (Fin 3)) : Nat := w.weight a + w.weight b

private theorem sum_pair (w : Cost (Fin 3)) :
    w.sum ({a, b} : Finset (Fin 3)) = pairCost w := by
  rw [w.sum_insert (by decide)]
  simp [Cost.sum, pairCost]

section Forcing

variable {State : Type*} {Return : Type*}
variable (e : Execution (Fin 3) State Return) (w : Cost (Fin 3)) (menu : Menu)
variable (policy : e.GlobalMenu w menu) (uniform : e.Uniform w)

private theorem neg_congr {W : Type*} [Preorder W] {Atom : Type*}
    (M : Model W Atom) (x : W) {φ ψ : Formula Atom}
    (equiv : ∀ y, M.Forces y φ ↔ M.Forces y ψ) :
    M.Forces x φ.neg ↔ M.Forces x ψ.neg :=
  ⟨fun h y le yes => h y le ((equiv y).mpr yes),
   fun h y le yes => h y le ((equiv y).mp yes)⟩

include uniform in
/-- Classical absence in the mask is separate from forcing the negated atom. -/
theorem forces_not_c_iff (s : State) :
    (e.model w policy.covered).Forces ⟨s⟩ (Formula.atom c).neg ↔
      c ∉ e.present s ∧ e.credit s < w.weight c := by
  have observation :
      (e.model w policy.covered).Forces ⟨s⟩ (Formula.atom c).neg ↔
        (e.model w policy.covered).Forces ⟨s⟩ (allOf {c}).neg := by
    apply neg_congr
    intro y
    rw [forces_allOf_iff e w policy.covered y.state]
    change c ∈ e.present y.state ↔ {c} ⊆ e.present y.state
    simp
  rw [observation, forces_neg_allOf_iff e w menu policy uniform]
  by_cases acquired : c ∈ e.present s
  · have missing : ({c} : Finset (Fin 3)) \ e.present s = ∅ :=
      Finset.sdiff_eq_empty_iff_subset.mpr (by simpa using acquired)
    simp [missing, acquired]
  · have missing : ({c} : Finset (Fin 3)) \ e.present s = {c} := by
      ext i
      simp only [Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · exact And.left
      · rintro rfl
        exact ⟨rfl, acquired⟩
    simp [missing, acquired, Cost.sum]

include uniform in
theorem forces_not_pair_iff (s : State) :
    (e.model w policy.covered).Forces ⟨s⟩ pair.neg ↔
      e.credit s < w.sum ({a, b} \ e.present s) := by
  have observation :
      (e.model w policy.covered).Forces ⟨s⟩ pair.neg ↔
        (e.model w policy.covered).Forces ⟨s⟩ (allOf {a, b}).neg := by
    apply neg_congr
    intro y
    rw [forces_allOf_iff e w policy.covered y.state]
    change (a ∈ e.present y.state ∧ b ∈ e.present y.state) ↔ {a, b} ⊆ e.present y.state
    simp [Finset.insert_subset_iff]
  rw [observation, forces_neg_allOf_iff e w menu policy uniform]

include uniform in
/-- The upper cutoff is sharp even when the first two weights are equal. -/
theorem forces_empty_iff (s : State) (empty : e.present s = ∅)
    (pairBelow : pairCost w < w.weight c) :
    (e.model w policy.covered).Forces ⟨s⟩ theta ↔ e.credit s < pairCost w := by
  change ((e.model w policy.covered).Forces ⟨s⟩ (Formula.atom c).neg ∧
    ((a ∈ e.present s ∨ b ∈ e.present s) ∨ (e.model w policy.covered).Forces ⟨s⟩ pair.neg)) ↔ _
  rw [forces_not_c_iff e w menu policy uniform, forces_not_pair_iff e w menu policy uniform]
  simp only [empty, Finset.notMem_empty, not_false_eq_true, true_and, false_or,
    Finset.sdiff_empty, sum_pair]
  omega

/-- The positive disjunction makes the pair test immaterial on nonempty masks. -/
theorem forces_nonempty_iff (s : State) (inhabited : (e.present s).Nonempty) :
    (e.model w policy.covered).Forces ⟨s⟩ theta ↔
      (e.model w policy.covered).Forces ⟨s⟩ (Formula.atom c).neg := by
  change ((e.model w policy.covered).Forces ⟨s⟩ (Formula.atom c).neg ∧
    ((a ∈ e.present s ∨ b ∈ e.present s) ∨ (e.model w policy.covered).Forces ⟨s⟩ pair.neg)) ↔ _
  constructor
  · exact And.left
  · intro noC
    refine ⟨noC, Or.inl ?_⟩
    obtain ⟨i, present⟩ := inhabited
    have label : i = a ∨ i = b ∨ i = c := by fin_cases i <;> decide
    rcases label with rfl | rfl | rfl
    · exact Or.inl present
    · exact Or.inr present
    · exact (noC ⟨s⟩ le_rfl present).elim

include uniform in
theorem forces_nonempty_potential_iff (s : State) (inhabited : (e.present s).Nonempty) :
    (e.model w policy.covered).Forces ⟨s⟩ theta ↔
      c ∉ e.present s ∧ w.sum (e.present s) + e.credit s < w.sum (e.present s) + w.weight c := by
  rw [forces_nonempty_iff e w menu policy s inhabited, forces_not_c_iff e w menu policy uniform]
  exact and_congr_right fun _ => by omega

end Forcing

section Substitution

variable {W : Type*} [Preorder W] {Atom : Type*}

/-- The one-atom valuation induced by an original formula on the same worlds. -/
def observedModel (M : Model W Atom) (φ : Formula Atom) : Model W Unit where
  valuation _ :=
    ⟨{x | M.Forces (OrderDual.ofDual x) φ}, fun _ _ le holds => M.forces_mono φ le holds⟩

/-- Substitute the observation, keeping the original bottom and connectives. -/
def instantiate (φ : Formula Atom) : Formula Unit → Formula Atom
  | .atom _ => φ
  | .bot => .bot
  | .and left right => .and (instantiate φ left) (instantiate φ right)
  | .or left right => .or (instantiate φ left) (instantiate φ right)
  | .imp left right => .imp (instantiate φ left) (instantiate φ right)

theorem forces_instantiate_iff (M : Model W Atom) (φ : Formula Atom) (x : W) (ψ : Formula Unit) :
    (observedModel M φ).Forces x ψ ↔ M.Forces x (instantiate φ ψ) := by
  induction ψ generalizing x with
  | atom => rfl
  | bot => rfl
  | and _ _ left right => exact and_congr (left x) (right x)
  | or _ _ left right => exact or_congr (left x) (right x)
  | imp _ _ left right =>
    exact ⟨fun h y le yes => (right y).mp (h y le ((left y).mpr yes)),
      fun h y le yes => (right y).mpr (h y le ((left y).mp yes))⟩

end Substitution

section NonemptyIndex

variable {State : Type*} {Return : Type*}
variable (e : Execution (Fin 3) State Return) (w : Cost (Fin 3)) (menu : Menu)
variable (policy : e.GlobalMenu w menu) (uniform : e.Uniform w)

/-- The ordinary unary index on the nonempty masks. -/
def index (s : State) : Nat :=
  if c ∈ e.present s then 2 else if e.credit s < w.weight c then 1 else 4

theorem index_eq_one_iff (s : State) :
    index e w s = 1 ↔ c ∉ e.present s ∧ e.credit s < w.weight c := by
  by_cases acquired : c ∈ e.present s <;> by_cases short : e.credit s < w.weight c <;>
    simp [index, acquired, short]

theorem index_eq_two_iff (s : State) : index e w s = 2 ↔ c ∈ e.present s := by
  by_cases acquired : c ∈ e.present s <;> by_cases short : e.credit s < w.weight c <;>
    simp [index, acquired, short]

theorem index_eq_four_iff (s : State) :
    index e w s = 4 ↔ c ∉ e.present s ∧ w.weight c ≤ e.credit s := by
  by_cases acquired : c ∈ e.present s <;> by_cases short : e.credit s < w.weight c <;>
    simp [index, acquired, short, not_le.mpr, le_of_not_gt]

private theorem index_values (s : State) : index e w s = 1 ∨ index e w s = 2 ∨ index e w s = 4 := by
  by_cases acquired : c ∈ e.present s <;> by_cases short : e.credit s < w.weight c <;>
    simp [index, acquired, short]

include uniform in
private theorem theta_iff_index_one {s : State} (inhabited : (e.present s).Nonempty) :
    (e.model w policy.covered).Forces ⟨s⟩ theta ↔ index e w s = 1 :=
  (forces_nonempty_iff e w menu policy s inhabited).trans
    ((forces_not_c_iff e w menu policy uniform s).trans (index_eq_one_iff e w s).symm)

include policy in
private theorem drain_to_index_one {s : State} (missing : c ∉ e.present s)
    {d : Nat} (listed : d ∈ menu.demands) (cheap : d ≤ w.weight c) :
    ∃ y : e.World, (⟨s⟩ : e.World) ≤ y ∧ index e w y.state = 1 := by
  have positive : 0 < d := menu.positive d listed
  obtain ⟨target, receipts, path, mask, credit⟩ :=
    e.drain_menu_multiple w menu policy listed (e.credit s / d) s (e.credit s % d)
      (Nat.mod_add_div _ _).symm
  refine ⟨⟨target⟩, e.calls.reach_iff_path.mpr ⟨receipts, path⟩, ?_⟩
  apply (index_eq_one_iff e w target).mpr
  rw [mask, credit]
  exact ⟨missing, (Nat.mod_lt _ positive).trans_le cheap⟩

include policy uniform in
private theorem acquire_to_index_two {s : State} (missing : c ∉ e.present s)
    (affordable : w.weight c ≤ e.credit s) :
    ∃ y : e.World, (⟨s⟩ : e.World) ≤ y ∧ index e w y.state = 2 := by
  obtain ⟨target, receipts, path, mask, _⟩ :=
    e.acquire_set w policy.covered uniform s {c}
      (by
        intro i member
        obtain rfl := Finset.mem_singleton.mp member
        exact missing)
      (by simpa [Cost.sum] using affordable)
  refine ⟨⟨target⟩, e.calls.reach_iff_path.mpr ⟨receipts, path⟩, ?_⟩
  apply (index_eq_two_iff e w target).mpr
  rw [mask]
  exact Finset.mem_union_right _ (Finset.mem_singleton_self c)

/-- Forth and back for the ordinary ladder. The one-atom valuation is the actual
forcing of `theta` on the original preorder, and bottom is false at every world. -/
def nonemptyLadder {d : Nat} (listed : d ∈ menu.demands) (cheap : d ≤ w.weight c) :
    LadderIndex (observedModel (e.model w policy.covered) theta) ()
      (fun x : e.World => (e.present x.state).Nonempty) where
  index x := index e w x.state
  upward _ _ inhabited le := inhabited.mono (e.reach_accounting w policy.covered le).1
  positive x _ := by
    rcases index_values e w x.state with hit | hit | hit <;> omega
  atom x inhabited := theta_iff_index_one e w menu policy uniform inhabited
  forth x y inhabited le := by
    have nested := (e.reach_accounting w policy.covered le).1
    rcases index_values e w x.state with yes | presentC | wide
    · have source := (theta_iff_index_one e w menu policy uniform inhabited).mpr yes
      have target := (e.model w policy.covered).forces_mono theta le source
      have one := (theta_iff_index_one e w menu policy uniform (inhabited.mono nested)).mp target
      exact Or.inl (yes.trans one.symm)
    · have cPresent := (index_eq_two_iff e w x.state).mp presentC
      have two := (index_eq_two_iff e w y.state).mpr (nested cPresent)
      exact Or.inl (presentC.trans two.symm)
    · rcases index_values e w y.state with hit | hit | hit <;> unfold BudgetAccess <;> omega
  back x m _ positive access := by
    rcases access with same | lower
    · exact ⟨x, le_rfl, same⟩
    · have wide : index e w x.state = 4 := by
        rcases index_values e w x.state with hit | hit | hit <;> omega
      obtain ⟨missing, affordable⟩ := (index_eq_four_iff e w x.state).mp wide
      have choices : m = 1 ∨ m = 2 := by omega
      rcases choices with rfl | rfl
      · exact drain_to_index_one e w menu policy missing listed cheap
      · exact acquire_to_index_two e w menu policy uniform missing affordable

include uniform in
/-- The index decides the ordinary unary formulas, interpreted in the original model. -/
theorem ordinary_ladder_truth {d : Nat} (listed : d ∈ menu.demands) (cheap : d ≤ w.weight c)
    (s : State) (inhabited : (e.present s).Nonempty) (n : Nat) :
    ((e.model w policy.covered).Forces ⟨s⟩ (instantiate theta (rnAt () (n + 1)).1) ↔
      index e w s ≤ n ∨ index e w s = n + 2) ∧
    ((e.model w policy.covered).Forces ⟨s⟩ (instantiate theta (rnAt () (n + 1)).2) ↔
      index e w s ≤ n + 1) := by
  let ladder := nonemptyLadder e w menu policy uniform listed cheap
  constructor
  · exact (forces_instantiate_iff _ _ _ _).symm.trans ((ladder.truth n).1 ⟨s⟩ inhabited)
  · exact (forces_instantiate_iff _ _ _ _).symm.trans ((ladder.truth n).2 ⟨s⟩ inhabited)

end NonemptyIndex

section EmptySuccessors

variable {State : Type*} {Return : Type*}
variable (e : Execution (Fin 3) State Return) (w : Cost (Fin 3)) (menu : Menu)
variable (policy : e.GlobalMenu w menu) (uniform : e.Uniform w)

include policy uniform in
/-- Reachable empty states are given by exact menu spending on their credits. -/
theorem empty_reaches_empty_credit_iff (s : State) (empty : e.present s = ∅) (v : Nat) :
    (∃ y : e.World, (⟨s⟩ : e.World) ≤ y ∧ e.present y.state = ∅ ∧ e.credit y.state = v) ↔
      v ≤ e.credit s ∧ Spendable menu (e.credit s - v) := by
  constructor
  · rintro ⟨target, le, mask, credit⟩
    obtain ⟨receipts, path⟩ := e.calls.reach_iff_path.mp le
    obtain ⟨_, counts, balance⟩ := e.path_expenditure w menu policy path
    rw [mask, empty, Finset.sdiff_empty, w.sum_empty, credit] at balance
    change e.credit s = v + 0 + menu.spend counts at balance
    exact ⟨by omega, counts, by omega⟩
  · rintro ⟨le, counts, spent⟩
    obtain ⟨target, receipts, path, mask, credit⟩ :=
      (e.realize_coordinates_iff w menu policy uniform s ∅ v).mpr
        ⟨by simp [empty], counts, by simp [empty, spent, Nat.add_sub_of_le le]⟩
    exact ⟨⟨target⟩, e.calls.reach_iff_path.mpr ⟨receipts, path⟩, mask, credit⟩

include policy uniform in
private theorem empty_reaches_singleton {s : State} (empty : e.present s = ∅)
    (i : Fin 3) (affordable : w.weight i ≤ e.credit s) :
    ∃ y : e.World, (⟨s⟩ : e.World) ≤ y ∧ e.present y.state = {i} ∧
      e.credit y.state + w.weight i = e.credit s := by
  obtain ⟨target, receipts, path, mask, credit⟩ :=
    e.acquire_set w policy.covered uniform s {i}
      (by simp [empty]) (by simpa [Cost.sum] using affordable)
  exact ⟨⟨target⟩, e.calls.reach_iff_path.mpr ⟨receipts, path⟩,
    by simpa [empty] using mask, by simpa [Cost.sum] using credit⟩

private theorem weight_le_sum_of_mem {S : Finset (Fin 3)} {i : Fin 3} (member : i ∈ S) :
    w.weight i ≤ w.sum S := by
  simpa [Cost.sum] using w.sum_mono (Finset.singleton_subset_iff.mpr member)

include policy uniform in
/-- The three nonempty indices first enter the empty cone at the costs of `a`, `c`,
and `a` together with `c`, respectively. -/
theorem empty_reaches_nonempty_index_iff (s : State) (empty : e.present s = ∅)
    (ab : w.weight a ≤ w.weight b) (ac : w.weight a ≤ w.weight c)
    {d : Nat} (listed : d ∈ menu.demands) (cheap : d ≤ w.weight c) (i : Nat) :
    (∃ y : e.World, (⟨s⟩ : e.World) ≤ y ∧ (e.present y.state).Nonempty ∧
      index e w y.state = i) ↔
      (i = 1 ∧ w.weight a ≤ e.credit s) ∨
      (i = 2 ∧ w.weight c ≤ e.credit s) ∨
      (i = 4 ∧ w.weight a + w.weight c ≤ e.credit s) := by
  constructor
  · rintro ⟨target, le, ⟨j, member⟩, value⟩
    obtain ⟨receipts, path⟩ := e.calls.reach_iff_path.mp le
    obtain ⟨_, counts, balance⟩ := e.path_expenditure w menu policy path
    rw [empty, Finset.sdiff_empty] at balance
    change e.credit s = e.credit target.state + w.sum (e.present target.state) +
      menu.spend counts at balance
    have least : ∀ j : Fin 3, w.weight a ≤ w.weight j := by
      intro j
      fin_cases j
      · exact le_rfl
      · exact ab
      · exact ac
    have atLeastA := (least j).trans (weight_le_sum_of_mem w member)
    rcases index_values e w target.state with one | two | four
    · exact Or.inl ⟨value.symm.trans one, by omega⟩
    · have presentC := (index_eq_two_iff e w target.state).mp two
      have atLeastC := weight_le_sum_of_mem w presentC
      exact Or.inr (Or.inl ⟨value.symm.trans two, by omega⟩)
    · have affordable := ((index_eq_four_iff e w target.state).mp four).2
      exact Or.inr (Or.inr ⟨value.symm.trans four, by omega⟩)
  · rintro (⟨rfl, affordable⟩ | ⟨rfl, affordable⟩ | ⟨rfl, affordable⟩)
    · obtain ⟨middle, first, mask, _⟩ :=
        empty_reaches_singleton e w menu policy uniform empty a affordable
      have missing : c ∉ e.present middle.state := by
        rw [mask]
        decide
      obtain ⟨target, second, one⟩ := drain_to_index_one e w menu policy missing listed cheap
      have nonempty : (e.present middle.state).Nonempty := by simp [mask]
      exact ⟨target, first.trans second,
        nonempty.mono (e.reach_accounting w policy.covered second).1, one⟩
    · obtain ⟨target, le, mask, _⟩ :=
        empty_reaches_singleton e w menu policy uniform empty c affordable
      exact ⟨target, le, by simp [mask], (index_eq_two_iff e w target.state).mpr (by simp [mask])⟩
    · obtain ⟨target, le, mask, credit⟩ :=
        empty_reaches_singleton e w menu policy uniform empty a (by omega)
      refine ⟨target, le, by simp [mask], (index_eq_four_iff e w target.state).mpr
        ⟨?_, by omega⟩⟩
      rw [mask]
      decide

end EmptySuccessors

section Controls

/-- Omitting the positive disjunction changes the observation on nonempty masks. -/
def unguarded : Formula (Fin 3) := .and (Formula.atom c).neg pair.neg

/-- The weights of the concrete full mask-and-credit control. -/
def exampleCost : Cost (Fin 3) where
  weight i := if i = c then 5 else 2
  positive i := by split <;> decide

private abbrev exampleMenu := GlobalMenuExamples.spendTwoThree

private abbrev exampleExecution := GlobalMenuExamples.execution exampleCost exampleMenu

private abbrev examplePolicy := GlobalMenuExamples.policy exampleCost exampleMenu

private abbrev exampleUniform := GlobalMenuExamples.uniform exampleCost exampleMenu

/-- The full canonical menu execution with weights `(2,2,5)` and demands `{2,3}`. -/
abbrev exampleModel := exampleExecution.model exampleCost examplePolicy.covered

/-- The observation changes between empty credits three and four. Plain negation
of `c` still holds at four. -/
theorem empty_boundary_control :
    exampleModel.Forces ⟨⟨∅, 3⟩⟩ theta ∧
      ¬ exampleModel.Forces ⟨⟨∅, 4⟩⟩ theta ∧
      exampleModel.Forces ⟨⟨∅, 4⟩⟩ (Formula.atom c).neg := by
  have below : pairCost exampleCost < exampleCost.weight c := by decide
  refine ⟨?_, ?_, ?_⟩
  · exact (forces_empty_iff exampleExecution exampleCost exampleMenu examplePolicy
      exampleUniform ⟨∅, 3⟩ rfl below).mpr (by decide)
  · intro holds
    have atCutoff := (forces_empty_iff exampleExecution exampleCost exampleMenu examplePolicy
      exampleUniform ⟨∅, 4⟩ rfl below).mp holds
    exact (by decide : ¬ 4 < pairCost exampleCost) atCutoff
  · exact (forces_not_c_iff exampleExecution exampleCost exampleMenu examplePolicy
      exampleUniform ⟨∅, 4⟩).mpr (by decide)

/-- At the same potential four, the singleton containing `a` forces the observation.
The unguarded formula fails because the remaining credit buys `b`. -/
theorem nonempty_boundary_control :
    exampleModel.Forces ⟨⟨{a}, 2⟩⟩ theta ∧
      ¬ exampleModel.Forces ⟨⟨{a}, 2⟩⟩ unguarded ∧
      ¬ exampleModel.Forces ⟨⟨{c}, 0⟩⟩ theta := by
  refine ⟨?_, ?_, ?_⟩
  · apply (forces_nonempty_iff exampleExecution exampleCost exampleMenu examplePolicy
      ⟨{a}, 2⟩ (Finset.singleton_nonempty a)).mpr
    exact (forces_not_c_iff exampleExecution exampleCost exampleMenu examplePolicy
      exampleUniform ⟨{a}, 2⟩).mpr (by decide)
  · intro holds
    have short := (forces_not_pair_iff exampleExecution exampleCost exampleMenu examplePolicy
      exampleUniform ⟨{a}, 2⟩).mp holds.2
    exact (by decide : ¬ 2 < exampleCost.sum ({a, b} \ {a})) short
  · intro holds
    have noC := (forces_nonempty_iff exampleExecution exampleCost exampleMenu examplePolicy
      ⟨{c}, 0⟩ (Finset.singleton_nonempty c)).mp holds
    exact noC ⟨⟨{c}, 0⟩⟩ le_rfl (Finset.mem_singleton_self c)

/-- Unaffordable, already acquired, and affordable missing `c` give the three
ordinary nonempty indices. -/
theorem singleton_index_controls :
    index exampleExecution exampleCost ⟨{a}, 2⟩ = 1 ∧
      index exampleExecution exampleCost ⟨{c}, 0⟩ = 2 ∧
      index exampleExecution exampleCost ⟨{a}, 5⟩ = 4 := by decide

/-- The ordinary second disjunction separates the affordable missing case from both
the short and already-acquired cases in the original model. -/
theorem second_disjunction_control :
    let ψ := instantiate theta (rnAt () 2).2
    exampleModel.Forces ⟨⟨{a}, 2⟩⟩ ψ ∧
      exampleModel.Forces ⟨⟨{c}, 0⟩⟩ ψ ∧
      ¬ exampleModel.Forces ⟨⟨{a}, 5⟩⟩ ψ := by
  dsimp only
  let exactTruth := ordinary_ladder_truth exampleExecution exampleCost exampleMenu examplePolicy
    exampleUniform (d := 2) (by decide) (by decide)
  refine ⟨?_, ?_, ?_⟩
  · exact (exactTruth ⟨{a}, 2⟩ (Finset.singleton_nonempty a) 1).2.mpr (by decide)
  · exact (exactTruth ⟨{c}, 0⟩ (Finset.singleton_nonempty c) 1).2.mpr (by decide)
  · intro holds
    have small := (exactTruth ⟨{a}, 5⟩ (Finset.singleton_nonempty a) 1).2.mp holds
    exact (by decide : ¬ index exampleExecution exampleCost ⟨{a}, 5⟩ ≤ 2) small

end Controls

end Minerva.Experiments.WeightedFrames.ResidualObservation

/-- info: 'Minerva.Experiments.WeightedFrames.ResidualObservation.forces_not_c_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.ResidualObservation.forces_not_c_iff

/-- info: 'Minerva.Experiments.WeightedFrames.ResidualObservation.forces_not_pair_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.ResidualObservation.forces_not_pair_iff

/-- info: 'Minerva.Experiments.WeightedFrames.ResidualObservation.forces_empty_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.ResidualObservation.forces_empty_iff

/-- info: 'Minerva.Experiments.WeightedFrames.ResidualObservation.forces_nonempty_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.ResidualObservation.forces_nonempty_iff

/-- info: 'Minerva.Experiments.WeightedFrames.ResidualObservation.forces_nonempty_potential_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.ResidualObservation.forces_nonempty_potential_iff

/-- info: 'Minerva.Experiments.WeightedFrames.ResidualObservation.forces_instantiate_iff' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.ResidualObservation.forces_instantiate_iff

/-- info: 'Minerva.Experiments.WeightedFrames.ResidualObservation.index_eq_one_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.ResidualObservation.index_eq_one_iff

/-- info: 'Minerva.Experiments.WeightedFrames.ResidualObservation.index_eq_two_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.ResidualObservation.index_eq_two_iff

/-- info: 'Minerva.Experiments.WeightedFrames.ResidualObservation.index_eq_four_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.ResidualObservation.index_eq_four_iff

/-- info: 'Minerva.Experiments.WeightedFrames.ResidualObservation.nonemptyLadder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.ResidualObservation.nonemptyLadder

/-- info: 'Minerva.Experiments.WeightedFrames.ResidualObservation.ordinary_ladder_truth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.ResidualObservation.ordinary_ladder_truth

/-- info: 'Minerva.Experiments.WeightedFrames.ResidualObservation.empty_reaches_empty_credit_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.ResidualObservation.empty_reaches_empty_credit_iff

/-- info: 'Minerva.Experiments.WeightedFrames.ResidualObservation.empty_reaches_nonempty_index_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.ResidualObservation.empty_reaches_nonempty_index_iff

/-- info: 'Minerva.Experiments.WeightedFrames.ResidualObservation.empty_boundary_control' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.ResidualObservation.empty_boundary_control

/-- info: 'Minerva.Experiments.WeightedFrames.ResidualObservation.nonempty_boundary_control' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.ResidualObservation.nonempty_boundary_control

/-- info: 'Minerva.Experiments.WeightedFrames.ResidualObservation.singleton_index_controls' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.ResidualObservation.singleton_index_controls

/-- info: 'Minerva.Experiments.WeightedFrames.ResidualObservation.second_disjunction_control' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.ResidualObservation.second_disjunction_control
