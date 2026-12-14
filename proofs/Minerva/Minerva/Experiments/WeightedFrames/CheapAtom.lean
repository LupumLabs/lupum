import Minerva.Experiments.WeightedFrames.Ladder
import Minerva.Experiments.WeightedFrames.CreditIndex
import Minerva.Intuit.WeightedObserver.Principal.Realization

/-! # A cheap atom and a mixed menu give infinitely many theories

The question. Over a complete-return execution whose reachable frame is
F(w, D) (`GlobalMenu`, `Uniform`, `ReadbackComplete`), suppose one atom `a`
costs less than the least demand `g` and some demand is not a multiple of `g`.
Is the range of full theories infinite?

What the module owns. `Rest` (every atom except `a` present), the state index
`stateIndex` (1 once `a` is present, otherwise the credit index of
`CreditIndex` with threshold `w a`), its forth and back laws through the landed
`path_expenditure` and `realize_coordinates_iff`, the `LadderIndex` on `Rest`
worlds, and the theorems `infinite_of_cheap_atom` and `one_atom_infinite`
(Q497 "only if" for one atom).

Non-claims. Formulas in other atoms are not used; worlds outside `Rest` are not
indexed. The case where every single weight is at least `g` while some
subset-sum gap is below `g` is open. No native or compiler correspondence. -/

namespace Minerva.Experiments.WeightedFrames

open MinervaOrder.Intuitionistic
open Minerva.Intuit
open Minerva.Intuit.WeightedObserver
open Minerva.Intuit.WeightedObserver.NeutralSpending (BudgetAccess)

universe u v r

variable {Atom : Type u} [Fintype Atom] [DecidableEq Atom]
variable {State : Type v} {Return : Type r}
variable (e : Execution Atom State Return) (w : Cost Atom) (menu : Menu) (a : Atom)

/-- Every atom other than `a` is present. -/
def Rest (s : State) : Prop := Finset.univ.erase a ⊆ e.present s

/-- Index 1 once `a` is present; otherwise the credit index with threshold `w a`. -/
noncomputable def stateIndex (s : State) : ℕ :=
  if a ∈ e.present s then 1 else index menu (w.weight a) (e.credit s)

private theorem sdiff_rest {S T : Finset Atom} (rest : Finset.univ.erase a ⊆ S)
    (missing : a ∉ S) : T \ S = if a ∈ T then {a} else ∅ := by
  ext x
  simp only [Finset.mem_sdiff]
  by_cases same : x = a
  · subst same
    split_ifs with h <;> simp [h, missing]
  · have inS : x ∈ S := rest (Finset.mem_erase.mpr ⟨same, Finset.mem_univ x⟩)
    split_ifs <;> simp [inS, same]

theorem stateIndex_forth (policy : e.GlobalMenu w menu) {s s' : State} (rest : Rest e a s)
    (reach : e.calls.Reach s s') :
    BudgetAccess (stateIndex e w menu a s) (stateIndex e w menu a s') := by
  obtain ⟨receipts, path⟩ := e.calls.reach_iff_path.mp reach
  obtain ⟨nested, counts, credit⟩ := e.path_expenditure w menu policy path
  unfold stateIndex
  by_cases hs : a ∈ e.present s
  · rw [if_pos hs, if_pos (nested hs)]
    exact Or.inl rfl
  · rw [if_neg hs]
    rw [sdiff_rest a rest hs] at credit
    by_cases hs' : a ∈ e.present s'
    · rw [if_pos hs'] at credit ⊢
      simp only [Cost.sum, Finset.sum_singleton] at credit
      exact forth_top menu (w.weight a) (by omega)
    · rw [if_neg hs'] at credit ⊢
      simp only [Cost.sum, Finset.sum_empty, Nat.add_zero] at credit
      exact forth_drain menu _ (by omega) ⟨counts, by omega⟩

theorem stateIndex_back (policy : e.GlobalMenu w menu) (uniform : e.Uniform w) {s : State}
    (rest : Rest e a s) {m : ℕ} (positive : 0 < m)
    (access : BudgetAccess (stateIndex e w menu a s) m) :
    ∃ s', e.calls.Reach s s' ∧ stateIndex e w menu a s' = m := by
  unfold stateIndex at access
  by_cases hs : a ∈ e.present s
  · rw [if_pos hs] at access
    have one : m = 1 := by unfold BudgetAccess at access; omega
    refine ⟨s, Relation.ReflTransGen.refl, ?_⟩
    unfold stateIndex
    rw [if_pos hs, one]
  · rw [if_neg hs] at access
    rcases back menu (w.weight a) positive access with
      ⟨one, threshold⟩ | ⟨c', le, ⟨counts, spent⟩, value⟩
    · obtain ⟨target, receipts, path, mask, _⟩ :=
        (e.realize_coordinates_iff w menu policy uniform s Finset.univ
          (e.credit s - w.weight a)).mpr ⟨Finset.subset_univ _, 0, by
            rw [sdiff_rest a rest hs, if_pos (Finset.mem_univ a)]
            simp only [Cost.sum, Finset.sum_singleton, menu.spend_zero, Nat.add_zero]
            omega⟩
      refine ⟨target, e.calls.reach_iff_path.mpr ⟨receipts, path⟩, ?_⟩
      unfold stateIndex
      rw [mask, if_pos (Finset.mem_univ a), one]
    · obtain ⟨target, receipts, path, mask, credit⟩ :=
        (e.realize_coordinates_iff w menu policy uniform s (e.present s) c').mpr
          ⟨Finset.Subset.refl _, counts, by
            simp only [Finset.sdiff_self, Cost.sum, Finset.sum_empty, Nat.add_zero]
            omega⟩
      refine ⟨target, e.calls.reach_iff_path.mpr ⟨receipts, path⟩, ?_⟩
      unfold stateIndex
      rw [mask, if_neg hs, credit, value]

/-- The ladder index on the worlds where every atom other than `a` is present. -/
noncomputable def ladderIndex (policy : e.GlobalMenu w menu) (uniform : e.Uniform w) :
    LadderIndex (e.model w policy.covered) a (fun x : e.World => Rest e a x.state) where
  index x := stateIndex e w menu a x.state
  upward x y hx le := hx.trans (e.reach_accounting w policy.covered le).1
  positive x _ := by
    unfold stateIndex
    split_ifs
    · omega
    · have := two_le_index menu (w.weight a) (e.credit x.state)
      omega
  atom x _ := by
    rw [Execution.atom_iff]
    unfold stateIndex
    split_ifs with h
    · simp [h]
    · have := two_le_index menu (w.weight a) (e.credit x.state)
      simp only [h, false_iff]
      omega
  forth x y hx le := stateIndex_forth e w menu a policy hx le
  back x m hx positive access := by
    obtain ⟨s', reach, value⟩ := stateIndex_back e w menu a policy uniform hx positive access
    exact ⟨⟨s'⟩, reach, value⟩

/-- Q497, "only if" through a single cheap atom: any number of atoms. -/
theorem infinite_of_cheap_atom (e : Execution Atom State Return) (w : Cost Atom) (menu : Menu)
    (policy : e.GlobalMenu w menu) (uniform : e.Uniform w) (readback : e.ReadbackComplete)
    (nonempty : menu.demands.Nonempty) (a : Atom) (cheap : w.weight a < menu.minimum nonempty)
    (mixed : ¬ menu.Principal nonempty) :
    (Set.range (theory (e.model w policy.covered))).Infinite := by
  have witness : ∃ d ∈ menu.demands, ¬ menu.minimum nonempty ∣ d := by
    by_contra none
    exact mixed fun d member => Classical.byContradiction fun h => none ⟨d, member, h⟩
  obtain ⟨d, member, notDvd⟩ := witness
  obtain ⟨credit, mono⟩ :=
    zigzag_strictMono menu (w.weight a) nonempty (w.positive a) cheap member notDvd
  choose source present creditEq using fun k => readback (Finset.univ.erase a) (credit k)
  let L := ladderIndex e w menu a policy uniform
  have rest : ∀ k, Rest e a (source k) := by
    intro k
    unfold Rest
    rw [present k]
  have missing : ∀ k, a ∉ e.present (source k) := by
    intro k
    rw [present k]
    simp
  have injective : Function.Injective
      (fun k => theory (e.model w policy.covered) (⟨source k⟩ : e.World)) := by
    intro i j same
    have equal := L.index_eq_of_theory_eq (x := ⟨source i⟩) (y := ⟨source j⟩) (rest i) (rest j) same
    change stateIndex e w menu a (source i) = stateIndex e w menu a (source j) at equal
    unfold stateIndex at equal
    rw [if_neg (missing i), if_neg (missing j), creditEq, creditEq] at equal
    exact mono.injective equal
  refine (Set.infinite_range_of_injective injective).mono ?_
  rintro _ ⟨k, rfl⟩
  exact ⟨_, rfl⟩

/-- Q497, "only if" for one atom. -/
theorem one_atom_infinite (e : Execution Unit State Return) (w : Cost Unit) (menu : Menu)
    (policy : e.GlobalMenu w menu) (uniform : e.Uniform w) (readback : e.ReadbackComplete)
    (nonempty : menu.demands.Nonempty) (cheap : w.weight () < menu.minimum nonempty)
    (mixed : ¬ menu.Principal nonempty) :
    (Set.range (theory (e.model w policy.covered))).Infinite :=
  infinite_of_cheap_atom e w menu policy uniform readback nonempty () cheap mixed

end Minerva.Experiments.WeightedFrames

/-- info: 'Minerva.Experiments.WeightedFrames.stateIndex_forth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.stateIndex_forth

/-- info: 'Minerva.Experiments.WeightedFrames.stateIndex_back' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.stateIndex_back

/-- info: 'Minerva.Experiments.WeightedFrames.infinite_of_cheap_atom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.infinite_of_cheap_atom

/-- info: 'Minerva.Experiments.WeightedFrames.one_atom_infinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.one_atom_infinite
