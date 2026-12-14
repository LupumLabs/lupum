import Minerva.Experiments.WeightedFrames.Classification

/-! # Two close subset sums and a mixed menu give infinitely many theories

The question. Over a complete-return execution whose reachable frame is
F(w, D) (`GlobalMenu`, `Uniform`, `ReadbackComplete`), suppose two subset sums
of the weights differ by less than the least demand `g` and some demand is not
a multiple of `g`. Is the range of full theories infinite, whatever the single
weights are?

What the module owns. `relAt`, the Rieger-Nishimura ladder started from two
base formulas, and `RelativeIndex`: an index on a set `R` of relevant worlds,
forth and back among relevant worlds only, every ladder formula true on the
other worlds. Its truth law and `RelativeIndex.index_eq_of_theory_eq`. For the
frame: `allOf`, `anyAtom`, the forcing law of `¬ allOf B` (credit below the
missing cost of `B`), the relevant worlds `Bottom` (nothing acquired, credit at
least `w.sum B`), and `bottomIndex`, the one-atom credit index of `CreditIndex`
with threshold `w.sum B' - w.sum B` read at credit minus `w.sum B`. Theorems
`infinite_of_close_sums`, `infinite_of_gap_lt` and
`weighted_frame_classification` (register Q497 and Q508: finitely many theories
iff the menu is principal or the least demand is at most the least gap between
distinct subset sums), its instance on the menu execution of
`GlobalMenuExamples`, the pin `weights_two_three_infinite`, and for that
execution `menu_execution_finite_cones` and
`menu_execution_finite_observer_iff`; `finite_observer_iff` (with finite cones,
a finite exact observer exists iff the same criterion holds).

Why the one-atom index applies. Among the worlds with empty mask, "credit at
least `w.sum B`" is the failure of `¬ allOf B`, so it is a theory invariant.
Above the floor `w.sum B` these worlds see each other exactly as the missing
points of the one-atom frame of weight `w.sum B' - w.sum B` do, and "credit at
least `w.sum B'`" plays the acquired point. Worlds with an atom, and worlds
below the floor, satisfy every ladder formula and drop out of each implication.

Non-claims. The ladder is not a one-variable reduct: it starts from
`¬ allOf B` and `¬ allOf B'` together, and whether one formula in one variable
could do the same is not decided here. Theories of worlds with a nonempty mask
are not classified, and finite theory counts are not computed. The observer
form assumes finite cones, proved here for the menu execution only. No native
or compiler correspondence. -/

namespace Minerva.Experiments.WeightedFrames

open MinervaOrder.Intuitionistic
open Minerva.Intuit
open Minerva.Intuit.WeightedObserver
open Minerva.Intuit.WeightedObserver.NeutralSpending (BudgetAccess)

universe u v r a

/-! ## The relative ladder -/

section Relative

variable {Atom : Type a} {W : Type u} [Preorder W]

/-- One-based ladder from the base pair `(φ, ψ)`; level zero is unused. -/
def relAt (φ ψ : Formula Atom) : ℕ → Formula Atom × Formula Atom
  | 0 => (.bot, .bot)
  | 1 => (φ, ψ)
  | n + 2 => (.imp (relAt φ ψ (n + 1)).1 (relAt φ ψ (n + 1)).2,
      .or (relAt φ ψ (n + 1)).1 (relAt φ ψ (n + 1)).2)

/-- An index exact for the ladder order among the relevant worlds `R`. The other
worlds are closed upward and force both base formulas. -/
structure RelativeIndex (M : Model W Atom) (φ ψ : Formula Atom) (R : W → Prop) where
  index : W → ℕ
  two_le : ∀ x, R x → 2 ≤ index x
  neutral_upward : ∀ x y, ¬ R x → x ≤ y → ¬ R y
  neutral_first : ∀ x, ¬ R x → M.Forces x φ
  neutral_second : ∀ x, ¬ R x → M.Forces x ψ
  base_first : ∀ x, R x → (M.Forces x φ ↔ index x = 2)
  base_second : ∀ x, R x → ¬ M.Forces x ψ
  forth : ∀ x y, R x → R y → x ≤ y → BudgetAccess (index x) (index y)
  back : ∀ x m, R x → 2 ≤ m → BudgetAccess (index x) m →
    ∃ y, x ≤ y ∧ R y ∧ index y = m

namespace RelativeIndex

variable {M : Model W Atom} {φ ψ : Formula Atom} {R : W → Prop}

/-- On relevant worlds the first formula of level `n + 1` holds at indices up to
`n` and at `n + 2`, the second at indices up to `n + 1`; the other worlds force
both. -/
theorem truth (L : RelativeIndex M φ ψ R) (n : ℕ) :
    (∀ x, R x →
      (M.Forces x (relAt φ ψ (n + 1)).1 ↔ L.index x ≤ n ∨ L.index x = n + 2)) ∧
    (∀ x, R x → (M.Forces x (relAt φ ψ (n + 1)).2 ↔ L.index x ≤ n + 1)) ∧
    (∀ x, ¬ R x → M.Forces x (relAt φ ψ (n + 1)).1 ∧ M.Forces x (relAt φ ψ (n + 1)).2) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      change M.Forces x φ ↔ L.index x ≤ 0 ∨ L.index x = 0 + 2
      rw [L.base_first x hx]
      have := L.two_le x hx
      omega
    · intro x hx
      change M.Forces x ψ ↔ L.index x ≤ 0 + 1
      have := L.two_le x hx
      constructor
      · intro forcing
        exact absurd forcing (L.base_second x hx)
      · intro value
        omega
    · intro x hx
      exact ⟨L.neutral_first x hx, L.neutral_second x hx⟩
  | succ n ih =>
    obtain ⟨first, second, neutral⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      change M.Forces x (.imp (relAt φ ψ (n + 1)).1 (relAt φ ψ (n + 1)).2) ↔
        L.index x ≤ n + 1 ∨ L.index x = n + 1 + 2
      constructor
      · intro forcing
        have excluded : ¬ BudgetAccess (L.index x) (n + 2) := by
          intro access
          obtain ⟨y, le, hy, value⟩ := L.back x (n + 2) hx (by omega) access
          have antecedent := (first y hy).mpr (Or.inr value)
          have consequent := (second y hy).mp (forcing y le antecedent)
          omega
        unfold BudgetAccess at excluded
        omega
      · intro value y le antecedent
        by_cases hy : R y
        · have access := L.forth x y hx hy le
          have truth := (first y hy).mp antecedent
          apply (second y hy).mpr
          unfold BudgetAccess at access
          omega
        · exact (neutral y hy).2
    · intro x hx
      change (M.Forces x (relAt φ ψ (n + 1)).1 ∨ M.Forces x (relAt φ ψ (n + 1)).2) ↔
        L.index x ≤ n + 1 + 1
      rw [first x hx, second x hx]
      omega
    · intro x hx
      refine ⟨?_, ?_⟩
      · change M.Forces x (.imp (relAt φ ψ (n + 1)).1 (relAt φ ψ (n + 1)).2)
        intro y le _
        exact (neutral y (L.neutral_upward x y hx le)).2
      · change M.Forces x (relAt φ ψ (n + 1)).1 ∨ M.Forces x (relAt φ ψ (n + 1)).2
        exact Or.inr (neutral x hx).2

/-- Equal full theories of relevant worlds force equal indices. -/
theorem index_eq_of_theory_eq (L : RelativeIndex M φ ψ R) {x y : W} (hx : R x) (hy : R y)
    (same : Minerva.Intuit.theory M x = Minerva.Intuit.theory M y) : L.index x = L.index y := by
  have forces : ∀ χ, M.Forces x χ ↔ M.Forces y χ := fun χ => by
    change χ ∈ Minerva.Intuit.theory M x ↔ χ ∈ Minerva.Intuit.theory M y
    rw [same]
  have positiveX := L.two_le x hx
  have positiveY := L.two_le y hy
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero (show L.index x ≠ 0 by omega)
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (show L.index y ≠ 0 by omega)
  have first := ((L.truth i).2.1 y hy).mp ((forces _).mp (((L.truth i).2.1 x hx).mpr hi.le))
  have second := ((L.truth j).2.1 x hx).mp ((forces _).mpr (((L.truth j).2.1 y hy).mpr hj.le))
  omega

end RelativeIndex

end Relative

/-! ## The one-atom index at the bottom of the frame -/

section Frame

variable {Atom : Type u} [Fintype Atom] [DecidableEq Atom]
variable {State : Type v} {Return : Type r}
variable (e : Execution Atom State Return) (w : Cost Atom) (menu : Menu)

/-- Index two marks exactly the credits below the threshold. -/
theorem index_eq_two_iff (t c : ℕ) : index menu t c = 2 ↔ c < t := by
  have two := two_le_index menu t c
  constructor
  · intro value
    by_contra h
    have access := forth_top menu t (c := c) (by omega)
    rw [value] at access
    unfold BudgetAccess at access
    omega
  · intro low
    by_contra h
    have access : BudgetAccess (index menu t c) 1 := Or.inr (by omega)
    rcases back menu t one_pos access with ⟨_, threshold⟩ | ⟨c', _, _, value⟩
    · omega
    · have := two_le_index menu t c'
      omega

/-- Every atom of `B`. -/
noncomputable def allOf (B : Finset Atom) : Formula Atom :=
  B.toList.foldr (fun a tail => .and (.atom a) tail) Formula.top

/-- Some atom. -/
noncomputable def anyAtom : Formula Atom :=
  (Finset.univ : Finset Atom).toList.foldr (fun a tail => .or (.atom a) tail) .bot

theorem forces_allOf_iff (covered : e.Covered w) (s : State) (B : Finset Atom) :
    (e.model w covered).Forces ⟨s⟩ (allOf B) ↔ B ⊆ e.present s := by
  have fold : ∀ L : List Atom, (e.model w covered).Forces ⟨s⟩
      (L.foldr (fun a tail => .and (.atom a) tail) Formula.top) ↔ ∀ a ∈ L, a ∈ e.present s := by
    intro L
    induction L with
    | nil =>
      constructor
      · intro _ a member
        simp at member
      · intro _
        exact Model.forces_top _ _
    | cons a L ih =>
      change ((e.model w covered).Forces ⟨s⟩ (.atom a) ∧ (e.model w covered).Forces ⟨s⟩
        (L.foldr (fun a tail => .and (.atom a) tail) Formula.top)) ↔ _
      rw [ih]
      constructor
      · rintro ⟨head, tail⟩ b member
        rcases List.mem_cons.mp member with same | member
        · rw [same]
          exact head
        · exact tail b member
      · intro all
        exact ⟨all a (by simp), fun b member => all b (by simp [member])⟩
  unfold allOf
  rw [fold]
  constructor
  · intro all a member
    exact all a (Finset.mem_toList.mpr member)
  · intro all a member
    exact all (Finset.mem_toList.mp member)

theorem forces_anyAtom_iff (covered : e.Covered w) (s : State) :
    (e.model w covered).Forces ⟨s⟩ (anyAtom : Formula Atom) ↔ (e.present s).Nonempty := by
  have fold : ∀ L : List Atom, (e.model w covered).Forces ⟨s⟩
      (L.foldr (fun a tail => .or (.atom a) tail) .bot) ↔ ∃ a ∈ L, a ∈ e.present s := by
    intro L
    induction L with
    | nil =>
      constructor
      · intro impossible
        exact False.elim impossible
      · rintro ⟨a, member, _⟩
        simp at member
    | cons a L ih =>
      change ((e.model w covered).Forces ⟨s⟩ (.atom a) ∨ (e.model w covered).Forces ⟨s⟩
        (L.foldr (fun a tail => .or (.atom a) tail) .bot)) ↔ _
      rw [ih]
      constructor
      · rintro (head | ⟨b, member, present⟩)
        · exact ⟨a, by simp, head⟩
        · exact ⟨b, by simp [member], present⟩
      · rintro ⟨b, member, present⟩
        rcases List.mem_cons.mp member with same | member
        · rw [same] at present
          exact Or.inl present
        · exact Or.inr ⟨b, member, present⟩
  unfold anyAtom
  rw [fold]
  constructor
  · rintro ⟨a, _, present⟩
    exact ⟨a, present⟩
  · rintro ⟨a, present⟩
    exact ⟨a, Finset.mem_toList.mpr (Finset.mem_univ a), present⟩

/-- No completion of `B` is reachable exactly when the credit is below the cost
of the atoms of `B` still missing. -/
theorem forces_neg_allOf_iff (policy : e.GlobalMenu w menu) (uniform : e.Uniform w) (s : State)
    (B : Finset Atom) :
    (e.model w policy.covered).Forces ⟨s⟩ (allOf B).neg ↔
      e.credit s < w.sum (B \ e.present s) := by
  constructor
  · intro forcing
    by_contra short
    obtain ⟨target, receipts, path, mask, _⟩ :=
      (e.realize_coordinates_iff w menu policy uniform s (e.present s ∪ B)
        (e.credit s - w.sum (B \ e.present s))).mpr ⟨Finset.subset_union_left, 0, by
          rw [Finset.union_sdiff_left, menu.spend_zero]
          omega⟩
    refine forcing ⟨target⟩ (e.calls.reach_iff_path.mpr ⟨receipts, path⟩) ?_
    apply (forces_allOf_iff e w policy.covered target B).mpr
    rw [mask]
    exact Finset.subset_union_right
  · intro short y le holds
    change False
    obtain ⟨receipts, path⟩ := e.calls.reach_iff_path.mp le
    obtain ⟨_, counts, spent⟩ := e.path_expenditure w menu policy path
    have credit : e.credit s = e.credit y.state + w.sum (e.present y.state \ e.present s) +
        menu.spend counts := spent
    have included : B ⊆ e.present y.state :=
      (forces_allOf_iff e w policy.covered y.state B).mp holds
    have bound : w.sum (B \ e.present s) ≤ w.sum (e.present y.state \ e.present s) :=
      w.sum_mono (Finset.sdiff_subset_sdiff included (Finset.Subset.refl _))
    omega

/-- Nothing acquired and credit at least `floor`. -/
def Bottom (floor : ℕ) (s : State) : Prop := e.present s = ∅ ∧ floor ≤ e.credit s

/-- The one-atom credit index with threshold `gap`, read above `floor`. -/
noncomputable def bottomIndex (floor gap : ℕ) (s : State) : ℕ :=
  index menu gap (e.credit s - floor)

theorem bottomIndex_forth (policy : e.GlobalMenu w menu) {floor gap : ℕ} {s s' : State}
    (first : Bottom e floor s) (second : Bottom e floor s') (reach : e.calls.Reach s s') :
    BudgetAccess (bottomIndex e menu floor gap s) (bottomIndex e menu floor gap s') := by
  obtain ⟨receipts, path⟩ := e.calls.reach_iff_path.mp reach
  obtain ⟨_, counts, credit⟩ := e.path_expenditure w menu policy path
  rw [first.1, second.1] at credit
  simp only [Finset.sdiff_self, Cost.sum_empty, Nat.add_zero] at credit
  have low := first.2
  have low' := second.2
  unfold bottomIndex
  exact forth_drain menu gap (by omega) ⟨counts, by omega⟩

theorem bottomIndex_back (policy : e.GlobalMenu w menu) (uniform : e.Uniform w)
    {floor gap : ℕ} {s : State} (bottom : Bottom e floor s) {m : ℕ} (large : 2 ≤ m)
    (access : BudgetAccess (bottomIndex e menu floor gap s) m) :
    ∃ s', e.calls.Reach s s' ∧ Bottom e floor s' ∧ bottomIndex e menu floor gap s' = m := by
  unfold bottomIndex at access
  have low := bottom.2
  rcases back menu gap (by omega) access with ⟨one, _⟩ | ⟨c', le, ⟨counts, spent⟩, value⟩
  · omega
  · obtain ⟨target, receipts, path, mask, credit⟩ :=
      (e.realize_coordinates_iff w menu policy uniform s (e.present s) (c' + floor)).mpr
        ⟨Finset.Subset.refl _, counts, by
          simp only [Finset.sdiff_self, Cost.sum_empty, Nat.add_zero]
          omega⟩
    refine ⟨target, e.calls.reach_iff_path.mpr ⟨receipts, path⟩,
      ⟨by rw [mask, bottom.1], by omega⟩, ?_⟩
    unfold bottomIndex
    rw [credit, Nat.add_sub_cancel, value]

/-- True exactly off the relevant worlds: some atom is present, or `B` cannot be
completed. -/
noncomputable def gapSecond (B : Finset Atom) : Formula Atom := .or anyAtom (allOf B).neg

/-- On relevant worlds: `B'` cannot be completed. -/
noncomputable def gapFirst (B B' : Finset Atom) : Formula Atom :=
  .or (gapSecond B) (allOf B').neg

theorem forces_gapSecond_iff (policy : e.GlobalMenu w menu) (uniform : e.Uniform w) (s : State)
    (B : Finset Atom) :
    (e.model w policy.covered).Forces ⟨s⟩ (gapSecond B) ↔ ¬ Bottom e (w.sum B) s := by
  change ((e.model w policy.covered).Forces ⟨s⟩ anyAtom ∨
    (e.model w policy.covered).Forces ⟨s⟩ (allOf B).neg) ↔ _
  rw [forces_anyAtom_iff, forces_neg_allOf_iff e w menu policy uniform]
  constructor
  · rintro (present | short) ⟨empty, floor⟩
    · rw [empty] at present
      exact Finset.not_nonempty_empty present
    · rw [empty, Finset.sdiff_empty] at short
      omega
  · intro outside
    by_cases empty : e.present s = ∅
    · right
      rw [empty, Finset.sdiff_empty]
      by_contra short
      exact outside ⟨empty, by omega⟩
    · exact Or.inl (Finset.nonempty_iff_ne_empty.mpr empty)

theorem forces_gapFirst_iff (policy : e.GlobalMenu w menu) (uniform : e.Uniform w) {s : State}
    (B B' : Finset Atom) (bottom : Bottom e (w.sum B) s) :
    (e.model w policy.covered).Forces ⟨s⟩ (gapFirst B B') ↔ e.credit s < w.sum B' := by
  change ((e.model w policy.covered).Forces ⟨s⟩ (gapSecond B) ∨
    (e.model w policy.covered).Forces ⟨s⟩ (allOf B').neg) ↔ _
  rw [forces_gapSecond_iff e w menu policy uniform, forces_neg_allOf_iff e w menu policy uniform,
    bottom.1, Finset.sdiff_empty]
  constructor
  · rintro (outside | short)
    · exact absurd bottom outside
    · exact short
  · exact Or.inr

/-- The relative index on the worlds with empty mask and credit at least `w.sum B`. -/
noncomputable def gapIndex (policy : e.GlobalMenu w menu) (uniform : e.Uniform w)
    (B B' : Finset Atom) (lt : w.sum B < w.sum B') :
    RelativeIndex (e.model w policy.covered) (gapFirst B B') (gapSecond B)
      (fun x : e.World => Bottom e (w.sum B) x.state) where
  index x := bottomIndex e menu (w.sum B) (w.sum B' - w.sum B) x.state
  two_le x _ := two_le_index menu _ _
  neutral_upward x y hx le := by
    intro hy
    apply hx
    obtain ⟨receipts, path⟩ := e.calls.reach_iff_path.mp le
    obtain ⟨nested, counts, credit⟩ := e.path_expenditure w menu policy path
    have floor := hy.2
    rw [hy.1] at nested
    exact ⟨Finset.subset_empty.mp nested, by omega⟩
  neutral_first x hx := by
    change (e.model w policy.covered).Forces x (gapSecond B) ∨
      (e.model w policy.covered).Forces x (allOf B').neg
    exact Or.inl ((forces_gapSecond_iff e w menu policy uniform x.state B).mpr hx)
  neutral_second x hx := (forces_gapSecond_iff e w menu policy uniform x.state B).mpr hx
  base_first x hx := by
    have floor := hx.2
    refine Iff.trans (forces_gapFirst_iff e w menu policy uniform (s := x.state) B B' hx) ?_
    unfold bottomIndex
    rw [index_eq_two_iff]
    omega
  base_second x hx := fun forcing =>
    (forces_gapSecond_iff e w menu policy uniform x.state B).mp forcing hx
  forth x y hx hy le := bottomIndex_forth e w menu policy hx hy le
  back x m hx large access := by
    obtain ⟨s', reach, bottom, value⟩ := bottomIndex_back e w menu policy uniform hx large access
    exact ⟨⟨s'⟩, reach, bottom, value⟩

/-- Two subset sums closer than the least demand and a mixed menu: infinitely
many theories. Any number of atoms; no condition on single weights. -/
theorem infinite_of_close_sums (e : Execution Atom State Return) (w : Cost Atom) (menu : Menu)
    (policy : e.GlobalMenu w menu) (uniform : e.Uniform w) (readback : e.ReadbackComplete)
    (nonempty : menu.demands.Nonempty) (B B' : Finset Atom) (lt : w.sum B < w.sum B')
    (close : w.sum B' < w.sum B + menu.minimum nonempty) (mixed : ¬ menu.Principal nonempty) :
    (Set.range (theory (e.model w policy.covered))).Infinite := by
  have witness : ∃ d ∈ menu.demands, ¬ menu.minimum nonempty ∣ d := by
    by_contra none
    exact mixed fun d member => Classical.byContradiction fun h => none ⟨d, member, h⟩
  obtain ⟨d, member, notDvd⟩ := witness
  obtain ⟨credit, mono⟩ :=
    zigzag_strictMono menu (w.sum B' - w.sum B) nonempty (by omega) (by omega) member notDvd
  choose source present creditEq using fun k => readback ∅ (w.sum B + credit k)
  let L := gapIndex e w menu policy uniform B B' lt
  have bottom : ∀ k, Bottom e (w.sum B) (source k) := fun k =>
    ⟨present k, by rw [creditEq]; omega⟩
  have injective : Function.Injective
      (fun k => theory (e.model w policy.covered) (⟨source k⟩ : e.World)) := by
    intro i j same
    have equal := L.index_eq_of_theory_eq (x := ⟨source i⟩) (y := ⟨source j⟩)
      (bottom i) (bottom j) same
    change bottomIndex e menu (w.sum B) (w.sum B' - w.sum B) (source i) =
      bottomIndex e menu (w.sum B) (w.sum B' - w.sum B) (source j) at equal
    unfold bottomIndex at equal
    rw [creditEq, creditEq, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left] at equal
    exact mono.injective equal
  refine (Set.infinite_range_of_injective injective).mono ?_
  rintro _ ⟨k, rfl⟩
  exact ⟨_, rfl⟩

/-- Register Q508: a least subset-sum gap below the least demand and a mixed
menu give infinitely many theories. -/
theorem infinite_of_gap_lt [Nonempty Atom] (e : Execution Atom State Return) (w : Cost Atom)
    (menu : Menu) (policy : e.GlobalMenu w menu) (uniform : e.Uniform w)
    (readback : e.ReadbackComplete) (nonempty : menu.demands.Nonempty)
    (gap : w.minimumGap < menu.minimum nonempty) (mixed : ¬ menu.Principal nonempty) :
    (Set.range (theory (e.model w policy.covered))).Infinite := by
  obtain ⟨t, member, positive, value⟩ := w.mem_gaps_iff.mp w.minimumGap_mem
  obtain ⟨B', _, upper⟩ := w.mem_critical_iff.mp member
  obtain ⟨B, _, lower⟩ := w.mem_critical_iff.mp (w.floor_mem ∅ (t - 1))
  have below := w.floor_le ∅ (t - 1)
  exact infinite_of_close_sums e w menu policy uniform readback nonempty B B'
    (by omega) (by omega) mixed

/-- Register Q497, both directions, any nonempty finite atom type: finitely many
theories iff the menu is principal or the least demand is at most the least gap
between distinct subset sums. -/
theorem weighted_frame_classification [Nonempty Atom] (e : Execution Atom State Return)
    (w : Cost Atom) (menu : Menu) (policy : e.GlobalMenu w menu) (uniform : e.Uniform w)
    (readback : e.ReadbackComplete) (nonempty : menu.demands.Nonempty) :
    (Set.range (theory (e.model w policy.covered))).Finite ↔
      menu.Principal nonempty ∨ menu.minimum nonempty ≤ w.minimumGap := by
  constructor
  · intro finite
    by_contra failed
    push Not at failed
    exact infinite_of_gap_lt e w menu policy uniform readback nonempty failed.2 failed.1 finite
  · exact finite_of_criterion e w menu policy uniform nonempty

/-- The same for the pure complete-return menu execution, any nonempty finite atom type. -/
theorem menu_execution_weighted_classification [Nonempty Atom] (w : Cost Atom) (menu : Menu)
    (nonempty : menu.demands.Nonempty) :
    (Set.range (theory ((GlobalMenuExamples.execution w menu).model w
      (GlobalMenuExamples.covered w menu)))).Finite ↔
      menu.Principal nonempty ∨ menu.minimum nonempty ≤ w.minimumGap :=
  weighted_frame_classification (GlobalMenuExamples.execution w menu) w menu
    (GlobalMenuExamples.policy w menu) (GlobalMenuExamples.uniform w menu)
    (GlobalMenuExamples.readback w menu) nonempty

/-- With finite cones, a finite exact observer exists iff the menu is principal or
the least demand is at most the least gap between distinct subset sums. -/
theorem finite_observer_iff [Nonempty Atom] (e : Execution Atom State Return) (w : Cost Atom)
    (menu : Menu) (policy : e.GlobalMenu w menu) (uniform : e.Uniform w)
    (readback : e.ReadbackComplete) (nonempty : menu.demands.Nonempty)
    (cones : ∀ x : e.World, (Set.Ici x).Finite) :
    (∃ (V : Type u) (order : Preorder V),
      letI : Preorder V := order
      ∃ (N : Model V Atom) (f : e.World →o V), Finite V ∧
        ForcingExact (e.model w policy.covered) N f) ↔
      menu.Principal nonempty ∨ menu.minimum nonempty ≤ w.minimumGap :=
  (finite_theory_range_iff_finite_exact_observer _ cones).symm.trans
    (weighted_frame_classification e w menu policy uniform readback nonempty)

end Frame

/-! ## The smallest case with no cheap atom -/

/-- Two atoms of weights two and three. -/
def twoThree : Cost Bool := ⟨fun b => if b then 3 else 2, fun b => by cases b <;> decide⟩

/-- Weights two and three with demands two and three: every single weight is at
least the least demand, the sums two and three are one apart, and the theories
are infinitely many. -/
theorem weights_two_three_infinite :
    (Set.range (theory ((GlobalMenuExamples.execution twoThree
      GlobalMenuExamples.spendTwoThree).model twoThree
      (GlobalMenuExamples.covered _ _)))).Infinite := by
  have nonempty : GlobalMenuExamples.spendTwoThree.demands.Nonempty := by decide
  have minimum : GlobalMenuExamples.spendTwoThree.minimum nonempty = 2 := by decide +revert
  have first : twoThree.sum {false} = 2 := by decide
  have second : twoThree.sum {true} = 3 := by decide
  refine infinite_of_close_sums _ twoThree GlobalMenuExamples.spendTwoThree
    (GlobalMenuExamples.policy _ _) (GlobalMenuExamples.uniform _ _)
    (GlobalMenuExamples.readback _ _) nonempty {false} {true} (by omega) (by omega) ?_
  intro principal
  have three := principal 3 (by decide)
  rw [minimum] at three
  omega

/-! ## Finite exact observers of the menu execution -/

section Observer

variable {Atom : Type u} [Fintype Atom] [DecidableEq Atom]

/-- Every world of the menu execution has a finite cone: masks are subsets of a
finite type and credit does not grow. -/
theorem menu_execution_finite_cones (w : Cost Atom) (menu : Menu)
    (x : (GlobalMenuExamples.execution w menu).World) : (Set.Ici x).Finite := by
  have finite : (Set.range (fun p : Finset Atom × Fin (x.state.credit + 1) =>
      (⟨⟨p.1, p.2.val⟩⟩ : (GlobalMenuExamples.execution w menu).World))).Finite :=
    Set.finite_range _
  refine finite.subset ?_
  intro y le
  have accounting := (GlobalMenuExamples.execution w menu).reach_accounting w
    (GlobalMenuExamples.covered w menu) le
  have bound : y.state.credit ≤ x.state.credit := le_trans (Nat.le_add_left _ _) accounting.2
  exact ⟨(y.state.present, ⟨y.state.credit, by omega⟩), rfl⟩

/-- The menu execution has a finite exact observer iff the menu is principal or
the least demand is at most the least gap between distinct subset sums. -/
theorem menu_execution_finite_observer_iff [Nonempty Atom] (w : Cost Atom) (menu : Menu)
    (nonempty : menu.demands.Nonempty) :
    (∃ (V : Type u) (order : Preorder V),
      letI : Preorder V := order
      ∃ (N : Model V Atom) (f : (GlobalMenuExamples.execution w menu).World →o V), Finite V ∧
        ForcingExact ((GlobalMenuExamples.execution w menu).model w
          (GlobalMenuExamples.covered w menu)) N f) ↔
      menu.Principal nonempty ∨ menu.minimum nonempty ≤ w.minimumGap :=
  finite_observer_iff (GlobalMenuExamples.execution w menu) w menu
    (GlobalMenuExamples.policy w menu) (GlobalMenuExamples.uniform w menu)
    (GlobalMenuExamples.readback w menu) nonempty (menu_execution_finite_cones w menu)

end Observer

end Minerva.Experiments.WeightedFrames

/-- info: 'Minerva.Experiments.WeightedFrames.RelativeIndex.truth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.RelativeIndex.truth

/-- info: 'Minerva.Experiments.WeightedFrames.RelativeIndex.index_eq_of_theory_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.RelativeIndex.index_eq_of_theory_eq

/-- info: 'Minerva.Experiments.WeightedFrames.index_eq_two_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.index_eq_two_iff

/-- info: 'Minerva.Experiments.WeightedFrames.forces_allOf_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.forces_allOf_iff

/-- info: 'Minerva.Experiments.WeightedFrames.forces_anyAtom_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.forces_anyAtom_iff

/-- info: 'Minerva.Experiments.WeightedFrames.forces_neg_allOf_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.forces_neg_allOf_iff

/-- info: 'Minerva.Experiments.WeightedFrames.bottomIndex_forth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.bottomIndex_forth

/-- info: 'Minerva.Experiments.WeightedFrames.bottomIndex_back' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.bottomIndex_back

/-- info: 'Minerva.Experiments.WeightedFrames.forces_gapSecond_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.forces_gapSecond_iff

/-- info: 'Minerva.Experiments.WeightedFrames.forces_gapFirst_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.forces_gapFirst_iff

/-- info: 'Minerva.Experiments.WeightedFrames.infinite_of_close_sums' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.infinite_of_close_sums

/-- info: 'Minerva.Experiments.WeightedFrames.infinite_of_gap_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.infinite_of_gap_lt

/-- info: 'Minerva.Experiments.WeightedFrames.weighted_frame_classification' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.weighted_frame_classification

/-- info: 'Minerva.Experiments.WeightedFrames.menu_execution_weighted_classification' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.menu_execution_weighted_classification

/-- info: 'Minerva.Experiments.WeightedFrames.finite_observer_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.finite_observer_iff

/-- info: 'Minerva.Experiments.WeightedFrames.weights_two_three_infinite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.weights_two_three_infinite

/-- info: 'Minerva.Experiments.WeightedFrames.menu_execution_finite_cones' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.menu_execution_finite_cones

/-- info: 'Minerva.Experiments.WeightedFrames.menu_execution_finite_observer_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.menu_execution_finite_observer_iff
