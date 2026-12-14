import Minerva.Experiments.CutLogic.Cuts

/-!
# Independent events give the Medvedev frames

The question. For an antichain `E` of `n` events, is `J(E) - {E}` the Medvedev frame of rank
`n`, so that `Log(F3d)` lies inside Medvedev's logic of finite problems `ML`? The brief's
argument is complementation: a proper subset `X` of `E` goes to the nonempty set `E - X`, and
inclusion reverses.

What the module owns:

* `medvedevIso : Punctured (LowerSet (Independent ι)) ≃o Medvedev ι` for a type `ι` with a
  `Fintype` enumeration and decidable equality, with `X ↦ ι - X` (`medvedevIso_apply`);
* `medvedevLogic`: the formulas valid on `Medvedev (Fin n)` for every `n`. This development
  takes it as its definition of `ML`; its agreement with Medvedev's logic of finite problems is
  neither proved nor cited here;
* `puncturedCutLogic_subset_medvedevLogic`: `Log(F3d) ⊆ medvedevLogic`. The rank-zero frame is
  empty.

Non-claims. Axiomatizability and decidability of `ML` are not addressed here.
-/

namespace Minerva.Experiments.CutLogic

open MinervaOrder.Intuitionistic

universe u

/-- Every set of independent events is a cut. -/
theorem isLowerSet_independent {ι : Type u} (s : Set (Independent ι)) : IsLowerSet s := by
  intro a b below member
  rw [Independent.le_iff.mp below]
  exact member

/-- A proper cut misses some event. -/
theorem exists_not_mem_of_ne_top {E : Type u} [Preorder E] {X : LowerSet E} (proper : X ≠ ⊤) :
    ∃ e, e ∉ X := by
  by_contra full
  push Not at full
  exact proper (top_unique fun e _ => full e)

section Iso

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

open Independent

open Classical in
/-- Complementation: for finitely many independent events, enumerated by a `Fintype` with
decidable equality, `J(E) - {E}` is the Medvedev frame on `E`. -/
noncomputable def medvedevIso : Punctured (LowerSet (Independent ι)) ≃o Medvedev ι where
  toFun X := OrderDual.toDual ⟨Finset.univ.filter (fun i => of i ∉ X.1), by
    obtain ⟨e, absent⟩ := exists_not_mem_of_ne_top X.2
    exact ⟨event e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, absent⟩⟩⟩
  invFun S := ⟨⟨{e | event e ∉ (OrderDual.ofDual S).1}, isLowerSet_independent _⟩, by
    obtain ⟨i, member⟩ := (OrderDual.ofDual S).2
    exact ne_top_of_not_mem (e := of i) (by simpa using member)⟩
  left_inv X := by
    refine Subtype.ext (SetLike.coe_injective (Set.ext fun e => ?_))
    simp
  right_inv S := by
    refine OrderDual.ofDual.injective (Subtype.ext (Finset.ext fun i => ?_))
    simp
  map_rel_iff' {X Y} := by
    show OrderDual.toDual _ ≤ OrderDual.toDual _ ↔ X ≤ Y
    rw [OrderDual.toDual_le_toDual]
    show Finset.univ.filter (fun i => of i ∉ Y.1) ⊆ Finset.univ.filter (fun i => of i ∉ X.1) ↔
      X.1 ≤ Y.1
    constructor
    · intro included e member
      by_contra absent
      have := included (Finset.mem_filter.mpr ⟨Finset.mem_univ (event e), absent⟩)
      exact (Finset.mem_filter.mp this).2 member
    · intro included i member
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at member ⊢
      exact fun inX => member (included inX)

theorem medvedevIso_apply (X : Punctured (LowerSet (Independent ι))) (i : ι) :
    i ∈ (OrderDual.ofDual (medvedevIso X)).1 ↔ of i ∉ X.1 := by
  classical
  simp [medvedevIso]

end Iso

section Logic

variable (Atom : Type*)

/-- The formulas valid on the Medvedev frame of every finite rank, taken here as `ML`. -/
def medvedevLogic : Set (Formula Atom) := {φ | ∀ n : ℕ, Valid (Medvedev (Fin n)) φ}

/-- `Log(F3d) ⊆ ML`: the Medvedev frame of rank `n` is `J(E) - {E}` for `n` independent
events. -/
theorem puncturedCutLogic_subset_medvedevLogic :
    puncturedCutLogic Atom ⊆ medvedevLogic Atom := by
  intro φ valid n
  rcases Nat.eq_zero_or_pos n with rfl | positive
  · intro _ S
    obtain ⟨i, _⟩ := (OrderDual.ofDual S).2
    exact i.elim0
  · haveI : Nonempty (Fin n) := ⟨⟨0, positive⟩⟩
    exact (valid_congr_orderIso medvedevIso).mp
      (valid (Independent (Fin n)) inferInstance)

end Logic

end Minerva.Experiments.CutLogic

/-- info: 'Minerva.Experiments.CutLogic.isLowerSet_independent' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.isLowerSet_independent

/-- info: 'Minerva.Experiments.CutLogic.exists_not_mem_of_ne_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.exists_not_mem_of_ne_top

/-- info: 'Minerva.Experiments.CutLogic.medvedevIso_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.medvedevIso_apply

/-- info: 'Minerva.Experiments.CutLogic.puncturedCutLogic_subset_medvedevLogic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.puncturedCutLogic_subset_medvedevLogic
