import Minerva.Intuit.WeightedObserver.Cost
import Minerva.Intuit.Semantics
import Mathlib.Data.Fintype.Sigma

/-! The finite weighted observer frame and its membership valuation. Thresholds
range over distinct critical sums, independently of any bound on raw budgets.
This mathematical frame proves no native execution or compiler correspondence. -/

namespace Minerva.Intuit.WeightedObserver

open MinervaOrder.Intuitionistic

variable {Atom : Type*} [Fintype Atom] [DecidableEq Atom]

structure World (w : Cost Atom) where
  present : Finset Atom
  threshold : Nat
  critical : threshold ∈ w.critical present

variable (w : Cost Atom)

@[ext] theorem World.ext {x y : World w} (present : x.present = y.present)
    (threshold : x.threshold = y.threshold) : x = y := by
  cases x
  cases y
  simp_all

def access (x y : World w) : Prop :=
  x.present ⊆ y.present ∧ w.sum (y.present \ x.present) + y.threshold ≤ x.threshold

instance worldPartialOrder : PartialOrder (World w) where
  le := access w
  le_refl x := by simp [access, Cost.sum]
  le_trans x y z xy yz := by
    refine ⟨xy.1.trans yz.1, ?_⟩
    have total := w.sum_sdiff_add xy.1 yz.1
    have first := xy.2
    have second := yz.2
    omega
  le_antisymm x y xy yx := by
    have same : x.present = y.present := Finset.Subset.antisymm xy.1 yx.1
    apply World.ext w same
    have first := xy.2
    have second := yx.2
    simp only [same, Finset.sdiff_self, Cost.sum_empty, Nat.zero_add] at first second
    exact Nat.le_antisymm second first

theorem access_iff (x y : World w) :
    x ≤ y ↔ x.present ⊆ y.present ∧
      w.sum (y.present \ x.present) + y.threshold ≤ x.threshold := Iff.rfl

namespace Cost

def classify (S : Finset Atom) (k : Nat) : World w :=
  ⟨S, w.floor S k, w.floor_mem S k⟩

@[simp] theorem classify_present (S : Finset Atom) (k : Nat) :
    (w.classify S k).present = S := rfl

@[simp] theorem classify_threshold (S : Finset Atom) (k : Nat) :
    (w.classify S k).threshold = w.floor S k := rfl

theorem classify_eq (x : World w) : w.classify x.present x.threshold = x := by
  apply World.ext w (x := w.classify x.present x.threshold) (y := x) rfl
  exact w.floor_eq_of_mem x.critical

theorem classify_mono {S T : Finset Atom} {k l : Nat} (nested : S ⊆ T)
    (budget : w.sum (T \ S) + l ≤ k) : w.classify S k ≤ w.classify T l := by
  refine ⟨nested, ?_⟩
  have critical := w.translate_mem nested (w.floor_mem T l)
  apply (w.floor_critical_iff critical).mpr
  exact (Nat.add_le_add_left (w.floor_le T l) _).trans budget

end Cost

def worldEquiv : World w ≃ (Σ S : Finset Atom, { t : Nat // t ∈ w.critical S }) where
  toFun x := ⟨x.present, ⟨x.threshold, x.critical⟩⟩
  invFun x := ⟨x.1, x.2.1, x.2.2⟩
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl

noncomputable instance worldFintype : Fintype (World w) :=
  Fintype.ofEquiv (Σ S : Finset Atom, { t : Nat // t ∈ w.critical S }) (worldEquiv w).symm

theorem finite_worlds : Finite (World w) := inferInstance

def model : Model (World w) Atom where
  valuation a := ⟨{x | a ∈ (OrderDual.ofDual x).present}, by
    intro x y xy hy
    exact xy.1 hy⟩

@[simp] theorem atom_iff (x : World w) (a : Atom) :
    (model w).Forces x (.atom a) ↔ a ∈ x.present := Iff.rfl

noncomputable def conjunction (A : Finset Atom) : Formula Atom :=
  A.toList.foldr (fun a tail => .and (.atom a) tail) Formula.top

private theorem forces_fold_iff (x : World w) (L : List Atom) :
    (model w).Forces x (L.foldr (fun a tail => .and (.atom a) tail) Formula.top) ↔
      ∀ a ∈ L, a ∈ x.present := by
  induction L with
  | nil =>
    constructor
    · intro _ a ha
      exact False.elim (List.not_mem_nil ha)
    · intro _
      exact (model w).forces_top x
  | cons a L ih =>
    change (a ∈ x.present ∧ (model w).Forces x (L.foldr _ Formula.top)) ↔ _
    rw [ih]
    constructor
    · rintro ⟨ha, rest⟩ b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ha
      · exact rest b hb
    · intro h
      exact ⟨h a (by simp), fun b hb => h b (by simp [hb])⟩

theorem conjunction_iff (x : World w) (A : Finset Atom) :
    (model w).Forces x (conjunction A) ↔ A ⊆ x.present := by
  rw [conjunction, forces_fold_iff]
  simp only [Finset.mem_toList]
  rfl

/-- A conjunction is possible exactly when its missing atoms are affordable. -/
theorem possible_conjunction_iff (x : World w) (A : Finset Atom) :
    (∃ y : World w, x ≤ y ∧ (model w).Forces y (conjunction A)) ↔
      w.sum (A \ x.present) ≤ x.threshold := by
  constructor
  · rintro ⟨y, future, truth⟩
    have acquired := (conjunction_iff w y A).mp truth
    have nested : A \ x.present ⊆ y.present \ x.present := by
      intro a ha
      exact Finset.mem_sdiff.mpr ⟨acquired (Finset.mem_sdiff.mp ha).1,
        (Finset.mem_sdiff.mp ha).2⟩
    exact (w.sum_mono nested).trans ((Nat.le_add_right _ _).trans future.2)
  · intro affordable
    let y := w.classify (x.present ∪ A) 0
    refine ⟨y, ?_, (conjunction_iff w y A).mpr ?_⟩
    · apply (access_iff w x y).mpr
      constructor
      · exact Finset.subset_union_left
      · simpa [y, Cost.classify, Finset.union_sdiff_left] using affordable
    · exact Finset.subset_union_right

theorem negated_conjunction_iff (x : World w) (A : Finset Atom) :
    (model w).Forces x (conjunction A).neg ↔ x.threshold < w.sum (A \ x.present) := by
  rw [(model w).forces_neg_iff]
  have possible := possible_conjunction_iff w x A
  constructor
  · intro h
    by_contra affordable
    obtain ⟨y, future, truth⟩ := possible.mpr (Nat.le_of_not_gt affordable)
    exact h y future truth
  · intro tooLarge y future truth
    have affordable := possible.mp ⟨y, future, truth⟩
    exact Nat.not_le_of_gt tooLarge affordable

/-- Equal forcing theories identify both the mask and its critical threshold. -/
theorem logically_reduced (x y : World w)
    (sameTheory : ∀ φ : Formula Atom, (model w).Forces x φ ↔ (model w).Forces y φ) : x = y := by
  have samePresent : x.present = y.present := by
    ext a
    exact (atom_iff w x a).symm.trans ((sameTheory (.atom a)).trans (atom_iff w y a))
  apply World.ext w samePresent
  have noSmaller (source target : World w) (same : source.present = target.present)
      (theory : ∀ φ : Formula Atom, (model w).Forces source φ ↔ (model w).Forces target φ) :
      ¬ source.threshold < target.threshold := by
    intro strict
    obtain ⟨A, missing, cost⟩ := (w.mem_critical_iff).mp target.critical
    have difference : A \ source.present = A := by
      apply Finset.sdiff_eq_self_iff_disjoint.mpr
      apply Finset.disjoint_left.mpr
      intro a ha hs
      exact (Finset.mem_sdiff.mp (missing ha)).2 (same ▸ hs)
    have sourceTruth : (model w).Forces source (conjunction A).neg :=
      (negated_conjunction_iff w source A).mpr (by simpa [difference, cost] using strict)
    have targetTruth := (theory (conjunction A).neg).mp sourceTruth
    have impossible := (negated_conjunction_iff w target A).mp targetTruth
    have targetDifference : A \ target.present = A := by
      ext a
      simp only [Finset.mem_sdiff]
      exact ⟨fun h => h.1, fun ha => ⟨ha, (Finset.mem_sdiff.mp (missing ha)).2⟩⟩
    simp [targetDifference, cost] at impossible
  exact Nat.le_antisymm (Nat.le_of_not_gt (noSmaller y x samePresent.symm (fun φ => (sameTheory φ).symm)))
    (Nat.le_of_not_gt (noSmaller x y samePresent sameTheory))

end Minerva.Intuit.WeightedObserver

/-- info: 'Minerva.Intuit.WeightedObserver.World.ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.World.ext

/-- info: 'Minerva.Intuit.WeightedObserver.access_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.access_iff

/-- info: 'Minerva.Intuit.WeightedObserver.Cost.classify_present' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Cost.classify_present

/-- info: 'Minerva.Intuit.WeightedObserver.Cost.classify_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Cost.classify_threshold

/-- info: 'Minerva.Intuit.WeightedObserver.Cost.classify_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Cost.classify_eq

/-- info: 'Minerva.Intuit.WeightedObserver.Cost.classify_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Cost.classify_mono

/-- info: 'Minerva.Intuit.WeightedObserver.finite_worlds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.finite_worlds

/-- info: 'Minerva.Intuit.WeightedObserver.atom_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.atom_iff

/-- info: 'Minerva.Intuit.WeightedObserver.conjunction_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.conjunction_iff

/-- info: 'Minerva.Intuit.WeightedObserver.possible_conjunction_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.possible_conjunction_iff

/-- info: 'Minerva.Intuit.WeightedObserver.negated_conjunction_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.negated_conjunction_iff

/-- info: 'Minerva.Intuit.WeightedObserver.logically_reduced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.logically_reduced
