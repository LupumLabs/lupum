import Minerva.Intuit.FiniteFuture
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Range

/-! The actual range of full theories is a canonical logically reduced observer.
The construction specifies mathematical sets; it supplies no executable theory
oracle. Only its exactness direction requires finite source future cones. -/

namespace Minerva.Intuit

open MinervaOrder.Intuitionistic
open MinervaOrder.ResidualReindexing

universe u v a

variable {W : Type u} {V : Type v} {Atom : Type a}
variable [Preorder W] [Preorder V]

abbrev TheoryWorld (M : Model W Atom) := ↥(Set.range (theory M))

def theoryModel (M : Model W Atom) : Model (TheoryWorld M) Atom where
  valuation atom :=
    ⟨{world | Formula.atom atom ∈ (OrderDual.ofDual world).val},
      fun _ _ future truth => future truth⟩

def theoryClassifier (M : Model W Atom) : W →o TheoryWorld M where
  toFun w := ⟨theory M w, ⟨w, rfl⟩⟩
  monotone' _ _ extension := theory_mono M extension

theorem theoryClassifier_surjective (M : Model W Atom) :
    Function.Surjective (theoryClassifier M) := by
  rintro ⟨t, w, representative⟩
  exact ⟨w, Subtype.ext representative⟩

theorem theoryClassifier_uplift (M : Model W Atom)
    (finite : ∀ w : W, (Set.Ici w).Finite) : UpLift (theoryClassifier M) := by
  intro w q included
  obtain ⟨v, representative⟩ := q.property
  change theory M w ⊆ q.val at included
  rw [← representative] at included
  obtain ⟨w', extension, same⟩ :=
    (theory_subset_iff_future_sameTheory M M w v (finite w)).mp included
  exact ⟨w', extension,
    Subtype.ext (((sameTheory_iff_theory_eq M M w' v).mp same).trans representative)⟩

theorem theoryClassifier_atoms (M : Model W Atom) :
    AtomicAgreement M (theoryModel M) (theoryClassifier M) := fun _ _ => Iff.rfl

theorem theoryClassifier_exact (M : Model W Atom)
    (finite : ∀ w : W, (Set.Ici w).Finite) :
    ForcingExact M (theoryModel M) (theoryClassifier M) :=
  forcingExact_of_atoms_uplift M (theoryModel M) (theoryClassifier M)
    (theoryClassifier_atoms M) (theoryClassifier_uplift M finite)

theorem theoryModel_forces_iff_mem (M : Model W Atom)
    (finite : ∀ w : W, (Set.Ici w).Finite) (q : TheoryWorld M) (φ : Formula Atom) :
    (theoryModel M).Forces q φ ↔ φ ∈ q.val := by
  obtain ⟨w, rfl⟩ := theoryClassifier_surjective M q
  exact (theoryClassifier_exact M finite w φ).symm

theorem theoryModel_reduced (M : Model W Atom)
    (finite : ∀ w : W, (Set.Ici w).Finite) : LogicallyReduced (theoryModel M) := by
  intro x y same
  apply Subtype.ext
  ext φ
  exact (theoryModel_forces_iff_mem M finite x φ).symm.trans
    ((same φ).trans (theoryModel_forces_iff_mem M finite y φ))

/-- Exactness alone identifies the source census with the target theories
actually visited by the function. No monotonicity is needed here. -/
theorem theory_range_eq_image_of_exact (M : Model W Atom) (N : Model V Atom)
    (f : W → V) (exact : ForcingExact M N f) :
    Set.range (theory M) = theory N '' Set.range f := by
  ext t
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨f w, ⟨w, rfl⟩, ((sameTheory_iff_theory_eq M N w (f w)).mp (exact w)).symm⟩
  · rintro ⟨v, ⟨w, rfl⟩, rfl⟩
    exact ⟨w, (sameTheory_iff_theory_eq M N w (f w)).mp (exact w)⟩

theorem finite_theory_range_of_exact (M : Model W Atom) (N : Model V Atom)
    [Finite V] (f : W → V) (exact : ForcingExact M N f) :
    (Set.range (theory M)).Finite := by
  rw [theory_range_eq_image_of_exact M N f exact]
  exact (Set.toFinite (Set.range f)).image (theory N)

theorem exact_card_bounds (M : Model W Atom) (N : Model V Atom)
    [Finite V] (f : W → V) (exact : ForcingExact M N f) :
    (Set.range (theory M)).ncard ≤ (Set.range f).ncard ∧
      (Set.range f).ncard ≤ Nat.card V := by
  constructor
  · rw [theory_range_eq_image_of_exact M N f exact]
    exact Set.ncard_image_le (Set.toFinite (Set.range f))
  · simpa using Set.ncard_le_ncard (Set.subset_univ (Set.range f)) (Set.toFinite Set.univ)

theorem theoryWorld_card (M : Model W Atom)
    (finite : (Set.range (theory M)).Finite) :
    Nat.card (TheoryWorld M) = (Set.range (theory M)).ncard := by
  letI := finite.fintype
  rw [Nat.card_eq_fintype_card, Set.fintypeCard_eq_ncard]

theorem theoryClassifier_image_card (M : Model W Atom)
    (finite : (Set.range (theory M)).Finite) :
    (Set.range (theoryClassifier M)).ncard = (Set.range (theory M)).ncard := by
  rw [(theoryClassifier_surjective M).range_eq, Set.ncard_univ]
  exact theoryWorld_card M finite

theorem theoryWorld_card_le_of_exact (M : Model W Atom) (N : Model V Atom)
    [Finite V] (f : W → V) (exact : ForcingExact M N f) :
    Nat.card (TheoryWorld M) ≤ Nat.card V := by
  rw [theoryWorld_card M (finite_theory_range_of_exact M N f exact)]
  exact (exact_card_bounds M N f exact).1.trans (exact_card_bounds M N f exact).2

/-- The carrier universe follows the formula universe, independently of W.
Empty carriers are allowed, and finiteness is evidence rather than enumeration. -/
theorem finite_theory_range_iff_finite_exact_observer (M : Model W Atom)
    (finite : ∀ w : W, (Set.Ici w).Finite) :
    (Set.range (theory M)).Finite ↔
      ∃ (V : Type a) (order : Preorder V),
        letI : Preorder V := order
        ∃ (N : Model V Atom) (f : W →o V), Finite V ∧ ForcingExact M N f := by
  constructor
  · intro census
    exact ⟨TheoryWorld M, inferInstance, theoryModel M, theoryClassifier M,
      census, theoryClassifier_exact M finite⟩
  · rintro ⟨V, order, N, f, finiteV, exact⟩
    letI : Preorder V := order
    letI : Finite V := finiteV
    exact finite_theory_range_of_exact M N f exact

end Minerva.Intuit

/-- info: 'Minerva.Intuit.theoryClassifier_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.theoryClassifier_surjective
/-- info: 'Minerva.Intuit.theoryClassifier_uplift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.theoryClassifier_uplift
/-- info: 'Minerva.Intuit.theoryClassifier_atoms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.theoryClassifier_atoms
/-- info: 'Minerva.Intuit.theoryClassifier_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.theoryClassifier_exact
/-- info: 'Minerva.Intuit.theoryModel_forces_iff_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.theoryModel_forces_iff_mem
/-- info: 'Minerva.Intuit.theoryModel_reduced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.theoryModel_reduced
/-- info: 'Minerva.Intuit.theory_range_eq_image_of_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.theory_range_eq_image_of_exact
/-- info: 'Minerva.Intuit.finite_theory_range_of_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.finite_theory_range_of_exact
/-- info: 'Minerva.Intuit.exact_card_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.exact_card_bounds
/-- info: 'Minerva.Intuit.theoryWorld_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.theoryWorld_card
/-- info: 'Minerva.Intuit.theoryClassifier_image_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.theoryClassifier_image_card
/-- info: 'Minerva.Intuit.finite_theory_range_iff_finite_exact_observer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.finite_theory_range_iff_finite_exact_observer

/-- info: 'Minerva.Intuit.theoryWorld_card_le_of_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.theoryWorld_card_le_of_exact
