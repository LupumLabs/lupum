import Minerva.Intuit.TheoryReduction
import Minerva.Intuit.RootExtension
import Mathlib.Data.Bool.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.DeriveFintype

/-! Controls for mixed separators, root copy/clone/birth, redundant observers,
and finite cones in an infinite carrier. This leaf stays outside the umbrella. -/

namespace Minerva.Intuit.FiniteConeExamples

open MinervaOrder.Intuitionistic
open MinervaOrder.ResidualReindexing
open RootExtension

inductive Three
  | d
  | l
  | p
  deriving DecidableEq, Fintype

private def ThreeAccess : Three → Three → Prop
  | .d, .d => True
  | .l, .l => True
  | .l, .p => True
  | .p, .p => True
  | _, _ => False

instance threePreorder : Preorder Three where
  le := ThreeAccess
  le_refl w := by cases w <;> trivial
  le_trans w v z first second := by
    cases w <;> cases v <;> cases z <;> simp_all [ThreeAccess]

@[simp] private theorem three_le_iff (w v : Three) : w ≤ v ↔ ThreeAccess w v := Iff.rfl

def three : Model Three Unit where
  valuation _ := ⟨{w | OrderDual.ofDual w = .p}, by
    intro x y future truth
    change ThreeAccess x y at future
    change x = .p at truth
    change y = .p
    cases x <;> cases y <;> simp_all [ThreeAccess]⟩

abbrev p : Formula Unit := .atom ()

private theorem p_true : three.Forces .p p := rfl
private theorem d_false : ¬three.Forces .d p := by
  change Three.d ≠ Three.p
  decide
private theorem l_false : ¬three.Forces .l p := by
  change Three.l ≠ Three.p
  decide

private theorem d_neg : three.Forces .d p.neg := by
  intro v future truth
  change ThreeAccess .d v at future
  change v = .p at truth
  cases v <;> simp_all [ThreeAccess]

private theorem l_not_neg : ¬three.Forces .l p.neg :=
  fun forced => forced .p (show ThreeAccess .l .p from trivial) p_true

private theorem l_double_neg : three.Forces .l p.neg.neg := by
  intro v future negative
  apply negative .p ?_ p_true
  change ThreeAccess .l v at future
  change ThreeAccess v .p
  cases v <;> simp_all [ThreeAccess]

private theorem d_not_double_neg : ¬three.Forces .d p.neg.neg :=
  fun forced => forced .d le_rfl d_neg

theorem three_reduced : LogicallyReduced three := by
  intro w v same
  cases w <;> cases v
  · rfl
  · exact False.elim (l_not_neg ((same p.neg).mp d_neg))
  · exact False.elim (d_false ((same p).mpr p_true))
  · exact False.elim (l_not_neg ((same p.neg).mpr d_neg))
  · rfl
  · exact False.elim (l_false ((same p).mpr p_true))
  · exact False.elim (d_false ((same p).mp p_true))
  · exact False.elim (l_false ((same p).mp p_true))
  · rfl

theorem three_theory_count : (Set.range (theory three)).ncard = 3 := by
  have injective : Function.Injective (theory three) := fun w v equal =>
    three_reduced ((sameTheory_iff_theory_eq three three w v).mpr equal)
  rw [Set.ncard_range_of_injective injective, Nat.card_eq_fintype_card]
  decide

theorem three_canonical_observer :
    Nat.card (TheoryWorld three) = 3 ∧
      ForcingExact three (theoryModel three) (theoryClassifier three) := by
  constructor
  · rw [theoryWorld_card three (Set.finite_range _), three_theory_count]
  · exact theoryClassifier_exact three (fun _ => Set.toFinite _)

def copyFutures : UpperSet Three := ⟨{.l, .p}, by
  intro w v future member
  change ThreeAccess w v at future
  cases w <;> cases v <;> simp_all [ThreeAccess]⟩

def cloneFutures : UpperSet Three := ⟨{.p}, by
  intro w v future member
  change ThreeAccess w v at future
  cases w <;> cases v <;> simp_all [ThreeAccess]⟩

def birthFutures : UpperSet Three := ⟨{.d, .p}, by
  intro w v future member
  change ThreeAccess w v at future
  cases w <;> cases v <;> simp_all [ThreeAccess]⟩

def noFutures : UpperSet Three := ⟨∅, by intro _ _ _ member; exact False.elim member⟩

private theorem empty_persistent (U : UpperSet Three) :
    ∀ atom, atom ∈ (∅ : Set Unit) → ∀ w, w ∈ U → three.Forces w (.atom atom) := by
  simp

def copied : Model (World copyFutures) Unit :=
  model three copyFutures ∅ (empty_persistent copyFutures)

def cloned : Model (World cloneFutures) Unit :=
  model three cloneFutures ∅ (empty_persistent cloneFutures)

def born : Model (World birthFutures) Unit :=
  model three birthFutures ∅ (empty_persistent birthFutures)

def terminalClone : Model (World noFutures) Unit :=
  model three noFutures ∅ (empty_persistent noFutures)

theorem copy_l : SameTheory copied three .root .l := by
  apply (root_copy_iff three copyFutures ∅ (empty_persistent copyFutures) .l
    (by simp [copyFutures]) (Set.toFinite _) three_reduced).mpr
  constructor
  · intro atom
    cases atom
    exact iff_of_false (by simp) l_false
  · ext w
    cases w <;> simp [Set.mem_Ici, ThreeAccess, copyFutures]

theorem clone_l : SameTheory cloned three .root .l := by
  apply (root_clone_iff three cloneFutures ∅ (empty_persistent cloneFutures) .l
    (by simp [cloneFutures]) (Set.toFinite _) (Set.toFinite _) three_reduced).mpr
  constructor
  · intro atom
    cases atom
    exact iff_of_false (by simp) l_false
  · ext w
    cases w <;> simp [Set.mem_Ici, ThreeAccess, cloneFutures]

theorem birth_all_old : ∀ u, ¬SameTheory born three .root u := by
  apply (root_birth_iff three birthFutures ∅ (empty_persistent birthFutures)
    (Set.toFinite _) (fun _ => Set.toFinite _) three_reduced).mpr
  intro u candidate
  cases u with
  | d =>
      have impossible := Set.ext_iff.mp candidate.2 Three.p
      simp [Set.mem_Ici, ThreeAccess, birthFutures] at impossible
  | l =>
      have impossible := Set.ext_iff.mp candidate.2 Three.d
      simp [Set.mem_Ici, ThreeAccess, birthFutures] at impossible
  | p =>
      have impossible := Set.ext_iff.mp candidate.2 Three.d
      simp [Set.mem_Ici, ThreeAccess, birthFutures] at impossible

theorem terminal_clone_d : SameTheory terminalClone three .root .d := by
  apply root_sameTheory_of_cone three noFutures ∅ (empty_persistent noFutures) .d
  · intro atom
    cases atom
    exact iff_of_false (by simp) d_false
  · ext w
    cases w <;> simp [Set.mem_Ici, ThreeAccess, noFutures]

theorem atom_mismatch_copy_refused : ¬SameTheory cloned three .root .p := by
  intro same
  exact (same p).mpr p_true

/-- Matching l outside U remains possible even when U is a complete child cone. -/
theorem complete_child_cone_allows_clone :
    (cloneFutures : Set Three) = ⋃ c ∈ ({Three.p} : Set Three), Set.Ici c ∧
      Three.l ∉ cloneFutures ∧ SameTheory cloned three .root .l := by
  refine ⟨?_, by simp [cloneFutures], clone_l⟩
  ext w
  cases w <;> simp [Set.mem_Ici, ThreeAccess, cloneFutures]

theorem mixed_separator_orientations :
    (three.Forces .l p.neg.neg ∧ ¬three.Forces .d p.neg.neg) ∧
      (three.Forces .p p ∧ ¬three.Forces .l p) :=
  ⟨⟨l_double_neg, d_not_double_neg⟩, ⟨p_true, l_false⟩⟩

private theorem born_not_double_neg : ¬born.Forces .root p.neg.neg := by
  intro forced
  apply forced (.old .d)
  · change Three.d ∈ birthFutures
    simp [birthFutures]
  · exact (old_forces_iff three birthFutures ∅ (empty_persistent birthFutures) .d p.neg).mpr
      d_neg

theorem mixed_separator_formula :
    born.Forces .root (.imp p.neg.neg p) ∧ ¬three.Forces .l (.imp p.neg.neg p) := by
  constructor
  · intro x future antecedent
    cases x with
    | root => exact False.elim (born_not_double_neg antecedent)
    | old w =>
        cases w with
        | d =>
            exact False.elim (d_not_double_neg
              ((old_forces_iff three birthFutures ∅ (empty_persistent birthFutures) .d
                p.neg.neg).mp antecedent))
        | l =>
            change Three.l ∈ birthFutures at future
            simp [birthFutures] at future
        | p =>
            exact (old_forces_iff three birthFutures ∅ (empty_persistent birthFutures) .p p).mpr
              p_true
  · intro forced
    exact l_false (three.modus_ponens forced l_double_neg)

theorem finite_separator_finds_mixed_example :
    ∃ φ, born.Forces .root φ ∧ ¬three.Forces .l φ := by
  apply finite_future_separator born three .root .l
    (finite_root_cone birthFutures (Set.toFinite _))
  intro x future same
  cases x with
  | root => exact birth_all_old .l same
  | old w =>
      have equal : w = .l := three_reduced (fun φ =>
        (old_forces_iff three birthFutures ∅ (empty_persistent birthFutures) w φ).symm.trans
          (same φ))
      subst w
      change Three.l ∈ birthFutures at future
      simp [birthFutures] at future

def singleton : Model Unit Unit where
  valuation _ := ⊤

def singletonCollapse : Bool →o Unit where
  toFun _ := ()
  monotone' _ _ _ := le_rfl

private theorem singletonCollapse_uplift : UpLift singletonCollapse := by
  intro x y _
  cases y
  exact ⟨x, le_rfl, rfl⟩

def redundant : Model Bool Unit := singleton.pullback singletonCollapse

def omitFuture : Unit →o Bool where
  toFun _ := false
  monotone' _ _ _ := le_rfl

theorem redundant_exact : ForcingExact singleton redundant omitFuture := by
  intro w φ
  cases w
  exact (singleton.forces_pullback_iff singletonCollapse singletonCollapse_uplift φ false).symm

theorem redundant_no_uplift : ¬UpLift omitFuture := by
  intro lifts
  obtain ⟨w, _, impossible⟩ := lifts (show omitFuture () ≤ true by decide)
  change false = true at impossible
  cases impossible

theorem redundant_not_reduced : ¬LogicallyReduced redundant := by
  intro reduced
  have same : SameTheory redundant redundant false true := fun φ =>
    (singleton.forces_pullback_iff singletonCollapse singletonCollapse_uplift φ false).trans
      (singleton.forces_pullback_iff singletonCollapse singletonCollapse_uplift φ true).symm
  have impossible : false = true := reduced same
  cases impossible

theorem dual_nat_finite_cones (n : OrderDual Nat) : (Set.Ici n).Finite := Set.finite_Ici n

theorem dual_nat_infinite : Infinite (OrderDual Nat) := by
  change Infinite Nat
  infer_instance

theorem dual_nat_classifier_exact {Atom : Type*} (M : Model (OrderDual Nat) Atom) :
    ForcingExact M (theoryModel M) (theoryClassifier M) :=
  theoryClassifier_exact M dual_nat_finite_cones

/-- The atomless case does not require finite frames or a nonempty atom type. -/
theorem empty_atoms_sameTheory {W V : Type*} [Preorder W] [Preorder V]
    (M : Model W Empty) (N : Model V Empty) (w : W) (v : V) : SameTheory M N w v := by
  intro φ
  induction φ generalizing w v with
  | atom atom => exact isEmptyElim atom
  | bot => exact Iff.rfl
  | and φ ψ ihφ ihψ => exact and_congr (ihφ w v) (ihψ w v)
  | or φ ψ ihφ ihψ => exact or_congr (ihφ w v) (ihψ w v)
  | imp φ ψ ihφ ihψ =>
      constructor
      · intro forced z _ antecedent
        exact (ihψ w z).mp (forced w le_rfl ((ihφ w z).mpr antecedent))
      · intro forced z _ antecedent
        exact (ihψ z v).mpr (forced v le_rfl ((ihφ z v).mp antecedent))

theorem empty_atom_fold_values {W : Type*} [Preorder W] (M : Model W Empty) (w : W) :
    M.Forces w Formula.top ∧ ¬M.Forces w Formula.bot := ⟨M.forces_top w, id⟩

def emptyModel : Model (Fin 0) Empty where
  valuation atom := isEmptyElim atom

theorem empty_source_theory_range : Set.range (theory emptyModel) = ∅ := by
  ext t
  constructor
  · rintro ⟨w, _⟩
    exact Fin.elim0 w
  · intro impossible
    exact False.elim impossible

theorem fin_zero_observer_exact : ForcingExact emptyModel emptyModel OrderHom.id :=
  fun _ _ => Iff.rfl

theorem empty_canonical_card : Nat.card (TheoryWorld emptyModel) = 0 := by
  rw [theoryWorld_card emptyModel (Set.finite_range _), empty_source_theory_range]
  simp

theorem higher_source_universe_observer (M : Model (ULift.{1} Unit) Unit) :
    ∃ (V : Type) (order : Preorder V),
      letI : Preorder V := order
      ∃ (N : Model V Unit) (f : ULift.{1} Unit →o V), Finite V ∧ ForcingExact M N f := by
  exact (finite_theory_range_iff_finite_exact_observer M (fun _ => Set.toFinite _)).mp
    (Set.finite_range _)

end Minerva.Intuit.FiniteConeExamples

/-- info: 'Minerva.Intuit.FiniteConeExamples.three_reduced' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.FiniteConeExamples.three_reduced
/-- info: 'Minerva.Intuit.FiniteConeExamples.three_theory_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.FiniteConeExamples.three_theory_count
/-- info: 'Minerva.Intuit.FiniteConeExamples.three_canonical_observer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.FiniteConeExamples.three_canonical_observer
/-- info: 'Minerva.Intuit.FiniteConeExamples.copy_l' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.FiniteConeExamples.copy_l
/-- info: 'Minerva.Intuit.FiniteConeExamples.clone_l' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.FiniteConeExamples.clone_l
/-- info: 'Minerva.Intuit.FiniteConeExamples.birth_all_old' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.FiniteConeExamples.birth_all_old
/-- info: 'Minerva.Intuit.FiniteConeExamples.terminal_clone_d' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.FiniteConeExamples.terminal_clone_d
/-- info: 'Minerva.Intuit.FiniteConeExamples.atom_mismatch_copy_refused' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.FiniteConeExamples.atom_mismatch_copy_refused
/-- info: 'Minerva.Intuit.FiniteConeExamples.complete_child_cone_allows_clone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.FiniteConeExamples.complete_child_cone_allows_clone
/-- info: 'Minerva.Intuit.FiniteConeExamples.mixed_separator_orientations' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.FiniteConeExamples.mixed_separator_orientations
/-- info: 'Minerva.Intuit.FiniteConeExamples.mixed_separator_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.FiniteConeExamples.mixed_separator_formula
/-- info: 'Minerva.Intuit.FiniteConeExamples.finite_separator_finds_mixed_example' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.FiniteConeExamples.finite_separator_finds_mixed_example
/-- info: 'Minerva.Intuit.FiniteConeExamples.redundant_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.FiniteConeExamples.redundant_exact
/-- info: 'Minerva.Intuit.FiniteConeExamples.redundant_no_uplift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.FiniteConeExamples.redundant_no_uplift
/-- info: 'Minerva.Intuit.FiniteConeExamples.redundant_not_reduced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.FiniteConeExamples.redundant_not_reduced
/-- info: 'Minerva.Intuit.FiniteConeExamples.dual_nat_finite_cones' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.FiniteConeExamples.dual_nat_finite_cones
/-- info: 'Minerva.Intuit.FiniteConeExamples.dual_nat_infinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.FiniteConeExamples.dual_nat_infinite
/-- info: 'Minerva.Intuit.FiniteConeExamples.dual_nat_classifier_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.FiniteConeExamples.dual_nat_classifier_exact
/-- info: 'Minerva.Intuit.FiniteConeExamples.empty_atoms_sameTheory' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.FiniteConeExamples.empty_atoms_sameTheory
/-- info: 'Minerva.Intuit.FiniteConeExamples.empty_atom_fold_values' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.FiniteConeExamples.empty_atom_fold_values
/-- info: 'Minerva.Intuit.FiniteConeExamples.empty_source_theory_range' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.FiniteConeExamples.empty_source_theory_range
/-- info: 'Minerva.Intuit.FiniteConeExamples.fin_zero_observer_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.FiniteConeExamples.fin_zero_observer_exact
/-- info: 'Minerva.Intuit.FiniteConeExamples.empty_canonical_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.FiniteConeExamples.empty_canonical_card
/-- info: 'Minerva.Intuit.FiniteConeExamples.higher_source_universe_observer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.FiniteConeExamples.higher_source_universe_observer
