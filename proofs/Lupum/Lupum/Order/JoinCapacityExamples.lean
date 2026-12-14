import Lupum.Order.JoinPolicy
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi

/-!
# Checking pair joins can underestimate successful width

The six atoms of the `pair_triple_counterexample.json` give fourteen pair
joins of width six. The full successful image has twenty-two points of width
seven. The extra point in the antichain requires three atoms. For the eight-atom witness
in `positive_certificates.json`, the nine pair joins form a closed image of
width five. All images are computed from the atoms, so repeated outputs are
counted only once.
-/

namespace Lupum.Order.JoinCapacity.Examples

abbrev Triple := Fin 3 → ℕ

local instance : DecidableLE Triple :=
  fun a b => inferInstanceAs (Decidable (∀ c, a c ≤ b c))

/-- Only joins of two distinct atoms. -/
def pairJoins (X : Finset Triple) : Finset Triple :=
  (X.powersetCard 2).image (·.sup id)

/-- All reachable successes for threshold two. -/
def successJoins (X : Finset Triple) : Finset Triple :=
  (X.powerset.filter fun S => 2 ≤ S.card).image (·.sup id)

private theorem antichain {P : Type*} [Preorder P] {A : Finset P}
    (test : ∀ a ∈ A, ∀ b ∈ A, a ≤ b → a = b) : IsAntichain (· ≤ ·) (A : Set P) :=
  fun a ha b hb hne hab => hne (test a ha b hb hab)

private theorem exceeds {Y : Finset Triple} {w : ℕ} (A : Finset Triple)
    (sub : A ⊆ Y) (test : ∀ a ∈ A, ∀ b ∈ A, a ≤ b → a = b) (size : w < A.card) :
    ¬ WidthAtMost Y w :=
  fun h => size.not_ge (h A sub (antichain test))

private theorem exact_threshold {X : Finset Triple}
    (empty : (⊥ : Triple) ∉ successJoins X) (one : ∀ a ∈ X, a ∉ successJoins X) :
    ∀ S ∈ X.powerset, S.sup id ∈ successJoins X ↔ 2 ≤ S.card := by
  intro S hS
  refine ⟨fun hit => ?_, fun two => Finset.mem_image.mpr ⟨S, Finset.mem_filter.mpr ⟨hS, two⟩, rfl⟩⟩
  by_contra small
  have cases : S.card = 0 ∨ S.card = 1 := by omega
  rcases cases with zero | single
  · rw [Finset.card_eq_zero.mp zero, Finset.sup_empty] at hit
    exact empty hit
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp single
    rw [Finset.sup_singleton] at hit
    exact one a (Finset.mem_powerset.mp hS (Finset.mem_singleton_self _)) hit

def sixAtoms : Finset Triple :=
  {![3,0,0], ![1,1,2], ![1,0,4], ![2,0,1], ![0,1,3], ![1,2,1]}

private def sixPairs : Finset Triple :=
  {![1,1,4], ![1,2,3], ![2,1,3], ![3,0,4], ![3,1,2], ![3,2,1]}

/-- A three-element support for the point missing from the pair image. -/
theorem third_atom_needed :
    let S : Finset Triple := {![1,1,2], ![2,0,1], ![1,2,1]}
    S ⊆ sixAtoms ∧ S.card = 3 ∧ S.sup id = ![2,2,2] ∧ ![2,2,2] ∉ pairJoins sixAtoms := by
  decide

-- The seven chains in the full cover. On pair joins alone, chain 5 reduces
-- to (2,2,1), which can share a color with (3,2,1) in chain 6.
private def color (x : Triple) : Fin 7 :=
  match x 0, x 1, x 2 with
  | 1, 1, _ | _, 2, 4 => 0
  | 1, 2, _ | _, 2, 3 => 1
  | _, 0, 4 => 2
  | 2, 1, _ | 3, 1, 4 => 3
  | 3, 2, 1 => 6
  | _, 2, _ => 5
  | _, _, _ => 4

private def pairColor (x : Triple) : Fin 6 :=
  ⟨min (color x).val 5, Nat.lt_succ_of_le (min_le_right ..)⟩

/-- The exact threshold decoder has width seven. Testing pairs gives only six. -/
theorem pair_test_fails :
    sixAtoms.card = 6 ∧ IsAntichain (· ≤ ·) (sixAtoms : Set Triple) ∧
    (∀ S ∈ sixAtoms.powerset, S.sup id ∈ successJoins sixAtoms ↔ 2 ≤ S.card) ∧
    (pairJoins sixAtoms).card = 14 ∧ WidthAtMost (pairJoins sixAtoms) 6 ∧
    ¬ WidthAtMost (pairJoins sixAtoms) 5 ∧
    (successJoins sixAtoms).card = 22 ∧ WidthAtMost (successJoins sixAtoms) 7 ∧
    ¬ WidthAtMost (successJoins sixAtoms) 6 := by
  refine ⟨by decide, antichain (by decide), exact_threshold (by decide) (by decide),
    by decide, ?_, ?_, by decide, ?_, ?_⟩
  · simpa using width_of_cover (Y := pairJoins sixAtoms) pairColor (by decide)
  · exact exceeds sixPairs (by decide) (by decide) (by decide)
  · simpa using width_of_cover (Y := successJoins sixAtoms) color (by decide)
  · exact exceeds (insert ![2,2,2] sixPairs) (by decide) (by decide) (by decide)

/-- Four incomparable atoms in three registers attain successful width two. -/
theorem four_atoms_width_two :
    let X : Finset Triple := {![0,1,2], ![1,0,2], ![1,1,1], ![1,2,0]}
    X.card = 4 ∧ IsAntichain (· ≤ ·) (X : Set Triple) ∧
    (∀ S ∈ X.powerset, S.sup id ∈ successJoins X ↔ 2 ≤ S.card) ∧
    WidthAtMost (successJoins X) 2 ∧ ¬ WidthAtMost (successJoins X) 1 := by
  intro X
  refine ⟨by decide, antichain (by decide), exact_threshold (by decide) (by decide), ?_, ?_⟩
  · simpa using width_of_cover (Y := successJoins X) (fun x => decide (x 2 = 1)) (by decide)
  · exact exceeds {![1,1,2], ![1,2,1]} (by decide) (by decide) (by decide)

-- A pair cover suffices if adjoining any one generator preserves the pair image.
private theorem success_eq_pairs {X : Finset Triple}
    (closed : ∀ a ∈ X, ∀ b ∈ pairJoins X, a ⊔ b ∈ pairJoins X) :
    successJoins X = pairJoins X := by
  apply Finset.Subset.antisymm
  · intro y hy
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨sub, card⟩ := Finset.mem_filter.mp hS
    rw [Finset.mem_powerset] at sub
    clear hS hy
    induction S using Finset.induction_on with
    | empty => simp at card
    | @insert a S ha ih =>
      by_cases two : 2 ≤ S.card
      · rw [Finset.sup_insert]
        obtain ⟨haX, hSX⟩ := Finset.insert_subset_iff.mp sub
        exact closed a haX _ (ih hSX two)
      · rw [Finset.card_insert_of_notMem ha] at card
        exact Finset.mem_image.mpr ⟨_, Finset.mem_powersetCard.mpr
          ⟨sub, by rw [Finset.card_insert_of_notMem ha]; omega⟩, rfl⟩
  · intro y hy
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨sub, card⟩ := Finset.mem_powersetCard.mp hS
    exact Finset.mem_image.mpr ⟨S, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr sub, card.ge⟩, rfl⟩

def eightAtoms : Finset Triple :=
  {![3,3,0], ![3,2,1], ![3,1,2], ![3,0,3], ![2,3,1], ![2,2,2], ![2,1,3], ![1,3,2]}

private def fiveColors (x : Triple) : Fin 5 :=
  match x 0, x 1, x 2 with
  | 3, 1, 3 | 3, 2, 3 => 2
  | _, _, 3 => 0
  | _, 3, 2 => 1
  | 3, 2, 2 => 3
  | _, _, _ => 4

/-- Eight incomparable triples attain width five on the full threshold-two image. -/
theorem eight_atoms_width_five :
    eightAtoms.card = 8 ∧ IsAntichain (· ≤ ·) (eightAtoms : Set Triple) ∧
    (∀ S ∈ eightAtoms.powerset, S.sup id ∈ successJoins eightAtoms ↔ 2 ≤ S.card) ∧
    (successJoins eightAtoms).card = 9 ∧ WidthAtMost (successJoins eightAtoms) 5 ∧
    ¬ WidthAtMost (successJoins eightAtoms) 4 := by
  have eq := success_eq_pairs (X := eightAtoms) (by decide)
  refine ⟨by decide, antichain (by decide),
    exact_threshold (by rw [eq]; decide) (by rw [eq]; decide), ?_⟩
  rw [eq]
  refine ⟨by decide, ?_, ?_⟩
  · simpa using width_of_cover (Y := pairJoins eightAtoms) fiveColors (by decide)
  · exact exceeds {![2,2,3], ![2,3,2], ![3,1,3], ![3,2,2], ![3,3,1]}
      (by decide) (by decide) (by decide)

/-- Refining ties preserves every strict comparison in each column but can
increase successful width from one to three. -/
theorem tie_breaking :
    let x : Fin 3 → Triple := ![![0,1,1], ![1,0,1], ![1,1,0]]
    let y : Fin 3 → Triple := ![![0,2,1], ![1,0,2], ![2,1,0]]
    (∀ i j c, x i c < x j c → y i c < y j c) ∧
    (∀ i j c, i ≠ j → y i c ≠ y j c) ∧
    successJoins (Finset.univ.image x) = {![1,1,1]} ∧
    WidthAtMost (successJoins (Finset.univ.image x)) 1 ∧
    WidthAtMost (successJoins (Finset.univ.image y)) 3 ∧
    ¬ WidthAtMost (successJoins (Finset.univ.image y)) 2 := by
  intro x y
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_⟩
  · simpa using width_of_cover (Y := successJoins (Finset.univ.image x))
      (fun _ => (0 : Fin 1)) (by decide)
  · simpa using width_of_cover (Y := successJoins (Finset.univ.image y))
      (fun z => if z 0 = 1 then (0 : Fin 3) else if z 1 = 1 then 1 else 2) (by decide)
  · exact exceeds {![1,2,2], ![2,2,1], ![2,1,2]} (by decide) (by decide) (by decide)

end Lupum.Order.JoinCapacity.Examples

/-- info: 'Lupum.Order.JoinCapacity.Examples.third_atom_needed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.JoinCapacity.Examples.third_atom_needed

/-- info: 'Lupum.Order.JoinCapacity.Examples.pair_test_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.JoinCapacity.Examples.pair_test_fails

/-- info: 'Lupum.Order.JoinCapacity.Examples.four_atoms_width_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.JoinCapacity.Examples.four_atoms_width_two

/-- info: 'Lupum.Order.JoinCapacity.Examples.eight_atoms_width_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.JoinCapacity.Examples.eight_atoms_width_five

/-- info: 'Lupum.Order.JoinCapacity.Examples.tie_breaking' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.JoinCapacity.Examples.tie_breaking
