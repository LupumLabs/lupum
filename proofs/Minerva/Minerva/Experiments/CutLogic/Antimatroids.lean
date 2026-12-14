import Minerva.Experiments.CutLogic.Cuts

/-!
# Cut lattices among antimatroids, and the antimatroid `A0`

The question. The brief orders its frame classes by inclusion: every finite cut lattice is an
antimatroid, so `Log(F2) ⊆ Log(F1)` and `Log(F3j) ⊆ Log(F3d)`, and every cut frame is
isomorphic to a punctured cut frame, so `Log(F3d) ⊆ Log(F1)`. This module proves these
inclusions and fixes the brief's antimatroid `A0`, the disjunctive enabling `e needs a or b`,
which is not closed under intersection.

What the module owns:

* `cutFamily E`, for a poset `E` with a `Fintype` enumeration, decidable equality and a
  decidable order: the cuts of `E` as a family of finite sets, the ideals of
  `MinervaOrder.FloorFamily`, whose members are exactly the finite lower sets
  (`mem_cutFamily`); it is a rooted antimatroid (`cutFamily_rooted`, `cutFamily_antimatroid`)
  with union `E` (`carrier_cutFamily`) and at least two members when `E` is nonempty
  (`two_le_card_cutFamily`);
* under the same hypotheses, `cutFamilyIso : LowerSet E ≃o Feasible (cutFamily E)`, preserving
  the events of each cut (`coe_cutFamilyIso`), and its punctured form `puncturedCutFamilyIso`;
* `withTopIso`: for every preorder `E`, adding a greatest event `x` gives
  `J(E + x) - {E + x} ≃ J(E)`;
* the inclusions `antimatroidLogic_subset_cutLogic`,
  `puncturedAntimatroidLogic_subset_puncturedCutLogic` and
  `puncturedCutLogic_subset_cutLogic`;
* `A0`, the family `disjunctive` of `MinervaOrder.FloorFamily` on `Fin 3` with `a = 0`,
  `b = 1`, `e = 2`, that is `{∅, {a}, {b}, {a,b}, {a,e}, {b,e}, {a,b,e}}` (`a0_eq`): a rooted
  antimatroid (`a0_rooted`, `a0_antimatroid`) with seven members (`a0_card`) and union
  `{a,b,e}` (`carrier_a0`) that is not closed under intersection (`a0_not_interClosed`), while
  every family of ideals is (`FloorFamily.ideals_interClosed`).

Reused, not owned: `disjunctive`, `ideals`, `ideals_rooted`, `ideals_accessible`,
`ideals_unionClosed` and the decidable grades of `MinervaOrder.FloorFamily`.
-/

namespace Minerva.Experiments.CutLogic

open MinervaOrder.Intuitionistic MinervaOrder.FloorFamily

universe u

section CutFamily

variable (E : Type u) [PartialOrder E] [Fintype E] [DecidableEq E] [DecidableLE E]

/-- The cuts of a finite history as a family of finite sets. -/
def cutFamily : Family E := ideals (· ≤ ·) Finset.univ

variable {E}

theorem mem_cutFamily {X : Finset E} : X ∈ cutFamily E ↔ IsLowerSet (X : Set E) := by
  rw [cutFamily, mem_ideals]
  constructor
  · rintro ⟨-, closed⟩ a b below member
    exact closed a member b (Finset.mem_univ b) below
  · exact fun lower => ⟨Finset.subset_univ X, fun e member d _ below => lower below member⟩

theorem cutFamily_rooted : Rooted (cutFamily E) := ideals_rooted _ _

theorem cutFamily_antimatroid : Antimatroid (cutFamily E) :=
  ⟨ideals_accessible _, ideals_unionClosed _ _⟩

theorem univ_mem_cutFamily : Finset.univ ∈ cutFamily E :=
  mem_cutFamily.mpr (by simpa using isLowerSet_univ)

theorem carrier_cutFamily : carrier (cutFamily E) = Finset.univ :=
  le_antisymm (Finset.subset_univ _) (Finset.le_sup (f := id) univ_mem_cutFamily)

theorem two_le_card_cutFamily [Nonempty E] : 2 ≤ (cutFamily E).card :=
  Finset.one_lt_card.mpr ⟨∅, cutFamily_rooted, Finset.univ, univ_mem_cutFamily,
    Finset.univ_nonempty.ne_empty.symm⟩

open Classical in
/-- A cut of a finite history is the same as a member of its cut family. -/
noncomputable def cutFamilyIso : LowerSet E ≃o Feasible (cutFamily E) where
  toFun X := ⟨Finset.univ.filter (· ∈ X), mem_cutFamily.mpr fun a b below member => by
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at member ⊢
    exact X.lower below member⟩
  invFun Y := ⟨(Y.1 : Set E), mem_cutFamily.mp Y.2⟩
  left_inv X := by
    ext e
    simp
  right_inv Y := by
    ext e
    simp
  map_rel_iff' {X Y} := by
    change Finset.univ.filter (· ∈ X) ⊆ Finset.univ.filter (· ∈ Y) ↔ X ≤ Y
    constructor
    · intro included e member
      simpa using included (Finset.mem_filter.mpr ⟨Finset.mem_univ e, member⟩)
    · intro included e member
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at member ⊢
      exact included member

/-- The isomorphism keeps the events of every cut. -/
theorem coe_cutFamilyIso (X : LowerSet E) : ((cutFamilyIso X).1 : Set E) = X := by
  ext e
  simp [cutFamilyIso]

theorem cutFamilyIso_top : cutFamilyIso (⊤ : LowerSet E) = ⟨Finset.univ, univ_mem_cutFamily⟩ :=
  Subtype.ext (Finset.coe_injective (by rw [coe_cutFamilyIso]; simp))

theorem cutFamilyIso_val_ne_univ {X : LowerSet E} (proper : X ≠ ⊤) :
    (cutFamilyIso X).1 ≠ Finset.univ := fun equal =>
  proper (cutFamilyIso.injective (by rw [cutFamilyIso_top]; exact Subtype.ext equal))

/-- `J(E) - {E}` is the punctured frame of the cut family. -/
noncomputable def puncturedCutFamilyIso :
    Punctured (LowerSet E) ≃o FeasiblePunctured (cutFamily E) where
  toFun X := ⟨(cutFamilyIso X.1).1, (cutFamilyIso X.1).2, by
    rw [carrier_cutFamily]
    exact cutFamilyIso_val_ne_univ X.2⟩
  invFun Y := ⟨cutFamilyIso.symm ⟨Y.1, Y.2.1⟩, fun equal => by
    have image := congrArg (fun X => (cutFamilyIso X).1) equal
    simp only [OrderIso.apply_symm_apply, cutFamilyIso_top] at image
    exact Y.2.2 (image.trans carrier_cutFamily.symm)⟩
  left_inv X := Subtype.ext (by simp)
  right_inv Y := Subtype.ext (by simp)
  map_rel_iff' {X Y} := cutFamilyIso.le_iff_le (x := X.1) (y := Y.1)

end CutFamily

section WithTop

variable {E : Type u} [Preorder E]

/-- Adding a greatest event: the proper cuts of `E + x` are the cuts of `E`. -/
def withTopIso : Punctured (LowerSet (WithTop E)) ≃o LowerSet E where
  toFun X := ⟨(↑) ⁻¹' (X.1 : Set (WithTop E)), fun _ _ below member =>
    X.1.lower (WithTop.coe_le_coe.mpr below) member⟩
  invFun Y := ⟨⟨(↑) '' (Y : Set E), by
      rintro x y below ⟨a, member, rfl⟩
      induction y using WithTop.recTopCoe with
      | top => exact absurd below (WithTop.not_top_le_coe a)
      | coe b => exact ⟨b, Y.lower (WithTop.coe_le_coe.mp below) member, rfl⟩⟩,
    ne_top_of_not_mem (e := ⊤) (by simp)⟩
  left_inv X := by
    refine Subtype.ext (SetLike.coe_injective (Set.ext fun x => ?_))
    induction x using WithTop.recTopCoe with
    | top =>
      simp only [SetLike.mem_coe]
      refine ⟨fun ⟨_, _, equal⟩ => absurd equal WithTop.coe_ne_top, fun member => ?_⟩
      exact absurd (top_unique fun y _ => X.1.lower le_top member) X.2
    | coe a => simp
  right_inv Y := by
    ext a
    simp
  map_rel_iff' {X Y} := by
    change ((↑) : E → WithTop E) ⁻¹' (X.1 : Set (WithTop E)) ⊆
      ((↑) : E → WithTop E) ⁻¹' (Y.1 : Set (WithTop E)) ↔ X.1 ≤ Y.1
    refine ⟨fun included x member => ?_, fun included a member => included member⟩
    induction x using WithTop.recTopCoe with
    | top => exact absurd (top_unique fun y _ => X.1.lower le_top member) X.2
    | coe a => exact included member

end WithTop

section Inclusions

variable (Atom : Type*)

/-- `Log(F2) ⊆ Log(F1)`: every finite cut lattice is a rooted antimatroid. -/
theorem antimatroidLogic_subset_cutLogic : antimatroidLogic Atom ⊆ cutLogic Atom := by
  classical
  intro φ valid E _ _
  haveI := Fintype.ofFinite E
  exact (valid_congr_orderIso cutFamilyIso).mpr
    (valid E (cutFamily E) cutFamily_rooted cutFamily_antimatroid)

/-- `Log(F3j) ⊆ Log(F3d)`: the punctured cut lattice of a finite nonempty poset is a punctured
rooted antimatroid with at least two members. -/
theorem puncturedAntimatroidLogic_subset_puncturedCutLogic :
    puncturedAntimatroidLogic Atom ⊆ puncturedCutLogic Atom := by
  classical
  intro φ valid E _ _ _
  haveI := Fintype.ofFinite E
  exact (valid_congr_orderIso puncturedCutFamilyIso).mpr
    (valid E (cutFamily E) cutFamily_rooted cutFamily_antimatroid two_le_card_cutFamily)

/-- `Log(F3d) ⊆ Log(F1)`: `J(E)` is `J(E + x) - {E + x}` for a new greatest event `x`. -/
theorem puncturedCutLogic_subset_cutLogic : puncturedCutLogic Atom ⊆ cutLogic Atom := by
  intro φ valid E _ _
  haveI : Finite (WithTop E) := inferInstanceAs (Finite (Option E))
  exact (valid_congr_orderIso withTopIso).mp (valid (WithTop E) ⟨⊤⟩)

end Inclusions

section A0

/-- The antimatroid where `e = 2` needs `a = 0` or `b = 1`: the disjunctive family of
`MinervaOrder.FloorFamily`. -/
abbrev A0 : Family (Fin 3) := disjunctive

/-- The seven feasible sets of `A0`. -/
theorem a0_eq : A0 = {∅, {0}, {1}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} := by decide

theorem a0_rooted : Rooted A0 := by decide

theorem a0_antimatroid : Antimatroid A0 := by decide

theorem a0_card : A0.card = 7 := by decide

theorem carrier_a0 : carrier A0 = {0, 1, 2} := by decide

/-- `{a,e} ∩ {b,e} = {e}` is not feasible, so `A0` is not closed under intersection. -/
theorem a0_not_interClosed : ¬InterClosed A0 := by decide

end A0

end Minerva.Experiments.CutLogic

/-- info: 'Minerva.Experiments.CutLogic.mem_cutFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.mem_cutFamily

/-- info: 'Minerva.Experiments.CutLogic.cutFamily_rooted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.cutFamily_rooted

/-- info: 'Minerva.Experiments.CutLogic.cutFamily_antimatroid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.cutFamily_antimatroid

/-- info: 'Minerva.Experiments.CutLogic.univ_mem_cutFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.univ_mem_cutFamily

/-- info: 'Minerva.Experiments.CutLogic.carrier_cutFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.carrier_cutFamily

/-- info: 'Minerva.Experiments.CutLogic.two_le_card_cutFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.two_le_card_cutFamily

/-- info: 'Minerva.Experiments.CutLogic.coe_cutFamilyIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.coe_cutFamilyIso

/-- info: 'Minerva.Experiments.CutLogic.cutFamilyIso_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.cutFamilyIso_top

/-- info: 'Minerva.Experiments.CutLogic.cutFamilyIso_val_ne_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.cutFamilyIso_val_ne_univ

/-- info: 'Minerva.Experiments.CutLogic.antimatroidLogic_subset_cutLogic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.antimatroidLogic_subset_cutLogic

/-- info: 'Minerva.Experiments.CutLogic.puncturedAntimatroidLogic_subset_puncturedCutLogic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.puncturedAntimatroidLogic_subset_puncturedCutLogic

/-- info: 'Minerva.Experiments.CutLogic.puncturedCutLogic_subset_cutLogic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.puncturedCutLogic_subset_cutLogic

/-- info: 'Minerva.Experiments.CutLogic.a0_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.a0_eq

/-- info: 'Minerva.Experiments.CutLogic.a0_rooted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.a0_rooted

/-- info: 'Minerva.Experiments.CutLogic.a0_antimatroid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.a0_antimatroid

/-- info: 'Minerva.Experiments.CutLogic.a0_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.a0_card

/-- info: 'Minerva.Experiments.CutLogic.carrier_a0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.carrier_a0

/-- info: 'Minerva.Experiments.CutLogic.a0_not_interClosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.a0_not_interClosed
