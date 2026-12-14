import Minerva.Experiments.CutLogic.Filtration
import Mathlib.Data.Sum.Order

/-!
# Unbounded futures have the logic of finite cut frames

The question. Do the frames of finite cuts of countably infinite histories
whose events have finitely many predecessors (F4) validate exactly `Log(F1)`?

What the module owns:

* the projection: for every finite preorder `E` and every preorder `P`, reading off the events
  of `E` is a surjective p-morphism from the finite cuts of `E ⊕ P` onto `J(E)`
  (`isImage_finiteCuts_sum`). A cut of `E` lifts over a finite cut `X` by adding its events
  to `X`, which stays a finite cut because no event of `P` is related to one of `E`;
* `finiteCutLogic_subset_cutLogic`: `Log(F4) ⊆ Log(F1)`, padding `E` with the chain `ℕ`. One
  infinite chain is enough as padding; an infinite antichain works the same way;
* `cutLogic_subset_finiteCutLogic` and `finiteCutLogic_eq_cutLogic`: for atoms in `Type`,
  `Log(F4) = Log(F1)`. The inclusion into `Log(F4)` is the filtration of `Filtration`, since
  finite cuts are directed; it needs no completeness theorem;
* the control: a single infinite chain is not enough as a history. The finite cuts of `ℕ` form
  an F4 frame on which linearity `(p → q) ∨ (q → p)` is valid for all formulas
  (`valid_linearity_finiteCuts_nat`), while for two distinct atoms linearity is not in
  `Log(F1)` (`linearity_not_mem_cutLogic`), so the logic of one F4 frame can be strictly larger
  than `Log(F4)` (`finiteCuts_nat_validates_outside_finiteCutLogic`).
-/

namespace Minerva.Experiments.CutLogic

open MinervaOrder.Intuitionistic MinervaOrder.ResidualReindexing

universe u v a

section Projection

variable {E : Type u} [Preorder E] {P : Type v} [Preorder P]

/-- The events of `E` in a cut of `E ⊕ P`. -/
def inlPart (X : LowerSet (E ⊕ P)) : LowerSet E :=
  ⟨Sum.inl ⁻¹' (X : Set (E ⊕ P)), X.lower.preimage Sum.inl_mono⟩

/-- A cut of `E` as a cut of `E ⊕ P`. -/
def inlCut (Y : LowerSet E) : LowerSet (E ⊕ P) :=
  ⟨Sum.inl '' (Y : Set E), by
    rintro x y below ⟨e, member, rfl⟩
    cases y with
    | inl d => exact ⟨d, Y.lower (Sum.inl_le_inl_iff.mp below) member, rfl⟩
    | inr d => exact absurd below Sum.not_inr_le_inl⟩

theorem inlPart_inlCut (Y : LowerSet E) : inlPart (inlCut Y : LowerSet (E ⊕ P)) = Y := by
  ext e
  simp [inlPart, inlCut]

/-- The projection of the finite cuts of `E ⊕ P` onto the cuts of `E`. -/
def inlProjection : FiniteCuts (E ⊕ P) →o LowerSet E :=
  ⟨fun X => inlPart X.1, fun _ _ le _ member => le member⟩

/-- For finite `E`, the projection is a surjective p-morphism. -/
theorem isImage_finiteCuts_sum [Finite E] : IsImage (FiniteCuts (E ⊕ P)) (LowerSet E) := by
  have finite : ∀ Y : LowerSet E, ((inlCut Y : LowerSet (E ⊕ P)) : Set (E ⊕ P)).Finite :=
    fun Y => (Set.toFinite (Y : Set E)).image _
  refine ⟨inlProjection, fun X Y below => ?_, fun Y => ⟨⟨inlCut Y, finite Y⟩, inlPart_inlCut Y⟩⟩
  refine ⟨⟨X.1 ⊔ inlCut Y, ?_⟩, le_sup_left (a := X.1), ?_⟩
  · rw [LowerSet.coe_sup]
    exact X.2.union (finite Y)
  · ext e
    change Sum.inl e ∈ X.1 ⊔ inlCut Y ↔ e ∈ Y
    rw [LowerSet.mem_sup_iff]
    refine ⟨fun member => member.elim (fun inX => below inX) fun ⟨d, inY, equal⟩ => ?_,
      fun inY => Or.inr ⟨e, inY, rfl⟩⟩
    rwa [← Sum.inl_injective equal]

end Projection

/-- Each event of `E ⊕ ℕ` has finitely many predecessors when `E` is finite. -/
theorem finite_Iic_sum_nat {E : Type u} [Preorder E] [Finite E] (x : E ⊕ ℕ) :
    (Set.Iic x).Finite := by
  cases x with
  | inl e =>
    refine (Set.finite_range (Sum.inl : E → E ⊕ ℕ)).subset fun y below => ?_
    cases y with
    | inl d => exact ⟨d, rfl⟩
    | inr n => exact absurd below Sum.not_inr_le_inl
  | inr n =>
    refine ((Set.finite_Iic n).image (Sum.inr : ℕ → E ⊕ ℕ)).subset fun y below => ?_
    cases y with
    | inl d => exact absurd below Sum.not_inl_le_inr
    | inr m => exact ⟨m, Sum.inr_le_inr_iff.mp below, rfl⟩

section Classes

variable (Atom : Type a)

/-- `Log(F4) ⊆ Log(F1)`: `J(E)` is an image of the finite cuts of `E ⊕ ℕ`. -/
theorem finiteCutLogic_subset_cutLogic : finiteCutLogic Atom ⊆ cutLogic Atom := fun _ valid E _ _ =>
  Valid.of_isImage (isImage_finiteCuts_sum (P := ℕ))
    (valid (E ⊕ ℕ) inferInstance inferInstance finite_Iic_sum_nat)

/-- For atoms in `Type`, `Log(F1) ⊆ Log(F4)`: finite cuts are directed. -/
theorem cutLogic_subset_finiteCutLogic (Atom : Type) : cutLogic Atom ⊆ finiteCutLogic Atom :=
  fun φ valid E _ _ _ _ =>
    valid_of_mem_boundedLogic_of_directed ((cutLogic_eq_boundedLogic Atom) ▸ valid)
      fun _ X wX Y _ => ⟨⟨X.1 ⊔ Y.1, by rw [LowerSet.coe_sup]; exact X.2.union Y.2⟩,
        le_trans wX (show X.1 ≤ X.1 ⊔ Y.1 from le_sup_left), le_sup_left (a := X.1),
        le_sup_right (a := X.1)⟩

/-- For atoms in `Type`, `Log(F4) = Log(F1)`. -/
theorem finiteCutLogic_eq_cutLogic (Atom : Type) : finiteCutLogic Atom = cutLogic Atom :=
  le_antisymm (finiteCutLogic_subset_cutLogic Atom) (cutLogic_subset_finiteCutLogic Atom)

end Classes

section Chain

variable {Atom : Type a}

/-- Linearity: `(φ → ψ) ∨ (ψ → φ)`. -/
def linearity (φ ψ : Formula Atom) : Formula Atom := .or (.imp φ ψ) (.imp ψ φ)

/-- A frame whose worlds are pairwise comparable validates linearity. -/
theorem valid_linearity_of_total {W : Type u} [Preorder W] (total : ∀ u v : W, u ≤ v ∨ v ≤ u)
    (φ ψ : Formula Atom) : Valid W (linearity φ ψ) := by
  classical
  intro M w
  by_contra fails
  change ¬(M.Forces w (.imp φ ψ) ∨ M.Forces w (.imp ψ φ)) at fails
  rw [not_or] at fails
  obtain ⟨left, right⟩ := fails
  change ¬∀ v, w ≤ v → M.Forces v φ → M.Forces v ψ at left
  change ¬∀ v, w ≤ v → M.Forces v ψ → M.Forces v φ at right
  push Not at left right
  obtain ⟨u, -, atU, notU⟩ := left
  obtain ⟨v, -, atV, notV⟩ := right
  rcases total u v with uv | vu
  · exact notV (M.forces_mono φ uv atU)
  · exact notU (M.forces_mono ψ vu atV)

/-- The finite cuts of the chain `ℕ`, an F4 frame, validate linearity. -/
theorem valid_linearity_finiteCuts_nat (φ ψ : Formula Atom) :
    Valid (FiniteCuts ℕ) (linearity φ ψ) :=
  valid_linearity_of_total (fun X Y => le_total X.1 Y.1) φ ψ

/-- For two distinct atoms, linearity is not in `Log(F1)`: two independent events refute it at
the empty cut. -/
theorem linearity_not_mem_cutLogic {p q : Atom} (pq : p ≠ q) :
    linearity (.atom p) (.atom q) ∉ cutLogic Atom := by
  classical
  intro valid
  let a : Independent (Fin 2) := Independent.of 0
  let b : Independent (Fin 2) := Independent.of 1
  have ab : a ≠ b := by decide
  let M : Model (LowerSet (Independent (Fin 2))) Atom :=
    modelOf (fun x => {X | (if x = p then a else b) ∈ X}) fun _ _ _ below member => below member
  have atP : ∀ X, M.Forces X (.atom p) ↔ a ∈ X := fun X => by
    change (if p = p then a else b) ∈ X ↔ _
    rw [if_pos rfl]
  have atQ : ∀ X, M.Forces X (.atom q) ↔ b ∈ X := fun X => by
    change (if q = p then a else b) ∈ X ↔ _
    rw [if_neg pq.symm]
  have notIn : ∀ {x y : Independent (Fin 2)}, x ≠ y → y ∉ LowerSet.Iic x := fun ne member =>
    ne (Independent.le_iff.mp (LowerSet.mem_Iic_iff.mp member)).symm
  rcases valid (Independent (Fin 2)) M ⊥ with left | right
  · exact notIn ab ((atQ _).mp (left (LowerSet.Iic a) bot_le ((atP _).mpr (by simp))))
  · exact notIn ab.symm ((atP _).mp (right (LowerSet.Iic b) bot_le ((atQ _).mpr (by simp))))

/-- A single infinite chain is not enough as a history: for two distinct atoms in `Type`,
linearity is valid on the finite cuts of `ℕ` and lies outside `Log(F4)`. -/
theorem finiteCuts_nat_validates_outside_finiteCutLogic {Atom : Type} {p q : Atom}
    (pq : p ≠ q) :
    Valid (FiniteCuts ℕ) (linearity (.atom p) (.atom q)) ∧
      linearity (.atom p) (.atom q) ∉ finiteCutLogic Atom :=
  ⟨valid_linearity_finiteCuts_nat _ _, fun valid =>
    linearity_not_mem_cutLogic pq (finiteCutLogic_subset_cutLogic Atom valid)⟩

end Chain

end Minerva.Experiments.CutLogic

/-- info: 'Minerva.Experiments.CutLogic.inlPart_inlCut' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.inlPart_inlCut

/-- info: 'Minerva.Experiments.CutLogic.isImage_finiteCuts_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.isImage_finiteCuts_sum

/-- info: 'Minerva.Experiments.CutLogic.finite_Iic_sum_nat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.finite_Iic_sum_nat

/-- info: 'Minerva.Experiments.CutLogic.finiteCutLogic_subset_cutLogic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.finiteCutLogic_subset_cutLogic

/-- info: 'Minerva.Experiments.CutLogic.cutLogic_subset_finiteCutLogic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.cutLogic_subset_finiteCutLogic

/-- info: 'Minerva.Experiments.CutLogic.finiteCutLogic_eq_cutLogic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.finiteCutLogic_eq_cutLogic

/-- info: 'Minerva.Experiments.CutLogic.valid_linearity_of_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.valid_linearity_of_total

/-- info: 'Minerva.Experiments.CutLogic.valid_linearity_finiteCuts_nat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.valid_linearity_finiteCuts_nat

/-- info: 'Minerva.Experiments.CutLogic.linearity_not_mem_cutLogic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.linearity_not_mem_cutLogic

/-- info: 'Minerva.Experiments.CutLogic.finiteCuts_nat_validates_outside_finiteCutLogic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.finiteCuts_nat_validates_outside_finiteCutLogic
