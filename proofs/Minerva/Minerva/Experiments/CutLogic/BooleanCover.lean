import Minerva.Experiments.CutLogic.Antimatroids
import Minerva.Experiments.CutLogic.WeakExcludedMiddle

/-!
# The logic of cut frames with a greatest cut

The question. Which formulas are valid on every cut frame `J(E)` of a finite
history? The report's Theorem 1 answers it without tree unravelling: every finite bounded
poset `Q` is a p-morphic image of the cut frame of the independent events `Q`, a Boolean
lattice. A cut whose labels form a chain together with `⊥` goes to the greatest of them, and
every other cut goes to `⊤`. This module is the audited scratch proof, restated in the
`CutLogic` conventions.

What the module owns:

* `booleanCover`: the map above, from `LowerSet (Independent Q)` to `Q`, for a finite bounded
  poset `Q`; it is monotone (`booleanCover_mono`), has the back condition
  (`upLift_booleanCover`) and is surjective (`booleanCover_surjective`), so
  `isImage_booleanCover`;
* `boundedLogic`: the formulas valid on every finite bounded poset in `Type`;
* `cutLogic_eq_boundedLogic`: `Log(F1)` is the logic of finite bounded posets;
* `antimatroidLogic_eq_cutLogic`: `Log(F2) = Log(F1)`, since the frame of a rooted antimatroid
  is a finite bounded poset;
* the controls without a greatest world: the fork is not a p-morphic image of the cut frame of
  any preorder of events, finite or not (`not_isImage_lowerSet_fork`), and for every atom `p`,
  `¬p ∨ ¬¬p` separates `boundedLogic` from `Log(F3d)`
  (`boundedLogic_ne_puncturedCutLogic`).

Non-claims. That `boundedLogic` is `KC` is the completeness of `KC` for finite bounded posets,
which is neither proved nor cited from a source opened here; the intake locates it in
Maksimova, Skvortsov and Shehtman (1979), Corollary 1, as quoted in Xiao (2026), Theorem 3.3.
The cover uses `|Q|` events; the intake's bound of `|Q| - 1` events is not proved here.
-/

namespace Minerva.Experiments.CutLogic

open MinervaOrder.Intuitionistic MinervaOrder.ResidualReindexing MinervaOrder.FloorFamily

open Classical

universe u a

section Cover

variable {Q : Type u} [PartialOrder Q] [BoundedOrder Q] [Finite Q]

/-- The labels of a cut of independent events, read in `Q`. -/
def labels (X : LowerSet (Independent Q)) : Set Q := {q | Independent.of q ∈ X}

omit [PartialOrder Q] [BoundedOrder Q] [Finite Q] in
theorem labels_mono {X Y : LowerSet (Independent Q)} (le : X ≤ Y) : labels X ⊆ labels Y :=
  fun _ member => le member

omit [PartialOrder Q] [BoundedOrder Q] [Finite Q] in
theorem labels_sup_Iic (X : LowerSet (Independent Q)) (q : Q) :
    labels (X ⊔ LowerSet.Iic (Independent.of q)) = insert q (labels X) := by
  ext x
  simp only [labels, Set.mem_setOf_eq, LowerSet.mem_sup_iff, LowerSet.mem_Iic_iff,
    Independent.le_iff, Set.mem_insert_iff]
  exact ⟨fun h => h.elim Or.inr (fun equal => Or.inl (congrArg Independent.event equal)),
    fun h => h.elim (fun equal => Or.inr (congrArg Independent.of equal)) Or.inl⟩

/-- A finite chain containing `⊥` has a greatest element. -/
theorem exists_greatest_of_isChain {S : Set Q} (chain : IsChain (· ≤ ·) (insert ⊥ S)) :
    ∃ g ∈ insert ⊥ S, ∀ x ∈ insert ⊥ S, x ≤ g := by
  let finite := Set.toFinite (insert ⊥ S)
  obtain ⟨g, -, maximal⟩ := Finset.exists_le_maximal finite.toFinset
    (finite.mem_toFinset.mpr (Set.mem_insert _ _))
  have member : g ∈ insert ⊥ S := finite.mem_toFinset.mp maximal.1
  refine ⟨g, member, fun x hx => ?_⟩
  by_cases same : x = g
  · exact same ▸ le_rfl
  · rcases chain hx member same with le | ge
    · exact le
    · exact maximal.2 (finite.mem_toFinset.mpr hx) ge

/-- Theorem 1's map: a chain of labels goes to its greatest label, anything else to `⊤`. -/
noncomputable def booleanCover (X : LowerSet (Independent Q)) : Q :=
  if chain : IsChain (· ≤ ·) (insert ⊥ (labels X)) then
    Classical.choose (exists_greatest_of_isChain chain)
  else ⊤

theorem booleanCover_spec {X : LowerSet (Independent Q)}
    (chain : IsChain (· ≤ ·) (insert ⊥ (labels X))) :
    booleanCover X ∈ insert ⊥ (labels X) ∧ ∀ x ∈ insert ⊥ (labels X), x ≤ booleanCover X := by
  rw [booleanCover, dif_pos chain]
  exact Classical.choose_spec (exists_greatest_of_isChain chain)

theorem booleanCover_eq {X : LowerSet (Independent Q)}
    (chain : IsChain (· ≤ ·) (insert ⊥ (labels X))) {g : Q} (member : g ∈ insert ⊥ (labels X))
    (greatest : ∀ x ∈ insert ⊥ (labels X), x ≤ g) : booleanCover X = g :=
  le_antisymm (greatest _ (booleanCover_spec chain).1) ((booleanCover_spec chain).2 g member)

theorem booleanCover_of_not_isChain {X : LowerSet (Independent Q)}
    (notChain : ¬IsChain (· ≤ ·) (insert ⊥ (labels X))) : booleanCover X = ⊤ := by
  rw [booleanCover, dif_neg notChain]

theorem booleanCover_mono : Monotone (booleanCover (Q := Q)) := by
  intro X Y le
  by_cases chainY : IsChain (· ≤ ·) (insert ⊥ (labels Y))
  · have chainX := chainY.mono (Set.insert_subset_insert (labels_mono le))
    exact (booleanCover_spec chainY).2 _
      (Set.insert_subset_insert (labels_mono le) (booleanCover_spec chainX).1)
  · rw [booleanCover_of_not_isChain chainY]
    exact le_top

/-- The cover as a monotone map. -/
noncomputable def booleanCoverHom : LowerSet (Independent Q) →o Q :=
  ⟨booleanCover, booleanCover_mono⟩

/-- Adding the label `q` above a chain bounded by `q` keeps a chain whose greatest label is
`q`. -/
theorem booleanCover_sup_Iic {X : LowerSet (Independent Q)}
    (chain : IsChain (· ≤ ·) (insert ⊥ (labels X))) {q : Q} (above : booleanCover X ≤ q) :
    booleanCover (X ⊔ LowerSet.Iic (Independent.of q)) = q := by
  obtain ⟨-, greatest⟩ := booleanCover_spec chain
  have bounded : ∀ x ∈ insert ⊥ (insert q (labels X)), x ≤ q := by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact bot_le
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact le_rfl
    · exact (greatest x (Set.mem_insert_of_mem _ hx)).trans above
  have extended : IsChain (· ≤ ·) (insert ⊥ (insert q (labels X))) := by
    intro x hx y hy _
    rcases Set.mem_insert_iff.mp hx with rfl | hx'
    · exact Or.inl bot_le
    rcases Set.mem_insert_iff.mp hy with rfl | hy'
    · exact Or.inr bot_le
    rcases Set.mem_insert_iff.mp hx' with rfl | hx''
    · exact Or.inr (bounded y hy)
    rcases Set.mem_insert_iff.mp hy' with rfl | hy''
    · exact Or.inl (bounded x hx)
    rcases eq_or_ne x y with rfl | ne
    · exact Or.inl le_rfl
    · exact chain (Set.mem_insert_of_mem _ hx'') (Set.mem_insert_of_mem _ hy'') ne
  rw [← labels_sup_Iic X q] at extended bounded
  refine booleanCover_eq extended ?_ bounded
  rw [labels_sup_Iic]
  exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)

theorem upLift_booleanCover : UpLift (booleanCoverHom (Q := Q)) := by
  intro X q below
  change booleanCover X ≤ q at below
  by_cases chain : IsChain (· ≤ ·) (insert ⊥ (labels X))
  · rcases eq_or_lt_of_le below with same | _
    · exact ⟨X, le_rfl, same⟩
    · exact ⟨X ⊔ LowerSet.Iic (Independent.of q), le_sup_left,
        booleanCover_sup_Iic chain below⟩
  · rw [booleanCover_of_not_isChain chain] at below
    exact ⟨X, le_rfl, (booleanCover_of_not_isChain chain).trans (top_le_iff.mp below).symm⟩

theorem booleanCover_surjective : Function.Surjective (booleanCover (Q := Q)) := by
  intro q
  have empty : labels (⊥ : LowerSet (Independent Q)) = ∅ := by
    ext x
    simp [labels]
  have chain : IsChain (· ≤ ·) (insert ⊥ (labels (⊥ : LowerSet (Independent Q)))) := by
    rw [empty, insert_empty_eq]
    exact Set.subsingleton_singleton.isChain
  have isBot : booleanCover (⊥ : LowerSet (Independent Q)) = ⊥ := by
    have member := (booleanCover_spec chain).1
    rw [empty, insert_empty_eq] at member
    exact member
  exact ⟨_, booleanCover_sup_Iic chain (isBot ▸ bot_le)⟩

/-- Theorem 1: every finite bounded poset is a p-morphic image of a Boolean cut frame. -/
theorem isImage_booleanCover : IsImage (LowerSet (Independent Q)) Q :=
  ⟨booleanCoverHom, upLift_booleanCover, booleanCover_surjective⟩

end Cover

section Logic

variable (Atom : Type a)

/-- The formulas valid on every finite bounded poset. -/
def boundedLogic : Set (Formula Atom) :=
  {φ | ∀ (Q : Type) [PartialOrder Q] [BoundedOrder Q] [Finite Q], Valid Q φ}

/-- `Log(F1)` is the logic of finite bounded posets. -/
theorem cutLogic_eq_boundedLogic : cutLogic Atom = boundedLogic Atom := by
  ext φ
  constructor
  · intro valid Q _ _ _
    exact Valid.of_isImage isImage_booleanCover (valid (Independent Q))
  · intro valid E _ _
    exact valid (LowerSet E)

/-- The frame of a rooted antimatroid is a finite bounded poset, so `Log(F2) = Log(F1)`. -/
theorem antimatroidLogic_eq_cutLogic : antimatroidLogic Atom = cutLogic Atom := by
  refine le_antisymm (antimatroidLogic_subset_cutLogic Atom) ?_
  rw [cutLogic_eq_boundedLogic]
  intro φ valid α _ A rooted antimatroid
  letI : BoundedOrder (Feasible A) :=
    { top := ⟨carrier A, carrier_mem antimatroid.2 ⟨∅, rooted⟩⟩
      le_top := feasible_le_carrier
      bot := ⟨∅, rooted⟩
      bot_le := fun X => Finset.empty_subset X.1 }
  exact valid (Feasible A)

/-- Without a greatest world the cover fails: the fork is not a p-morphic image of the cut frame
of any preorder of events, finite or not. -/
theorem not_isImage_lowerSet_fork (E : Type u) [Preorder E] : ¬IsImage (LowerSet E) Fork :=
  fun image => not_valid_wem_fork () ((valid_wem_lowerSet E (.atom ())).of_isImage image)

/-- For every atom `p`, `¬p ∨ ¬¬p` lies in `boundedLogic` and not in `Log(F3d)`. -/
theorem boundedLogic_ne_puncturedCutLogic (p : Atom) :
    boundedLogic Atom ≠ puncturedCutLogic Atom := fun equal =>
  wem_not_mem_puncturedCutLogic p
    (equal ▸ fun _ _ _ _ => valid_wem_of_orderTop (.atom p))

end Logic

end Minerva.Experiments.CutLogic

/-- info: 'Minerva.Experiments.CutLogic.labels_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.labels_mono

/-- info: 'Minerva.Experiments.CutLogic.labels_sup_Iic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.labels_sup_Iic

/-- info: 'Minerva.Experiments.CutLogic.exists_greatest_of_isChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.exists_greatest_of_isChain

/-- info: 'Minerva.Experiments.CutLogic.booleanCover_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.booleanCover_spec

/-- info: 'Minerva.Experiments.CutLogic.booleanCover_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.booleanCover_eq

/-- info: 'Minerva.Experiments.CutLogic.booleanCover_of_not_isChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.booleanCover_of_not_isChain

/-- info: 'Minerva.Experiments.CutLogic.booleanCover_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.booleanCover_mono

/-- info: 'Minerva.Experiments.CutLogic.booleanCover_sup_Iic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.booleanCover_sup_Iic

/-- info: 'Minerva.Experiments.CutLogic.upLift_booleanCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.upLift_booleanCover

/-- info: 'Minerva.Experiments.CutLogic.booleanCover_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.booleanCover_surjective

/-- info: 'Minerva.Experiments.CutLogic.isImage_booleanCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.isImage_booleanCover

/-- info: 'Minerva.Experiments.CutLogic.cutLogic_eq_boundedLogic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.cutLogic_eq_boundedLogic

/-- info: 'Minerva.Experiments.CutLogic.antimatroidLogic_eq_cutLogic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.antimatroidLogic_eq_cutLogic

/-- info: 'Minerva.Experiments.CutLogic.not_isImage_lowerSet_fork' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.not_isImage_lowerSet_fork

/-- info: 'Minerva.Experiments.CutLogic.boundedLogic_ne_puncturedCutLogic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.boundedLogic_ne_puncturedCutLogic
