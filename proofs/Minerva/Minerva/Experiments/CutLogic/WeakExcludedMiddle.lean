import Minerva.Experiments.CutLogic.Cuts

/-!
# Weak excluded middle on cut frames

The question. For which frames of cuts is `WEM = ¬p ∨ ¬¬p` valid, so that a checker may adopt
the logic `KC = IPC + WEM`? The brief claims that directed frames validate it, that a finite
rooted frame validates it exactly when it has a greatest world, that the fork
`J({a,b}) - {{a,b}}` refutes it, and that adding a greatest world changes nothing for formulas
without `⊥`. The statements proved are listed below with their exact hypotheses.

What the module owns:

* `valid_wem_of_coneDirected`: if any two futures of a world have a common future, that is
  Mathlib's `DirectedOn` holds on every cone `Set.Ici w`, then `¬φ ∨ ¬¬φ` is valid for every
  formula `φ`; directed preorders qualify (`coneDirected_of_isDirected`). Its instances are
  every preorder with a greatest world (`valid_wem_of_orderTop`), the cut frame `J(E)` of every
  preorder `E`, finite or not (`valid_wem_lowerSet`), the frame of every union-closed family,
  in particular every antimatroid frame (`valid_wem_feasible`), and the finite cuts of every
  preorder `E` (`valid_wem_finiteCuts`);
* `valid_wem_iff_exists_greatest`: a finite rooted preorder validates `¬p ∨ ¬¬p` for an atom
  `p` exactly when it has a greatest world;
* `valid_wem_punctured_iff`: for a finite nonempty poset `E`, `J(E) - {E}` validates
  `¬p ∨ ¬¬p` for an atom `p` exactly when `E` has a greatest event; the fork, two independent
  events, refutes it for every atom (`not_valid_wem_fork`);
* the class statements: `¬φ ∨ ¬¬φ` lies in `Log(F1)`, `Log(F2)` and `Log(F4)` for every `φ`
  (`wem_mem_cutLogic`, `wem_mem_antimatroidLogic`, `wem_mem_finiteCutLogic`), and `¬p ∨ ¬¬p`
  for an atom `p` is not in `Log(F3d)` (`wem_not_mem_puncturedCutLogic`);
* `NegFree φ`: `⊥` occurs in `φ` only inside `⊤ = ⊥ → ⊥`. Adding a greatest world at
  which every atom holds (`topModel`) preserves forcing of such formulas at the old worlds
  and forces them at the new one (`forces_topModel`), so validity of such a formula descends
  from `WithTop W` to `W` for every preorder `W` (`Valid.of_withTop`), and such a formula is
  valid on every finite preorder with a greatest world exactly when it is valid on every
  finite preorder (`negFree_valid_iff_topped`).

Non-claims. `negFree_valid_iff_topped` is the semantic part of the brief's conservativity of
`KC` over `IPC` for formulas without `⊥`. The syntactic statement would further need that
every `KC` theorem is valid on finite frames with a greatest world, and that `IPC` is complete
for finite frames. Neither is proved or cited here, and no proof calculus is defined;
`valid_wem_of_orderTop`, `Valid.mp` and `Valid.subst` supply only the `WEM`, modus ponens and
substitution parts of the first.
-/

namespace Minerva.Experiments.CutLogic

open MinervaOrder.Intuitionistic MinervaOrder.FloorFamily

universe u a

variable {Atom : Type a}

/-- Weak excluded middle for `φ`: `¬φ ∨ ¬¬φ`. -/
def wem (φ : Formula Atom) : Formula Atom := .or φ.neg φ.neg.neg

section Directed

variable {W : Type u} [Preorder W]

/-- On a frame whose cones are directed, `¬φ ∨ ¬¬φ` is valid for every `φ`. -/
theorem valid_wem_of_coneDirected (directed : ∀ w : W, DirectedOn (· ≤ ·) (Set.Ici w))
    (φ : Formula Atom) : Valid W (wem φ) := by
  classical
  intro M w
  by_cases negated : M.Forces w φ.neg
  · exact Or.inl negated
  · refine Or.inr fun u above refuted => ?_
    rw [Model.forces_neg_iff] at negated
    push Not at negated
    obtain ⟨v, wv, forced⟩ := negated
    obtain ⟨z, -, uz, vz⟩ := directed w u above v wv
    exact refuted z uz (M.forces_mono φ vz forced)

/-- A directed preorder has directed cones. -/
theorem coneDirected_of_isDirected [IsDirected W (· ≤ ·)] (w : W) :
    DirectedOn (· ≤ ·) (Set.Ici w) := fun u wu v _ =>
  let ⟨z, uz, vz⟩ := directed_of (· ≤ ·) u v
  ⟨z, le_trans wu uz, uz, vz⟩

/-- A frame with a greatest world validates `WEM`. -/
theorem valid_wem_of_orderTop [OrderTop W] (φ : Formula Atom) : Valid W (wem φ) :=
  valid_wem_of_coneDirected (fun _ _ _ _ _ => ⟨⊤, le_top, le_top, le_top⟩) φ

/-- Every cut frame `J(E)` validates `WEM`, whether or not `E` is finite. -/
theorem valid_wem_lowerSet (E : Type u) [Preorder E] (φ : Formula Atom) :
    Valid (LowerSet E) (wem φ) :=
  valid_wem_of_orderTop φ

/-- Every frame of a union-closed family validates `WEM`; antimatroids are union closed. -/
theorem valid_wem_feasible {α : Type u} [DecidableEq α] {A : Family α} (union : UnionClosed A)
    (φ : Formula Atom) : Valid (Feasible A) (wem φ) :=
  valid_wem_of_coneDirected (fun _ X wX Y _ =>
    ⟨⟨X.1 ∪ Y.1, union _ X.2 _ Y.2⟩, le_trans wX (show X.1 ⊆ X.1 ∪ Y.1 from
      Finset.subset_union_left), Finset.subset_union_left, Finset.subset_union_right⟩) φ

/-- An unbounded future keeps `WEM`: the union of two finite cuts is a finite cut. -/
theorem valid_wem_finiteCuts (E : Type u) [Preorder E] (φ : Formula Atom) :
    Valid (FiniteCuts E) (wem φ) := by
  refine valid_wem_of_coneDirected (fun _ X wX Y _ => ?_) φ
  refine ⟨⟨X.1 ⊔ Y.1, ?_⟩, le_trans wX (show X.1 ≤ X.1 ⊔ Y.1 from le_sup_left),
    le_sup_left (a := X.1), le_sup_right (a := X.1)⟩
  rw [LowerSet.coe_sup]
  exact X.2.union Y.2

end Directed

section Finite

variable {W : Type u} [Preorder W]

/-- A finite rooted preorder validates `¬p ∨ ¬¬p` for an atom `p` exactly when it has a
greatest world. -/
theorem valid_wem_iff_exists_greatest [Finite W] (root : ∃ r : W, ∀ w, r ≤ w) (p : Atom) :
    Valid W (wem (.atom p)) ↔ ∃ t : W, ∀ w, w ≤ t := by
  classical
  constructor
  · intro valid
    by_contra noGreatest
    push Not at noGreatest
    haveI := Fintype.ofFinite W
    obtain ⟨r, hr⟩ := root
    obtain ⟨m₁, -, maximal₁⟩ := Finset.exists_le_maximal Finset.univ (Finset.mem_univ r)
    obtain ⟨w, outside⟩ := noGreatest m₁
    obtain ⟨m₂, wm₂, maximal₂⟩ := Finset.exists_le_maximal Finset.univ (Finset.mem_univ w)
    have apart : ¬m₂ ≤ m₁ := fun below => outside (wm₂.trans below)
    let M : Model W Atom := modelOf (fun _ => Set.Ici m₂) fun _ => isUpperSet_Ici m₂
    rcases valid M r with negated | doubled
    · exact negated m₂ (hr m₂) (show m₂ ≤ m₂ from le_rfl)
    · refine doubled m₁ (hr m₁) fun x above forced => apart ?_
      exact (forced : m₂ ≤ x).trans (maximal₁.2 (Finset.mem_univ x) above)
  · rintro ⟨t, greatest⟩
    exact valid_wem_of_coneDirected (fun _ _ _ _ _ => ⟨t, greatest _, greatest _, greatest _⟩) _

/-- For a finite nonempty poset `E`, `J(E) - {E}` validates `¬p ∨ ¬¬p` for an atom `p` exactly
when `E` has a greatest event. -/
theorem valid_wem_punctured_iff {E : Type u} [PartialOrder E] [Finite E] [Nonempty E]
    (p : Atom) :
    Valid (Punctured (LowerSet E)) (wem (.atom p)) ↔ ∃ x : E, ∀ y, y ≤ x := by
  classical
  rw [valid_wem_iff_exists_greatest ⟨_, punctured_bot_le⟩ p]
  constructor
  · rintro ⟨t, greatest⟩
    obtain ⟨x, absent⟩ : ∃ x, x ∉ t.1 := by
      by_contra full
      push Not at full
      exact t.2 (top_unique fun x _ => full x)
    refine ⟨x, fun y => ?_⟩
    let D : LowerSet E := (UpperSet.Ici y).compl
    have proper : D ≠ ⊤ := ne_top_of_not_mem (e := y) (by simp [D])
    by_contra apart
    exact absent (greatest ⟨D, proper⟩ (show x ∈ D by simpa [D] using apart))
  · rintro ⟨x, greatest⟩
    refine ⟨⟨LowerSet.Iio x, ne_top_of_not_mem (e := x) (by simp)⟩, fun X => ?_⟩
    exact le_Iio_of_ne_top greatest X.2

/-- The fork `J({a,b}) - {{a,b}}`: the empty cut below the two one-event cuts. -/
abbrev Fork : Type := Punctured (LowerSet (Independent (Fin 2)))

/-- The fork refutes `¬p ∨ ¬¬p` for every atom `p`: it has two maximal events. -/
theorem not_valid_wem_fork (p : Atom) : ¬Valid Fork (wem (.atom p)) := by
  rw [valid_wem_punctured_iff p]
  rintro ⟨x, greatest⟩
  have equal : ∀ y : Independent (Fin 2), y = x := fun y => Independent.le_iff.mp (greatest y)
  exact absurd ((equal (Independent.of 0)).trans (equal (Independent.of 1)).symm)
    (by decide)

end Finite

section Classes

/-- `WEM` lies in `Log(F1)`: every cut frame has the complete cut as greatest world. -/
theorem wem_mem_cutLogic (φ : Formula Atom) : wem φ ∈ cutLogic Atom :=
  fun E _ _ => valid_wem_lowerSet E φ

/-- `WEM` lies in `Log(F2)`: antimatroids are union closed. -/
theorem wem_mem_antimatroidLogic (φ : Formula Atom) : wem φ ∈ antimatroidLogic Atom :=
  fun _ _ _ _ antimatroid => valid_wem_feasible antimatroid.2 φ

/-- `WEM` lies in `Log(F4)`: an unbounded conflict-free future is directed. -/
theorem wem_mem_finiteCutLogic (φ : Formula Atom) : wem φ ∈ finiteCutLogic Atom :=
  fun E _ _ _ _ => valid_wem_finiteCuts E φ

/-- `¬p ∨ ¬¬p` for an atom `p` is not in `Log(F3d)`: the fork refutes it. -/
theorem wem_not_mem_puncturedCutLogic (p : Atom) : wem (.atom p) ∉ puncturedCutLogic Atom :=
  fun valid => not_valid_wem_fork p (valid (Independent (Fin 2)) inferInstance)

end Classes

section NegFree

/-- `⊥` occurs only inside `⊤ = ⊥ → ⊥`. -/
inductive NegFree : Formula Atom → Prop
  | atom (a : Atom) : NegFree (.atom a)
  | top : NegFree Formula.top
  | and {φ ψ : Formula Atom} : NegFree φ → NegFree ψ → NegFree (.and φ ψ)
  | or {φ ψ : Formula Atom} : NegFree φ → NegFree ψ → NegFree (.or φ ψ)
  | imp {φ ψ : Formula Atom} : NegFree φ → NegFree ψ → NegFree (.imp φ ψ)

variable {W : Type u} [Preorder W]

/-- `M` with a new greatest world at which every atom holds. -/
def topModel (M : Model W Atom) : Model (WithTop W) Atom :=
  modelOf (fun a => {x | ∀ w : W, x = ↑w → M.Forces w (.atom a)}) fun a => by
    intro x y below member w equal
    subst equal
    induction x using WithTop.recTopCoe with
    | top => exact absurd below (by simp)
    | coe v => exact M.forces_mono (.atom a) (WithTop.coe_le_coe.mp below) (member v rfl)

/-- A negation-free formula holds at the new world and keeps its truth at the old ones. -/
theorem forces_topModel (M : Model W Atom) {φ : Formula Atom} (negFree : NegFree φ) :
    (topModel M).Forces ⊤ φ ∧ ∀ w : W, ((topModel M).Forces ↑w φ ↔ M.Forces w φ) := by
  induction negFree with
  | atom a =>
    refine ⟨fun w equal => absurd equal WithTop.top_ne_coe, fun w => ?_⟩
    exact ⟨fun forced => forced w rfl, fun forced v equal =>
      (WithTop.coe_inj.mp equal) ▸ forced⟩
  | top => exact ⟨Model.forces_top _ _, fun w => iff_of_true (Model.forces_top _ _)
      (Model.forces_top _ _)⟩
  | and _ _ ihφ ihψ =>
    exact ⟨⟨ihφ.1, ihψ.1⟩, fun w => and_congr (ihφ.2 w) (ihψ.2 w)⟩
  | or _ _ ihφ ihψ =>
    exact ⟨Or.inl ihφ.1, fun w => or_congr (ihφ.2 w) (ihψ.2 w)⟩
  | imp _ _ ihφ ihψ =>
    refine ⟨fun x above _ => ?_, fun w => ?_⟩
    · induction x using WithTop.recTopCoe with
      | top => exact ihψ.1
      | coe v => exact absurd above (WithTop.not_top_le_coe v)
    constructor
    · intro forced v wv premise
      exact (ihψ.2 v).mp (forced v (WithTop.coe_le_coe.mpr wv) ((ihφ.2 v).mpr premise))
    · intro forced x above premise
      induction x using WithTop.recTopCoe with
      | top => exact ihψ.1
      | coe v =>
        exact (ihψ.2 v).mpr (forced v (WithTop.coe_le_coe.mp above) ((ihφ.2 v).mp premise))

/-- Validity of a negation-free formula descends from `WithTop W` to `W`. -/
theorem Valid.of_withTop {φ : Formula Atom} (negFree : NegFree φ) (valid : Valid (WithTop W) φ) :
    Valid W φ :=
  fun M w => ((forces_topModel M negFree).2 w).mp (valid _ _)

/-- A negation-free formula is valid on every finite preorder with a greatest world exactly
when it is valid on every finite preorder. -/
theorem negFree_valid_iff_topped {φ : Formula Atom} (negFree : NegFree φ) :
    (∀ (W : Type u) [Preorder W] [OrderTop W] [Finite W], Valid W φ) ↔
      ∀ (W : Type u) [Preorder W] [Finite W], Valid W φ := by
  constructor
  · intro topped W _ _
    haveI : Finite (WithTop W) := inferInstanceAs (Finite (Option W))
    exact Valid.of_withTop negFree (topped (WithTop W))
  · intro all W _ _ _
    exact all W

end NegFree

end Minerva.Experiments.CutLogic

/-- info: 'Minerva.Experiments.CutLogic.valid_wem_of_coneDirected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.valid_wem_of_coneDirected

/-- info: 'Minerva.Experiments.CutLogic.coneDirected_of_isDirected' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.coneDirected_of_isDirected

/-- info: 'Minerva.Experiments.CutLogic.valid_wem_of_orderTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.valid_wem_of_orderTop

/-- info: 'Minerva.Experiments.CutLogic.valid_wem_lowerSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.valid_wem_lowerSet

/-- info: 'Minerva.Experiments.CutLogic.valid_wem_feasible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.valid_wem_feasible

/-- info: 'Minerva.Experiments.CutLogic.valid_wem_finiteCuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.valid_wem_finiteCuts

/-- info: 'Minerva.Experiments.CutLogic.valid_wem_iff_exists_greatest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.valid_wem_iff_exists_greatest

/-- info: 'Minerva.Experiments.CutLogic.valid_wem_punctured_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.valid_wem_punctured_iff

/-- info: 'Minerva.Experiments.CutLogic.not_valid_wem_fork' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.not_valid_wem_fork

/-- info: 'Minerva.Experiments.CutLogic.wem_mem_cutLogic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.wem_mem_cutLogic

/-- info: 'Minerva.Experiments.CutLogic.wem_mem_antimatroidLogic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.wem_mem_antimatroidLogic

/-- info: 'Minerva.Experiments.CutLogic.wem_mem_finiteCutLogic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.wem_mem_finiteCutLogic

/-- info: 'Minerva.Experiments.CutLogic.wem_not_mem_puncturedCutLogic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.wem_not_mem_puncturedCutLogic

/-- info: 'Minerva.Experiments.CutLogic.forces_topModel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.forces_topModel

/-- info: 'Minerva.Experiments.CutLogic.Valid.of_withTop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.Valid.of_withTop

/-- info: 'Minerva.Experiments.CutLogic.negFree_valid_iff_topped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.negFree_valid_iff_topped
