import Minerva.Experiments.CutLogic.BooleanCover
import MinervaOrder.IntuitionisticFiniteCompletion

/-!
# Directed frames validate the logic of finite bounded posets

The question. `Log(F4)` contains `Log(F1)` once the latter is known to be `KC`, since finite
cuts of an unbounded history form a directed frame. That route needs completeness of `KC`.
Can the inclusion be proved directly? Yes: filter a refuting model on a frame with directed cones
through the subformulas of the refuted formula. The sets of subformulas forced at the futures
of a world, ordered by inclusion, form a finite poset with least element the set at that world;
directedness gives it a greatest element; and the filtered model forces each subformula exactly
where the original model does.

What the module owns:

* `forcedSubformulas M φ w`, the subformulas of `φ` forced at `w`, which grow along the order
  (`forcedSubformulas_mono`);
* `Filtered M φ r`, the sets `forcedSubformulas M φ w` for `r ≤ w`, ordered by inclusion, with
  the model `filteredModel` whose atoms hold where they are forced subformulas; it is finite
  (`finite_filtered`) and preserves forcing of every subformula of `φ`
  (`forces_filteredModel_iff`);
* `valid_of_mem_boundedLogic_of_directed`: for atoms in `Type`, a formula valid on every finite
  bounded poset is valid on every preorder whose cones are directed (Mathlib's `DirectedOn` on
  every `Set.Ici w`), finite or not;
* `valid_lowerSet_of_mem_cutLogic`: for atoms in `Type`, a formula of `Log(F1)` is valid on the
  cut frame of every preorder of events, finite or not.

Reused, not owned: `Formula.subformulas`, `Formula.mem_subformulas` and
`Formula.subformulas_closed` from `MinervaOrder.IntuitionisticFiniteCompletion`, and Mathlib's
`Finite.exists_le` for an upper bound of a finite directed order. The completion filtration of
`MinervaOrder.IntuitionisticFiltration` is a different construction: it images explored
transition systems with singleton known worlds and computes reachability, rather than ordering
the forced subformula sets of a preorder by inclusion.
-/

namespace Minerva.Experiments.CutLogic

open MinervaOrder.Intuitionistic

universe u

section Filtration

variable {W : Type u} [Preorder W] {Atom : Type} [DecidableEq Atom]

/-- The subformulas of `φ` that `M` forces at `w`. -/
noncomputable def forcedSubformulas (M : Model W Atom) (φ : Formula Atom) (w : W) :
    Finset (Formula Atom) := by
  classical
  exact φ.subformulas.filter (M.Forces w ·)

theorem mem_forcedSubformulas {M : Model W Atom} {φ ψ : Formula Atom} {w : W} :
    ψ ∈ forcedSubformulas M φ w ↔ ψ ∈ φ.subformulas ∧ M.Forces w ψ := by
  classical
  simp only [forcedSubformulas, Finset.mem_filter]

theorem forcedSubformulas_mono (M : Model W Atom) (φ : Formula Atom) {w v : W} (le : w ≤ v) :
    forcedSubformulas M φ w ⊆ forcedSubformulas M φ v := fun _ member =>
  mem_forcedSubformulas.mpr ⟨(mem_forcedSubformulas.mp member).1,
    M.forces_mono _ le (mem_forcedSubformulas.mp member).2⟩

/-- The filtration of the cone of `r` through the subformulas of `φ`: the sets of subformulas
forced at the futures of `r`, ordered by inclusion. -/
abbrev Filtered (M : Model W Atom) (φ : Formula Atom) (r : W) : Type :=
  {t : Finset (Formula Atom) // ∃ w, r ≤ w ∧ forcedSubformulas M φ w = t}

/-- The world of the filtration that a future of `r` lands in. -/
noncomputable def filteredWorld (M : Model W Atom) (φ : Formula Atom) {r w : W} (future : r ≤ w) :
    Filtered M φ r :=
  ⟨forcedSubformulas M φ w, w, future, rfl⟩

/-- The filtered model: an atom holds where it is a forced subformula. -/
def filteredModel (M : Model W Atom) (φ : Formula Atom) (r : W) :
    Model (Filtered M φ r) Atom :=
  modelOf (fun a => {t | Formula.atom a ∈ t.1}) fun _ _ _ below member => below member

theorem finite_filtered (M : Model W Atom) (φ : Formula Atom) (r : W) :
    Finite (Filtered M φ r) := by
  refine Finite.of_injective
    (fun t : Filtered M φ r => (⟨t.1, ?_⟩ : {s // s ∈ φ.subformulas.powerset}))
    fun s t equal => Subtype.ext (Subtype.mk.inj equal)
  obtain ⟨w, -, equal⟩ := t.2
  rw [← equal, Finset.mem_powerset]
  exact fun _ member => (mem_forcedSubformulas.mp member).1

/-- The filtered model forces each subformula of `φ` exactly where `M` does. -/
theorem forces_filteredModel_iff (M : Model W Atom) (φ : Formula Atom) {r : W} {ψ : Formula Atom}
    (member : ψ ∈ φ.subformulas) {w : W} (future : r ≤ w) :
    (filteredModel M φ r).Forces (filteredWorld M φ future) ψ ↔ M.Forces w ψ := by
  induction ψ generalizing w with
  | atom a => exact mem_forcedSubformulas.trans (and_iff_right member)
  | bot => exact Iff.rfl
  | and A B ihA ihB =>
    obtain ⟨memA, memB⟩ := Formula.subformulas_closed φ member
    exact and_congr (ihA memA future) (ihB memB future)
  | or A B ihA ihB =>
    obtain ⟨memA, memB⟩ := Formula.subformulas_closed φ member
    exact or_congr (ihA memA future) (ihB memB future)
  | imp A B ihA ihB =>
    obtain ⟨memA, memB⟩ := Formula.subformulas_closed φ member
    constructor
    · intro forced v wv atV
      have rv := future.trans wv
      exact (ihB memB rv).mp (forced _ (forcedSubformulas_mono M φ wv) ((ihA memA rv).mpr atV))
    · rintro forced ⟨_, v, rv, rfl⟩ up atT
      have implication : M.Forces v (.imp A B) :=
        (mem_forcedSubformulas.mp (up (mem_forcedSubformulas.mpr ⟨member, forced⟩))).2
      exact (ihB memB rv).mpr (implication v le_rfl ((ihA memA rv).mp atT))

end Filtration

/-- For atoms in `Type`, a formula valid on every finite bounded poset is valid on every
preorder whose cones are directed. -/
theorem valid_of_mem_boundedLogic_of_directed {Atom : Type} {φ : Formula Atom}
    (bounded : φ ∈ boundedLogic Atom) {W : Type u} [Preorder W]
    (directed : ∀ w : W, DirectedOn (· ≤ ·) (Set.Ici w)) : Valid W φ := by
  classical
  intro M r
  haveI := finite_filtered M φ r
  haveI : Nonempty (Filtered M φ r) := ⟨filteredWorld M φ le_rfl⟩
  haveI : IsDirected (Filtered M φ r) (· ≤ ·) := ⟨by
    rintro ⟨_, u, ru, rfl⟩ ⟨_, v, rv, rfl⟩
    obtain ⟨z, rz, uz, vz⟩ := directed r u ru v rv
    exact ⟨filteredWorld M φ rz, forcedSubformulas_mono M φ uz,
      forcedSubformulas_mono M φ vz⟩⟩
  obtain ⟨top, greatest⟩ := Finite.exists_le (α := Filtered M φ r) id
  letI : BoundedOrder (Filtered M φ r) :=
    { top := top
      le_top := greatest
      bot := filteredWorld M φ le_rfl
      bot_le := by
        rintro ⟨_, v, rv, rfl⟩
        exact forcedSubformulas_mono M φ rv }
  exact (forces_filteredModel_iff M φ (Formula.mem_subformulas φ) le_rfl).mp
    (bounded (Filtered M φ r) (filteredModel M φ r) _)

/-- For atoms in `Type`, a formula of `Log(F1)` is valid on the cut frame of every preorder of
events, finite or not. -/
theorem valid_lowerSet_of_mem_cutLogic {Atom : Type} {φ : Formula Atom}
    (valid : φ ∈ cutLogic Atom) (E : Type u) [Preorder E] : Valid (LowerSet E) φ :=
  valid_of_mem_boundedLogic_of_directed ((cutLogic_eq_boundedLogic Atom) ▸ valid)
    fun _ _ _ _ _ => ⟨⊤, Set.mem_Ici.mpr le_top, le_top, le_top⟩

end Minerva.Experiments.CutLogic

/-- info: 'Minerva.Experiments.CutLogic.mem_forcedSubformulas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.mem_forcedSubformulas

/-- info: 'Minerva.Experiments.CutLogic.forcedSubformulas_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.forcedSubformulas_mono

/-- info: 'Minerva.Experiments.CutLogic.finite_filtered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.finite_filtered

/-- info: 'Minerva.Experiments.CutLogic.forces_filteredModel_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.forces_filteredModel_iff

/-- info: 'Minerva.Experiments.CutLogic.valid_of_mem_boundedLogic_of_directed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.valid_of_mem_boundedLogic_of_directed

/-- info: 'Minerva.Experiments.CutLogic.valid_lowerSet_of_mem_cutLogic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.valid_lowerSet_of_mem_cutLogic
