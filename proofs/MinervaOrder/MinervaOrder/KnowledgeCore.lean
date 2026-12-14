/-
The knowledge core, mechanized (S438, ruling R-142).

Layer-1 statements for the emission layer's presheaf normal form: the
set of states at which irrevocable emission is sound is exactly the
refinement-stable predicates, and for every raw safety predicate the
knowledge core is the greatest stable predicate below it. The
no-outrunning theorem (R-129) is the core's universal property, with no
order laws at all: reflexivity prices only deflation, transitivity only
the core's own stability.

The refutation pins separate this layer from the effectful sequencing
layer: the proposition-valued form of the dependent-extension union
condition and refinement stability point in opposite directions on a
two-point carrier, and stability is broader than the universal lifting
of any point predicate. The Rust suite (`minerva/src/metis/tests/history/
emission.rs`) pins the shipped emission boundary; these declarations
are the authority on quantifier scope at arbitrary size.
-/
import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.Data.Fintype.Powerset

namespace MinervaOrder

section KnowledgeCore

variable {I : Type*} {ext : I → I → Prop} {A B E : I → Prop}

/-- Persistence along an information-refinement relation: once true,
true at every valid refinement. The irrevocably emittable class. -/
def Stable (ext : I → I → Prop) (E : I → Prop) : Prop :=
  ∀ ⦃i j⦄, ext i j → E i → E j

/-- The knowledge core of a raw predicate: truth at every valid
refinement. The presheaf interior, spelled over a bare relation. -/
def core (ext : I → I → Prop) (A : I → Prop) (i : I) : Prop :=
  ∀ ⦃j⦄, ext i j → A j

/-- The core is monotone in the safety predicate. -/
theorem core_mono (hAB : ∀ i, A i → B i) :
    ∀ i, core ext A i → core ext B i :=
  fun _ h _ hij => hAB _ (h hij)

/-- The core deflates; reflexivity is the whole price. -/
theorem core_imp (hrefl : ∀ i, ext i i) (i : I) (h : core ext A i) : A i :=
  h (hrefl i)

/-- The core is stable; transitivity is the whole price. -/
theorem stable_core
    (htrans : ∀ ⦃i j k⦄, ext i j → ext j k → ext i k) :
    Stable ext (core ext A) :=
  fun _ _ hij hi _ hjk => hi (htrans hij hjk)

/-- No monitor outruns the core: every sound stable predicate factors
through it. The universal property spends no order law at all. -/
theorem stable_le_core (hstable : Stable ext E) (hsound : ∀ i, E i → A i) :
    ∀ i, E i → core ext A i :=
  fun _ hi _ hij => hsound _ (hstable hij hi)

/-- For stable predicates, inclusion in the core is exactly soundness
below the raw safety predicate. Reflexivity prices the reverse direction. -/
theorem stable_le_core_iff (hrefl : ∀ i, ext i i) (hstable : Stable ext E) :
    (∀ i, E i → core ext A i) ↔ ∀ i, E i → A i := by
  constructor
  · intro h i hi
    exact core_imp hrefl i (h i hi)
  · exact stable_le_core hstable

/-- Stability is exactly being one's own core: the interior fixed
point. Reflexivity prices only the backward inclusion. -/
theorem stable_iff_core_eq (hrefl : ∀ i, ext i i) :
    Stable ext E ↔ ∀ i, E i ↔ core ext E i := by
  constructor
  · intro hstable i
    exact ⟨fun hi _ hij => hstable hij hi, fun hc => hc (hrefl i)⟩
  · intro hfix i j hij hi
    exact ((hfix i).mp hi) hij

/-- Under a preorder-shaped refinement relation, taking the core twice
does not discard additional states. -/
theorem core_idem (hrefl : ∀ i, ext i i)
    (htrans : ∀ ⦃i j k⦄, ext i j → ext j k → ext i k) :
    ∀ i, core ext (core ext A) i ↔ core ext A i := by
  intro i
  constructor
  · intro h j hij
    exact h hij (hrefl j)
  · intro h j hij k hjk
    exact h (htrans hij hjk)

end KnowledgeCore

section RefutationPins

/-- Evidence refinement on possibility sets: more evidence, fewer
admissible points. -/
abbrev shrink (s t : Finset (Fin 2)) : Prop := t ⊆ s

/-- The dependent-extension union condition, proposition-valued: a
certificate at any singleton member lifts to the aggregate. -/
abbrev UnionCond (B : Finset (Fin 2) → Prop) : Prop :=
  ∀ t : Finset (Fin 2), ∀ a ∈ t, B {a} → B t

/-- The two conditions point in opposite directions: this family
satisfies the union condition yet is not refinement-stable, so
admitting the dependent extension does not make a predicate safe to
act on irrevocably. -/
theorem unionCond_not_stable :
    UnionCond (fun s => s = {0} ∨ s = {0, 1}) ∧
      ¬ Stable shrink (fun s => s = {0} ∨ s = {0, 1}) := by
  refine ⟨by decide, fun h => ?_⟩
  exact absurd (h (i := {0, 1}) (j := {1}) (by decide) (Or.inr rfl)) (by decide)

/-- The converse also fails: this family is refinement-stable yet
violates the union condition, so safety under refinement does not
supply the dependent extension either. -/
theorem stable_not_unionCond :
    Stable shrink (fun s : Finset (Fin 2) => s.card ≤ 1) ∧
      ¬ UnionCond (fun s : Finset (Fin 2) => s.card ≤ 1) := by
  refine ⟨fun _ _ hij hi => le_trans (Finset.card_le_card hij) hi, fun h => ?_⟩
  exact absurd (h {0, 1} 0 (by decide) (by decide)) (by decide)

/-- Stability is broader than the universal lifting of a point
predicate: the emittable class is not exhausted by `∀ x ∈ t, Q x`
shapes, so the must-lifting is one instance, never the definition. -/
theorem stable_not_pointwise :
    ¬ ∃ Q : Fin 2 → Prop,
      ∀ t : Finset (Fin 2), t.card ≤ 1 ↔ ∀ x ∈ t, Q x := by
  rintro ⟨Q, hQ⟩
  have h0 : Q 0 := (hQ {0}).mp (by decide) 0 (by decide)
  have h1 : Q 1 := (hQ {1}).mp (by decide) 1 (by decide)
  have hcard : ({0, 1} : Finset (Fin 2)).card ≤ 1 :=
    (hQ {0, 1}).mpr fun x _ => match x with
      | 0 => h0
      | 1 => h1
  exact absurd hcard (by decide)

end RefutationPins

end MinervaOrder

/-! The emission core admits no domain axioms beyond the mathlib
baseline. These guards make any footprint growth fail the build. -/

/-- info: 'MinervaOrder.core_imp' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.core_imp

/-- info: 'MinervaOrder.core_mono' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.core_mono

/-- info: 'MinervaOrder.stable_core' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.stable_core

/-- info: 'MinervaOrder.stable_le_core' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.stable_le_core

/-- info: 'MinervaOrder.stable_le_core_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.stable_le_core_iff

/-- info: 'MinervaOrder.stable_iff_core_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.stable_iff_core_eq

/-- info: 'MinervaOrder.core_idem' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.core_idem

/-- info: 'MinervaOrder.unionCond_not_stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.unionCond_not_stable

/-- info: 'MinervaOrder.stable_not_unionCond' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.stable_not_unionCond

/-- info: 'MinervaOrder.stable_not_pointwise' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.stable_not_pointwise
