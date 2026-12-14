import Minerva.Experiments.FutureEvidence.FutureEvidenceCallableNormalization

/-!
# Common layouts for existing represented callable families

Finite program support supplies one layout while retaining all static names.
This is semantic coverage: enumeration and selection of representation witnesses
are not an executable inverse for arbitrary semantic values.
-/

namespace MinervaOrder.FutureEvidence.Polynomial.Coefficients

open CategoryTheory Seeds Unrestricted.Callable
open scoped Classical

universe u

variable {Atom : Type u} [DecidableEq Atom] {static fresh : Nat} {root : Finset Atom}

theorem Layout.exists_covering (layout : Layout Atom static fresh root) (atoms : Finset Atom) :
    ∃ next ≤ atoms.card, ∃ other : Layout Atom static next root,
      (∀ i, other.names (.inl i) = layout.names (.inl i)) ∧
      ∀ a ∈ atoms, a ∈ root ∨ ∃ i, other.names i = a := by
  classical
  let fixed := Finset.univ.image (fun i : Fin static => layout.names (.inl i))
  let extra := atoms \ (root ∪ fixed)
  let enumerate := (Fintype.equivFin {a : Atom // a ∈ extra}).symm
  let count := Fintype.card {a : Atom // a ∈ extra}
  let name (i : Fin count) : Atom := (enumerate i).val
  have apart (i : Fin count) : name i ∉ root ∪ fixed :=
    (Finset.mem_sdiff.mp (enumerate i).property).2
  have injective : Function.Injective name := by
    intro i j same
    exact enumerate.injective (Subtype.ext same)
  have different (i : Fin static) (j : Fin count) : layout.names (.inl i) ≠ name j := by
    intro same
    apply apart j
    rw [← same]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  let names : (Fin static ⊕ Fin count) ↪ Atom :=
    ⟨Sum.elim (fun i => layout.names (.inl i)) name, by
      intro i j same
      cases i with
      | inl i =>
        cases j with
        | inl j => exact congrArg Sum.inl (Sum.inl.inj (layout.names.injective same))
        | inr j => exact False.elim (different i j same)
      | inr i =>
        cases j with
        | inl j => exact False.elim (different j i same.symm)
        | inr j => exact congrArg Sum.inr (injective same)⟩
  let other : Layout Atom static count root := ⟨names, by
    intro i
    cases i with
    | inl i => exact layout.outside (.inl i)
    | inr i => exact fun member => apart i (Finset.mem_union_left _ member)⟩
  refine ⟨count, ?_, other, fun _ => rfl, ?_⟩
  · simpa [count] using Finset.card_le_card (show extra ⊆ atoms from Finset.sdiff_subset)
  · intro a member
    by_cases atRoot : a ∈ root
    · exact Or.inl atRoot
    right
    by_cases atFixed : a ∈ fixed
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp atFixed
      exact ⟨.inl i, rfl⟩
    · have atExtra : a ∈ extra := Finset.mem_sdiff.mpr ⟨member, by simp [atRoot, atFixed]⟩
      refine ⟨.inr (enumerate.symm ⟨a, atExtra⟩), ?_⟩
      change (enumerate (enumerate.symm ⟨a, atExtra⟩)).val = a
      rw [Equiv.apply_symm_apply]

namespace WordEncoding

def support : List (Seed (unitDisplay Atom) root) → Finset Atom
  | [] => ∅
  | s :: rest => s.birth ∪ support rest

theorem birth_subset_support (w : List (Seed (unitDisplay Atom) root))
    (s : Seed (unitDisplay Atom) root) (member : s ∈ w) : s.birth ⊆ support w := by
  induction w with
  | nil => simp at member
  | cons t rest ih =>
    rcases List.mem_cons.mp member with rfl | member
    · exact Finset.subset_union_left
    · exact (ih member).trans Finset.subset_union_right

end WordEncoding

namespace ProgramEncoding

def support : Program (unitDisplay Atom) 1 root → Finset Atom
  | .var _ | .empty => ∅
  | .const w => WordEncoding.support w
  | .union p q | .inter p q => support p ∪ support q

theorem covered_of_support (layout : Layout Atom static fresh root)
    (p : Program (unitDisplay Atom) 1 root)
    (covered : ∀ a ∈ support p, a ∈ root ∨ ∃ i, layout.names i = a) : Covered layout p := by
  induction p with
  | var _ | empty => trivial
  | const w =>
    intro s member a atBirth
    exact covered a (WordEncoding.birth_subset_support w s member atBirth)
  | union p q hp hq | inter p q hp hq =>
    exact ⟨hp (fun a member => covered a (Finset.mem_union_left _ member)),
      hq (fun a member => covered a (Finset.mem_union_right _ member))⟩

theorem exists_common {arity : Nat} (layout : Layout Atom static fresh root)
    (programs : Fin arity → Program (unitDisplay Atom) 1 root) :
    ∃ next ≤ (Finset.univ.biUnion fun j => support (programs j)).card,
      ∃ other : Layout Atom static next root,
      (∀ i, other.names (.inl i) = layout.names (.inl i)) ∧
      ∀ j, Covered other (programs j) := by
  classical
  let atoms := Finset.univ.biUnion (fun j => support (programs j))
  obtain ⟨next, bound, other, fixed, covered⟩ := layout.exists_covering atoms
  refine ⟨next, bound, other, fixed, fun j => covered_of_support other (programs j) ?_⟩
  intro a member
  exact covered a (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, member⟩)

theorem exists_common_pairs {arity : Nat} (layout : Layout Atom static fresh root)
    (programs : Fin arity → Program (unitDisplay Atom) 1 root) :
    ∃ next, ∃ other : Layout Atom static next root,
      ∃ pairs : Fin arity → CallablePair static next,
        (∀ i, other.names (.inl i) = layout.names (.inl i)) ∧
        ∀ j, (pairs j).value other = (programs j).decode := by
  obtain ⟨next, _, other, fixed, covered⟩ := exists_common layout programs
  exact ⟨next, other, fun j => normalize other (programs j), fixed,
    fun j => normalize_value other (programs j) (covered j)⟩

end ProgramEncoding

theorem Unit.exists_common_pairs {arity : Nat} (layout : Layout Atom static fresh root)
    (values : Fin arity → Unit.Unary Atom root) :
    ∃ next, ∃ other : Layout Atom static next root,
      ∃ pairs : Fin arity → CallablePair static next,
        (∀ i, other.names (.inl i) = layout.names (.inl i)) ∧
        ∀ j, (pairs j).value other = values j := by
  classical
  choose programs decoded using fun j => Program.decode_surjective (values j)
  obtain ⟨next, other, pairs, fixed, represented⟩ := ProgramEncoding.exists_common_pairs layout programs
  exact ⟨next, other, pairs, fixed, fun j => (represented j).trans (decoded j)⟩

end MinervaOrder.FutureEvidence.Polynomial.Coefficients

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Layout.exists_covering' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Layout.exists_covering

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.WordEncoding.birth_subset_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.WordEncoding.birth_subset_support

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.ProgramEncoding.covered_of_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.ProgramEncoding.covered_of_support

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.ProgramEncoding.exists_common' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.ProgramEncoding.exists_common

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.ProgramEncoding.exists_common_pairs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.ProgramEncoding.exists_common_pairs

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Unit.exists_common_pairs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Unit.exists_common_pairs
