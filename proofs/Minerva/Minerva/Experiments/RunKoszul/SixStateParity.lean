import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Parity of deletion cubes in six states

A deletion cube with four or more labeled coordinates has an even number of
zero-state vertices if every vertex avoids state two. The four-coordinate
case is a finite check. Splitting along each extra coordinate gives the
unbounded result.
-/

namespace Minerva.Experiments.RunKoszul.SixStateParity

open scoped BigOperators

/-- The zero-state indicator with values in characteristic two. -/
def zeroIndicator (r : ZMod 6) : ZMod 2 := if r = 0 then 1 else 0

/-- Enumerate vertices with multiplicity by making the two choices on each
axis. Repeated weights produce repeated entries. -/
private def states (base : ZMod 6) : List (ZMod 6) → List (ZMod 6)
  | [] => [base]
  | w :: rest => states base rest ++ states (base - w) rest

private def parity (base : ZMod 6) (axes : List (ZMod 6)) : ZMod 2 :=
  ((states base axes).map zeroIndicator).sum

private theorem parity_cons (base weight : ZMod 6) (axes : List (ZMod 6)) :
    parity base (weight :: axes) = parity base axes + parity (base - weight) axes := by
  simp [parity, states]

-- All six base states and all ordered quadruples of weights. Splitting the
-- first two quantifiers keeps each kernel reduction small.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem four_axes (r a : ZMod 6) :
    ∀ b c d : ZMod 6, 2 ∉ states r [a, b, c, d] → parity r [a, b, c, d] = 0 := by
  fin_cases r <;> fin_cases a <;> decide

private theorem parity_eq_zero (axes : List (ZMod 6)) (base : ZMod 6)
    (large : 4 ≤ axes.length) (avoids : 2 ∉ states base axes) : parity base axes = 0 := by
  induction axes generalizing base with
  | nil => simp at large
  | cons w rest ih =>
    by_cases enough : 4 ≤ rest.length
    · have sides : 2 ∉ states base rest ∧ 2 ∉ states (base - w) rest := by
        simpa only [states, List.mem_append, not_or] using avoids
      rw [parity_cons, ih base enough sides.1, ih (base - w) enough sides.2, add_zero]
    · have exactlyThree : rest.length = 3 := by
        simp only [List.length_cons] at large
        omega
      rcases rest with _ | ⟨a, _ | ⟨b, _ | ⟨c, tail⟩⟩⟩ <;> simp at exactlyThree
      subst tail
      exact four_axes base w a b c avoids

variable {Name : Type*} [DecidableEq Name]

private theorem exists_axes (names : Finset Name) (weight : Name → ZMod 6) :
    ∃ axes : List (ZMod 6), axes.length = names.card ∧ ∀ base : ZMod 6,
      ((∀ S ⊆ names, base - (∑ x ∈ S, weight x) ≠ 2) ↔ 2 ∉ states base axes) ∧
      (∑ S ∈ names.powerset, zeroIndicator (base - (∑ x ∈ S, weight x))) = parity base axes := by
  induction names using Finset.induction_on with
  | empty =>
    exact ⟨[], rfl, fun base => by simp [states, parity, ne_comm]⟩
  | insert a names fresh ih =>
    obtain ⟨axes, count, agrees⟩ := ih
    refine ⟨weight a :: axes, by simp [count, Finset.card_insert_of_notMem fresh], ?_⟩
    intro base
    have step (S : Finset Name) (sub : S ⊆ names) :
        base - (∑ x ∈ insert a S, weight x) = base - weight a - (∑ x ∈ S, weight x) := by
      rw [Finset.sum_insert (fun member => fresh (sub member)), sub_sub]
    constructor
    · rw [states, List.mem_append, not_or, ← (agrees base).1, ← (agrees (base - weight a)).1]
      constructor
      · intro avoids
        exact ⟨fun S sub => avoids S (sub.trans (Finset.subset_insert _ _)),
          fun S sub => step S sub ▸ avoids (insert a S) (Finset.insert_subset_insert a sub)⟩
      · rintro ⟨left, right⟩ S sub
        have vertex := Finset.mem_powerset.mpr sub
        rw [Finset.powerset_insert, Finset.mem_union] at vertex
        rcases vertex with member | member
        · exact left S (Finset.mem_powerset.mp member)
        · obtain ⟨T, oldMember, added⟩ := Finset.mem_image.mp member
          have inside := Finset.mem_powerset.mp oldMember
          rw [← added, step T inside]
          exact right T inside
    · rw [Finset.sum_powerset_insert fresh, (agrees base).2, parity_cons, ← (agrees (base - weight a)).2]
      congr 1
      exact Finset.sum_congr rfl (fun S member => congrArg zeroIndicator
        (step S (Finset.mem_powerset.mp member)))

/-- If every vertex avoids two, the zero-state indicator sums to zero on any
deletion cube of dimension at least four. Each summand is indexed by a
subset of names, so equal weights do not identify vertices. -/
theorem sum_zeroIndicator_sub_eq_zero (base : ZMod 6) (weight : Name → ZMod 6)
    (names : Finset Name) (large : 4 ≤ names.card)
    (avoids : ∀ S ⊆ names, base - (∑ x ∈ S, weight x) ≠ 2) :
    (∑ S ∈ names.powerset, zeroIndicator (base - (∑ x ∈ S, weight x))) = 0 := by
  obtain ⟨axes, count, agrees⟩ := exists_axes names weight
  exact (agrees base).2.trans (parity_eq_zero axes base (count.symm ▸ large) ((agrees base).1.mp avoids))

/-- The same parity statement for summing the weights that remain in a
fixed context after a subset of its removable names is deleted. -/
theorem sum_zeroIndicator_sdiff_eq_zero (source : ZMod 6) (weight : Name → ZMod 6)
    {context names : Finset Name} (within : names ⊆ context) (large : 4 ≤ names.card)
    (avoids : ∀ S ⊆ names, source + (∑ x ∈ context \ S, weight x) ≠ 2) :
    (∑ S ∈ names.powerset, zeroIndicator (source + (∑ x ∈ context \ S, weight x))) = 0 := by
  have delete (S : Finset Name) (sub : S ⊆ names) :
      source + (∑ x ∈ context \ S, weight x) =
        source + (∑ x ∈ context, weight x) - (∑ x ∈ S, weight x) := by
    rw [← Finset.sum_sdiff (sub.trans within), ← add_assoc, add_sub_cancel_right]
  calc
    _ = ∑ S ∈ names.powerset,
        zeroIndicator (source + (∑ x ∈ context, weight x) - (∑ x ∈ S, weight x)) :=
      Finset.sum_congr rfl (fun S member => congrArg zeroIndicator (delete S (Finset.mem_powerset.mp member)))
    _ = 0 := sum_zeroIndicator_sub_eq_zero _ weight names large (fun S sub => delete S sub ▸ avoids S sub)

/--
info: 'Minerva.Experiments.RunKoszul.SixStateParity.sum_zeroIndicator_sub_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_zeroIndicator_sub_eq_zero

/--
info: 'Minerva.Experiments.RunKoszul.SixStateParity.sum_zeroIndicator_sdiff_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_zeroIndicator_sdiff_eq_zero

end Minerva.Experiments.RunKoszul.SixStateParity
