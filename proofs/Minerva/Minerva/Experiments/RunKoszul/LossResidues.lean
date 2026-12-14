import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Data.Finset.NoncommProd
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Forbidden subset sums for a six-state loss

This module counts distinct removable names even when their weights coincide.
The history proof must supply the two forbidden sums for every nonempty
subset of its removable names.
-/

namespace Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.LossResidues

open scoped BigOperators

/-- The exact residue cap for a nonidentity hidden step. The zero entry is
used for the operational shortcut and is excluded from the arithmetic bound. -/
def cap (h : ZMod 6) : ℕ :=
  match h.val with
  | 0 => 0
  | 2 | 4 => 3
  | 3 => 2
  | _ => 4

theorem cap_table :
    cap 0 = 0 ∧ cap 1 = 4 ∧ cap 2 = 3 ∧ cap 3 = 2 ∧ cap 4 = 3 ∧ cap 5 = 4 := by
  decide

variable {Name : Type*} [DecidableEq Name]

private def sums (E : Finset Name) (weight : Name → ZMod 6) : Finset (ZMod 6) :=
  (E.powerset.erase ∅).image fun S => ∑ x ∈ S, weight x

private theorem mem_sums {E : Finset Name} {weight : Name → ZMod 6} {r : ZMod 6} :
    r ∈ sums E weight ↔ ∃ S ⊆ E, S.Nonempty ∧ (∑ x ∈ S, weight x) = r := by
  constructor
  · intro member
    obtain ⟨S, hs, total⟩ := Finset.mem_image.mp member
    obtain ⟨nonempty, sub⟩ := Finset.mem_erase.mp hs
    exact ⟨S, Finset.mem_powerset.mp sub, Finset.nonempty_iff_ne_empty.mpr nonempty, total⟩
  · rintro ⟨S, sub, nonempty, total⟩
    exact Finset.mem_image.mpr
      ⟨S, Finset.mem_erase.mpr ⟨nonempty.ne_empty, Finset.mem_powerset.mpr sub⟩, total⟩

private def extend (r : ZMod 6) (old : Finset (ZMod 6)) : Finset (ZMod 6) :=
  insert r (old ∪ old.image (r + ·))

private theorem sums_insert {x : Name} {E : Finset Name} (fresh : x ∉ E)
    (weight : Name → ZMod 6) :
    sums (insert x E) weight = extend (weight x) (sums E weight) := by
  ext r
  simp only [extend, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
  constructor
  · intro member
    obtain ⟨S, sub, nonempty, total⟩ := mem_sums.mp member
    by_cases included : x ∈ S
    · let rest := S.erase x
      have restSub : rest ⊆ E := by
        intro y hy
        exact (Finset.mem_insert.mp (sub (Finset.mem_of_mem_erase hy))).resolve_left
          (Finset.ne_of_mem_erase hy)
      have reinsert : insert x rest = S := Finset.insert_erase included
      have restNoX : x ∉ rest := Finset.notMem_erase x S
      have totalWithX : weight x + (∑ y ∈ rest, weight y) = r := by
        rw [← Finset.sum_insert restNoX, reinsert, total]
      rcases rest.eq_empty_or_nonempty with empty | inhabited
      · left
        simpa [empty] using totalWithX.symm
      · exact Or.inr (Or.inr ⟨_, mem_sums.mpr ⟨rest, restSub, inhabited, rfl⟩, totalWithX⟩)
    · right
      left
      refine mem_sums.mpr ⟨S, ?_, nonempty, total⟩
      intro y hy
      exact (Finset.mem_insert.mp (sub hy)).resolve_left (fun equal => included (equal ▸ hy))
  · rintro (rfl | old | ⟨t, old, rfl⟩)
    · exact mem_sums.mpr ⟨{x}, by simp, by simp, by simp⟩
    · obtain ⟨S, sub, nonempty, total⟩ := mem_sums.mp old
      exact mem_sums.mpr ⟨S, sub.trans (Finset.subset_insert x E), nonempty, total⟩
    · obtain ⟨S, sub, _, total⟩ := mem_sums.mp old
      refine mem_sums.mpr ⟨insert x S, Finset.insert_subset_insert x sub, ⟨x, by simp⟩, ?_⟩
      rw [Finset.sum_insert (fun hx => fresh (sub hx)), total]

/-- Reachable residue sets after a given number of names, pruning an entire
branch once it has either forbidden sum. Multiplicity is retained by steps. -/
private def possible (h : ZMod 6) : ℕ → Finset (Finset (ZMod 6))
  | 0 => {∅}
  | n + 1 =>
    (((possible h n).product (Finset.univ : Finset (ZMod 6))).image
      fun (old, next) => extend next old).filter fun residues => 0 ∉ residues ∧ -h ∉ residues

private theorem sums_possible (h : ZMod 6) (E : Finset Name) (weight : Name → ZMod 6) :
    (0 ∉ sums E weight ∧ -h ∉ sums E weight) →
      sums E weight ∈ possible h E.card := by
  induction E using Finset.induction_on with
  | empty => simp [sums, possible]
  | insert x E fresh ih =>
      rw [Finset.card_insert_of_notMem fresh, sums_insert fresh]
      intro avoid
      have persists : sums E weight ⊆ extend (weight x) (sums E weight) := by
        intro r hr
        simp [extend, hr]
      have previous := ih ⟨fun h => avoid.1 (persists h), fun h => avoid.2 (persists h)⟩
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_image.mpr
        ⟨(sums E weight, weight x), Finset.mem_product.mpr ⟨previous, Finset.mem_univ _⟩,
          rfl⟩, avoid⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1200000 in
private theorem exhausted (h : ZMod 6) (nonzero : h ≠ 0) :
    possible h (cap h + 1) = ∅ := by
  fin_cases h <;> first | contradiction | decide

/-- An oversized collection of removable names has a nonempty deletion
with total shift zero or the negative of the hidden shift. -/
theorem over_cap_has_forbidden_sum (h : ZMod 6) (nonzero : h ≠ 0)
    (E : Finset Name) (weight : Name → ZMod 6) (large : cap h < E.card) :
    ∃ S ⊆ E, S.Nonempty ∧
      ((∑ x ∈ S, weight x) = 0 ∨ (∑ x ∈ S, weight x) = -h) := by
  obtain ⟨small, sub, count⟩ := Finset.exists_subset_card_eq large
  by_contra absent
  have avoid : 0 ∉ sums small weight ∧ -h ∉ sums small weight := by
    constructor <;> intro member
    · obtain ⟨S, inside, nonempty, total⟩ := mem_sums.mp member
      exact absent ⟨S, inside.trans sub, nonempty, Or.inl total⟩
    · obtain ⟨S, inside, nonempty, total⟩ := mem_sums.mp member
      exact absent ⟨S, inside.trans sub, nonempty, Or.inr total⟩
  have viable := sums_possible h small weight avoid
  rw [count, exhausted h nonzero] at viable
  exact Finset.notMem_empty _ viable

/-- The arithmetic bound used by the minimal-loss proof. -/
theorem card_le_cap (h : ZMod 6) (nonzero : h ≠ 0) (E : Finset Name)
    (weight : Name → ZMod 6)
    (avoid : ∀ S ⊆ E, S.Nonempty →
      (∑ x ∈ S, weight x) ≠ 0 ∧ (∑ x ∈ S, weight x) ≠ -h) : E.card ≤ cap h := by
  apply Nat.le_of_not_gt
  intro large
  obtain ⟨S, sub, nonempty, forbidden⟩ := over_cap_has_forbidden_sum h nonzero E weight large
  rcases forbidden with zero | shift
  · exact (avoid S sub nonempty).1 zero
  · exact (avoid S sub nonempty).2 shift

/-- The extremal multisets are repetitions of one or its negative. -/
def sharpWeight (h : ZMod 6) : ZMod 6 :=
  if h = 4 ∨ h = 5 then 5 else 1

set_option maxRecDepth 4096 in
private theorem sharp_avoids (h : ZMod 6) (nonzero : h ≠ 0) :
    let E : Finset (Fin (cap h)) := Finset.univ
    let weight : Fin (cap h) → ZMod 6 := fun _ => sharpWeight h
    0 ∉ sums E weight ∧ -h ∉ sums E weight := by
  fin_cases h <;> first | contradiction | decide

/-- Each nonzero residue cap is attained at the subset-sum level. Realizing
these weights by a history is a separate sharpness proof. -/
theorem sharp (h : ZMod 6) (nonzero : h ≠ 0) (S : Finset (Fin (cap h)))
    (nonempty : S.Nonempty) :
    (∑ _x ∈ S, sharpWeight h) ≠ 0 ∧ (∑ _x ∈ S, sharpWeight h) ≠ -h := by
  have avoids := sharp_avoids h nonzero
  exact ⟨fun bad => avoids.1 (mem_sums.mpr ⟨S, Finset.subset_univ _, nonempty, bad⟩),
    fun bad => avoids.2 (mem_sums.mpr ⟨S, Finset.subset_univ _, nonempty, bad⟩)⟩

/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.LossResidues.cap_table' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms cap_table

/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.LossResidues.over_cap_has_forbidden_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms over_cap_has_forbidden_sum

/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.LossResidues.card_le_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms card_le_cap

/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.LossResidues.sharp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms sharp

section FiniteStates

variable {M State : Type*} [Monoid M] [MulAction M State]

private def effect (weight : Name → M) (commutes : ∀ a b, Commute (weight a) (weight b))
    (S : Finset Name) : M :=
  S.noncommProd weight (fun a _ b _ _ => commutes a b)

/-- The state of the remaining names after a subset of their effects is
removed. The action already includes any mandatory names in `initial`. -/
def remainingState (initial : State) (weight : Name → M)
    (commutes : ∀ a b, Commute (weight a) (weight b)) (E deleted : Finset Name) : State :=
  effect weight commutes (E \ deleted) • initial

private theorem restore (initial : State) (weight : Name → M)
    (commutes : ∀ a b, Commute (weight a) (weight b)) {E deleted returned : Finset Name}
    (inside : deleted ⊆ E) (part : returned ⊆ deleted) :
    effect weight commutes returned • remainingState initial weight commutes E deleted =
      remainingState initial weight commutes E (deleted \ returned) := by
  have disjoint : Disjoint returned (E \ deleted) :=
    Finset.disjoint_left.mpr (fun _ hx hy => (Finset.mem_sdiff.mp hy).2 (part hx))
  have restored : returned ∪ (E \ deleted) = E \ (deleted \ returned) := by
    ext x
    by_cases hx : x ∈ returned
    · simp [hx, inside (part hx)]
    · simp [hx]
  have productUnion : effect weight commutes (returned ∪ (E \ deleted)) =
      effect weight commutes returned * effect weight commutes (E \ deleted) :=
    Finset.noncommProd_union_of_disjoint disjoint weight _
  unfold remainingState
  rw [← mul_smul, ← productUnion, restored]

/-- A finite commuting action has room for every deletion prefix and the
omitted state. The history bridge must supply `different` from minimality and
`omits` from the pair declaration on the feasible deletions. -/
theorem card_add_two_le_state_card [Fintype State] (initial : State) (weight : Name → M)
    (commutes : ∀ a b, Commute (weight a) (weight b)) (E : Finset Name) (omitted : State)
    (different : ∀ S ⊆ E, S.Nonempty →
      remainingState initial weight commutes E S ≠ remainingState initial weight commutes E ∅)
    (omits : ∀ S ⊆ E, remainingState initial weight commutes E S ≠ omitted) :
    E.card + 2 ≤ Fintype.card State := by
  let deleted (i : Fin (E.card + 1)) : Finset Name := (E.toList.take i.val).toFinset
  have count (i : Fin (E.card + 1)) : (deleted i).card = i.val := by
    change (E.toList.take i.val).toFinset.card = i.val
    rw [List.toFinset_card_of_nodup ((List.take_sublist _ _).nodup E.nodup_toList)]
    exact List.length_take_of_le (by simpa using Nat.le_of_lt_succ i.isLt)
  have inside (i : Fin (E.card + 1)) : deleted i ⊆ E := by
    intro x hx
    exact Finset.mem_toList.mp
      ((List.take_sublist i.val E.toList).subset (List.mem_toFinset.mp hx))
  have nested {i j : Fin (E.card + 1)} (order : i ≤ j) : deleted i ⊆ deleted j := by
    intro x hx
    exact List.mem_toFinset.mpr
      (List.take_subset_take_left E.toList order (List.mem_toFinset.mp hx))
  let state (i : Fin (E.card + 1)) := remainingState initial weight commutes E (deleted i)
  have noCollision {i j : Fin (E.card + 1)} (lt : i < j) : state i ≠ state j := by
    intro same
    have more : (deleted i).card < (deleted j).card := by
      rw [count, count]
      exact lt
    apply different (deleted j \ deleted i) (Finset.sdiff_subset.trans (inside j))
      (Finset.sdiff_nonempty_of_card_lt_card more)
    calc
      remainingState initial weight commutes E (deleted j \ deleted i) =
          effect weight commutes (deleted i) • state j :=
        (restore initial weight commutes (inside j) (nested lt.le)).symm
      _ = effect weight commutes (deleted i) • state i := by rw [same]
      _ = remainingState initial weight commutes E ∅ := by
        change effect weight commutes (deleted i) •
            remainingState initial weight commutes E (deleted i) = _
        rw [restore initial weight commutes (inside i) (fun _ hx => hx), Finset.sdiff_self]
  have injective : Function.Injective state := by
    intro i j equal
    rcases lt_trichotomy i j with lt | rfl | gt
    · exact (noCollision lt equal).elim
    · rfl
    · exact (noCollision gt equal.symm).elim
  have excluded : omitted ∉ Set.range state := by
    rintro ⟨i, equal⟩
    exact omits (deleted i) (inside i) equal
  have enough : E.card + 1 < Fintype.card State := by
    simpa using Fintype.card_lt_of_injective_of_notMem state injective excluded
  exact Nat.succ_le_of_lt enough

/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.LossResidues.card_add_two_le_state_card' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms card_add_two_le_state_card

end FiniteStates

end Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.LossResidues
