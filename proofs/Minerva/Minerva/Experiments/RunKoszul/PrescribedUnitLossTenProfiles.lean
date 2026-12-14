import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.ZMod.Basic

/-!
# The ten-name weight profiles for prescribed unit-shift losses

The characteristic bounds require five weight-two-or-four names and four
weight-three names. At size ten the remaining name either increases one of
those counts or has weight zero, one or five. The enumeration is by those
five cases and then by the number of weight-four names.
-/

namespace Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.TenDeletion

open scoped BigOperators

private def profileFamilies : List (Nat × List (ZMod 6)) :=
  [(6, [3, 3, 3, 3]), (5, [3, 3, 3, 3, 3]), (5, [3, 3, 3, 3, 0]),
    (5, [3, 3, 3, 3, 1]), (5, [3, 3, 3, 3, 5])]

private def profile (evens fours : Nat) (tail : List (ZMod 6)) : List (ZMod 6) :=
  List.replicate fours 4 ++ List.replicate (evens - fours) 2 ++ tail

/-- Canonical weights in certificate order. Index zero is the least
significant bit in a deletion mask. -/
def profiles : List (List (ZMod 6)) :=
  profileFamilies.flatMap fun (evens, tail) =>
    (List.range (evens + 1)).map fun fours => profile evens fours tail

/-- Read a canonical weight at a name index. Each listed profile has length
ten, so the default is never used for a listed profile. -/
def profileWeight (p : List (ZMod 6)) (i : Fin 10) : ZMod 6 :=
  (p[i.val]?).getD 0

theorem profiles_length : profiles.length = 31 := by decide

theorem profiles_nodup : profiles.Nodup := by decide

theorem profiles_nodup_multisets :
    (profiles.map fun p => (p : Multiset (ZMod 6))).Nodup := by decide

theorem profile_length {p : List (ZMod 6)} (listed : p ∈ profiles) : p.length = 10 :=
  (by decide : ∀ p ∈ profiles, p.length = 10) p listed

theorem profile_counts {p : List (ZMod 6)} (listed : p ∈ profiles) :
    5 ≤ p.count 2 + p.count 4 ∧ 4 ≤ p.count 3 :=
  (by decide : ∀ p ∈ profiles, 5 ≤ p.count 2 + p.count 4 ∧ 4 ≤ p.count 3) p listed

private def multiplicity {Name : Type*} [Fintype Name]
    (weight : Name → ZMod 6) (r : ZMod 6) : Nat :=
  (Finset.univ.filter fun x => weight x = r).card

private theorem sum_multiplicity {Name : Type*} [Fintype Name] (weight : Name → ZMod 6) :
    Fintype.card Name = multiplicity weight 0 + multiplicity weight 1 + multiplicity weight 2 +
      multiplicity weight 3 + multiplicity weight 4 + multiplicity weight 5 := by
  have total : Fintype.card Name = ∑ r : ZMod 6, multiplicity weight r :=
    Finset.card_eq_sum_card_fiberwise (by simp)
  rw [total, show (Finset.univ : Finset (ZMod 6)) = {0, 1, 2, 3, 4, 5} by decide]
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton]
  omega

private theorem even_count {Name : Type*} [Fintype Name] (weight : Name → ZMod 6) :
    (Finset.univ.filter fun x => weight x = 2 ∨ weight x = 4).card =
      multiplicity weight 2 + multiplicity weight 4 := by
  classical
  rw [Finset.filter_or, multiplicity, multiplicity, Finset.card_union_of_disjoint]
  exact Finset.disjoint_left.mpr fun _ h2 h4 =>
    (by decide : (2 : ZMod 6) ≠ 4) ((Finset.mem_filter.mp h2).2.symm.trans (Finset.mem_filter.mp h4).2)

private theorem count_profile {p : List (ZMod 6)} (length : p.length = 10) (r : ZMod 6) :
    multiplicity (profileWeight p) r = p.count r := by
  let v : List.Vector (ZMod 6) 10 := ⟨p, length⟩
  have get (i : Fin 10) : profileWeight p i = v.get i := by
    rw [profileWeight, List.getElem?_eq_getElem (length.symm ▸ i.isLt)]
    rfl
  simp only [multiplicity, get, Fin.card_filter_univ_eq_vector_get_eq_count]
  rfl

private theorem residue_cases : ∀ r : ZMod 6, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by
  decide

private theorem exists_profile_counts {Name : Type*} [Fintype Name]
    (weight : Name → ZMod 6) (size : Fintype.card Name = 10)
    (evens : 5 ≤ multiplicity weight 2 + multiplicity weight 4)
    (threes : 4 ≤ multiplicity weight 3) :
    ∃ p ∈ profiles, ∀ r, p.count r = multiplicity weight r := by
  have total := sum_multiplicity weight
  rw [size] at total
  have useFamily (e : Nat) (tail : List (ZMod 6)) (listed : (e, tail) ∈ profileFamilies)
      (he : multiplicity weight 2 + multiplicity weight 4 = e)
      (c0 : tail.count 0 = multiplicity weight 0) (c1 : tail.count 1 = multiplicity weight 1)
      (c3 : tail.count 3 = multiplicity weight 3) (c5 : tail.count 5 = multiplicity weight 5) :
      ∃ p ∈ profiles, ∀ r, p.count r = multiplicity weight r := by
    let k := multiplicity weight 4
    have c2 : tail.count 2 = 0 := (by decide : ∀ f ∈ profileFamilies, f.2.count 2 = 0) _ listed
    have c4 : tail.count 4 = 0 := (by decide : ∀ f ∈ profileFamilies, f.2.count 4 = 0) _ listed
    refine ⟨profile e k tail, List.mem_flatMap.mpr ⟨(e, tail), listed, ?_⟩, ?_⟩
    · exact List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩
    · intro r
      rcases residue_cases r with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (config := {decide := true}) only [profile, List.count_append, List.count_replicate,
          if_true, if_false] <;> omega
  by_cases six : multiplicity weight 2 + multiplicity weight 4 = 6
  · exact useFamily 6 [3, 3, 3, 3] (by decide) six (by change 0 = _; omega)
      (by change 0 = _; omega) (by change 4 = _; omega) (by change 0 = _; omega)
  have five : multiplicity weight 2 + multiplicity weight 4 = 5 := by omega
  by_cases fiveThrees : multiplicity weight 3 = 5
  · exact useFamily 5 [3, 3, 3, 3, 3] (by decide) five (by change 0 = _; omega)
      (by change 0 = _; omega) (by change 5 = _; omega) (by change 0 = _; omega)
  by_cases extraZero : multiplicity weight 0 = 1
  · exact useFamily 5 [3, 3, 3, 3, 0] (by decide) five (by change 1 = _; omega)
      (by change 0 = _; omega) (by change 4 = _; omega) (by change 0 = _; omega)
  by_cases extraOne : multiplicity weight 1 = 1
  · exact useFamily 5 [3, 3, 3, 3, 1] (by decide) five (by change 0 = _; omega)
      (by change 1 = _; omega) (by change 4 = _; omega) (by change 0 = _; omega)
  exact useFamily 5 [3, 3, 3, 3, 5] (by decide) five (by change 0 = _; omega)
    (by change 0 = _; omega) (by change 4 = _; omega) (by change 1 = _; omega)

/-- Every ten-name weighting with the two required counts is a listed
profile under a weight-preserving bijection. The bijection matches each
residue fiber, preserving distinct names with equal weights. -/
theorem exists_profile_equiv {Name : Type*} [Fintype Name] (weight : Name → ZMod 6)
    (size : Fintype.card Name = 10)
    (evens : 5 ≤ (Finset.univ.filter fun x => weight x = 2 ∨ weight x = 4).card)
    (threes : 4 ≤ (Finset.univ.filter fun x => weight x = 3).card) :
    ∃ p ∈ profiles, ∃ e : Fin 10 ≃ Name, ∀ i, weight (e i) = profileWeight p i := by
  obtain ⟨p, listed, same⟩ := exists_profile_counts weight size ((even_count weight) ▸ evens) threes
  let fiberEquiv (r : ZMod 6) : { i : Fin 10 // profileWeight p i = r } ≃ { x // weight x = r } :=
    Fintype.equivOfCardEq (by
      simp only [Fintype.card_subtype]
      exact (count_profile (profile_length listed) r).trans (same r))
  let equiv := (Equiv.sigmaFiberEquiv (profileWeight p)).symm.trans
    ((Equiv.sigmaCongrRight fiberEquiv).trans (Equiv.sigmaFiberEquiv weight))
  exact ⟨p, listed, equiv, fun i => (fiberEquiv (profileWeight p i) ⟨i, rfl⟩).2⟩

end Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.TenDeletion

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.TenDeletion.profiles_length' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.TenDeletion.profiles_length

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.TenDeletion.profiles_nodup' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.TenDeletion.profiles_nodup

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.TenDeletion.profiles_nodup_multisets' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.TenDeletion.profiles_nodup_multisets

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.TenDeletion.profile_length' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.TenDeletion.profile_length

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.TenDeletion.profile_counts' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.TenDeletion.profile_counts

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.TenDeletion.exists_profile_equiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.TenDeletion.exists_profile_equiv
