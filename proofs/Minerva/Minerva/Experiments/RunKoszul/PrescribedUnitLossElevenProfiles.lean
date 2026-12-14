import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.ZMod.Basic

/-!
# The eleven-name weight profiles for prescribed unit-shift losses

The count bounds leave five possibilities for the numbers of even nonzero,
weight-three and odd non-three names after weight zero is excluded. Within
each of those cases, count the fives among the odd non-three names and the
fours among the even names. The resulting list orders the labels for replay.
-/

namespace Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.ElevenDeletion

open scoped BigOperators

private def profileFamilies : List (Nat × Nat × List (ZMod 6)) :=
  [(7, 4, []), (6, 5, []), (6, 4, [1]), (6, 4, [5]), (5, 5, [1]), (5, 5, [5]),
    (5, 4, [1, 1]), (5, 4, [1, 5]), (5, 4, [5, 5])]

private def profile (evens fours threes : Nat) (tail : List (ZMod 6)) : List (ZMod 6) :=
  List.replicate fours 4 ++ List.replicate (evens - fours) 2 ++ List.replicate threes 3 ++ tail

/-- Canonical weights in certificate order, with name zero at the low bit. -/
def profiles : List (List (ZMod 6)) :=
  profileFamilies.flatMap fun (evens, threes, tail) =>
    (List.range (evens + 1)).map fun fours => profile evens fours threes tail

/-- Read the weight at a name index. Every listed profile has eleven entries. -/
def profileWeight (p : List (ZMod 6)) (i : Fin 11) : ZMod 6 :=
  (p[i.val]?).getD 0

theorem profiles_length : profiles.length = 59 := by decide

theorem profiles_nodup : profiles.Nodup := by decide

theorem profiles_nodup_multisets :
    (profiles.map fun p => (p : Multiset (ZMod 6))).Nodup := by decide

theorem profile_length {p : List (ZMod 6)} (listed : p ∈ profiles) : p.length = 11 :=
  (by decide : ∀ p ∈ profiles, p.length = 11) p listed

theorem profile_counts {p : List (ZMod 6)} (listed : p ∈ profiles) :
    0 ∉ p ∧ 5 ≤ p.count 2 + p.count 4 ∧ 4 ≤ p.count 3 ∧
      (p.count 1 + p.count 5 = 0 → 5 < p.count 2 + p.count 4) :=
  (by decide : ∀ p ∈ profiles, 0 ∉ p ∧ 5 ≤ p.count 2 + p.count 4 ∧ 4 ≤ p.count 3 ∧
    (p.count 1 + p.count 5 = 0 → 5 < p.count 2 + p.count 4)) p listed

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

private theorem count_profile {p : List (ZMod 6)} (length : p.length = 11) (r : ZMod 6) :
    multiplicity (profileWeight p) r = p.count r := by
  let v : List.Vector (ZMod 6) 11 := ⟨p, length⟩
  have get (i : Fin 11) : profileWeight p i = v.get i := by
    rw [profileWeight, List.getElem?_eq_getElem (length.symm ▸ i.isLt)]
    rfl
  simp only [multiplicity, get, Fin.card_filter_univ_eq_vector_get_eq_count]
  rfl

private theorem residue_cases : ∀ r : ZMod 6, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by
  decide

private theorem exists_profile_counts {Name : Type*} [Fintype Name]
    (weight : Name → ZMod 6) (size : Fintype.card Name = 11)
    (zeroFree : ∀ i, weight i ≠ 0) (evens : 5 ≤ multiplicity weight 2 + multiplicity weight 4)
    (threes : 4 ≤ multiplicity weight 3)
    (strictEven : multiplicity weight 1 + multiplicity weight 5 = 0 →
      5 < multiplicity weight 2 + multiplicity weight 4) :
    ∃ p ∈ profiles, ∀ r, p.count r = multiplicity weight r := by
  have total := sum_multiplicity weight
  have c0 : multiplicity weight 0 = 0 := by simp [multiplicity, zeroFree]
  rw [size, c0, zero_add] at total
  have useFamily (e t : Nat) (tail : List (ZMod 6)) (listed : (e, t, tail) ∈ profileFamilies)
      (he : multiplicity weight 2 + multiplicity weight 4 = e) (ht : multiplicity weight 3 = t)
      (c1 : tail.count 1 = multiplicity weight 1) (c5 : tail.count 5 = multiplicity weight 5) :
      ∃ p ∈ profiles, ∀ r, p.count r = multiplicity weight r := by
    let k := multiplicity weight 4
    have tailOther : tail.count 0 = 0 ∧ tail.count 2 = 0 ∧ tail.count 3 = 0 ∧ tail.count 4 = 0 :=
      (by decide : ∀ f ∈ profileFamilies,
        f.2.2.count 0 = 0 ∧ f.2.2.count 2 = 0 ∧ f.2.2.count 3 = 0 ∧ f.2.2.count 4 = 0) _ listed
    obtain ⟨tailZero, tailTwo, tailThree, tailFour⟩ := tailOther
    refine ⟨profile e k t tail, List.mem_flatMap.mpr ⟨(e, t, tail), listed, ?_⟩, ?_⟩
    · exact List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩
    · intro r
      rcases residue_cases r with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (config := {decide := true}) only [profile, List.count_append, List.count_replicate,
          if_true, if_false, tailZero, tailTwo, tailThree, tailFour] <;> omega
  by_cases noOdd : multiplicity weight 1 + multiplicity weight 5 = 0
  · have strict := strictEven noOdd
    by_cases sevenEvens : multiplicity weight 2 + multiplicity weight 4 = 7
    · exact useFamily 7 4 [] (by decide) sevenEvens (by omega) (by simp; omega) (by simp; omega)
    · exact useFamily 6 5 [] (by decide) (by omega) (by omega) (by simp; omega) (by simp; omega)
  by_cases oneOdd : multiplicity weight 1 + multiplicity weight 5 = 1
  · by_cases sixEvens : multiplicity weight 2 + multiplicity weight 4 = 6
    · by_cases oneOne : multiplicity weight 1 = 1
      · exact useFamily 6 4 [1] (by decide) sixEvens (by omega)
          (by change 1 = _; omega) (by change 0 = _; omega)
      · exact useFamily 6 4 [5] (by decide) sixEvens (by omega)
          (by change 0 = _; omega) (by change 1 = _; omega)
    · by_cases oneOne : multiplicity weight 1 = 1
      · exact useFamily 5 5 [1] (by decide) (by omega) (by omega)
          (by change 1 = _; omega) (by change 0 = _; omega)
      · exact useFamily 5 5 [5] (by decide) (by omega) (by omega)
          (by change 0 = _; omega) (by change 1 = _; omega)
  by_cases twoOnes : multiplicity weight 1 = 2
  · exact useFamily 5 4 [1, 1] (by decide) (by omega) (by omega)
      (by change 2 = _; omega) (by change 0 = _; omega)
  by_cases oneOne : multiplicity weight 1 = 1
  · exact useFamily 5 4 [1, 5] (by decide) (by omega) (by omega)
      (by change 1 = _; omega) (by change 1 = _; omega)
  exact useFamily 5 4 [5, 5] (by decide) (by omega) (by omega)
    (by change 0 = _; omega) (by change 2 = _; omega)

/-- A weighting meeting the eleven-name count bounds has a bijection with a
listed profile that preserves weights and the distinct names in each fiber. -/
theorem exists_profile_equiv {Name : Type*} [Fintype Name] (weight : Name → ZMod 6)
    (size : Fintype.card Name = 11) (zeroFree : ∀ i, weight i ≠ 0)
    (evens : 5 ≤ (Finset.univ.filter fun x => weight x = 2 ∨ weight x = 4).card)
    (threes : 4 ≤ (Finset.univ.filter fun x => weight x = 3).card)
    (strictEven : (∀ i, weight i ≠ 1 ∧ weight i ≠ 5) →
      5 < (Finset.univ.filter fun x => weight x = 2 ∨ weight x = 4).card) :
    ∃ p ∈ profiles, ∃ e : Fin 11 ≃ Name, ∀ i, weight (e i) = profileWeight p i := by
  rw [even_count] at evens strictEven
  obtain ⟨p, listed, same⟩ := exists_profile_counts weight size zeroFree evens threes (by
    intro noOdd
    apply strictEven
    intro i
    have absent (r : ZMod 6) (count : multiplicity weight r = 0) : weight i ≠ r := by
      intro hit
      have present : i ∈ Finset.univ.filter (fun x => weight x = r) := by simp [hit]
      exact (Nat.ne_of_gt (Finset.card_pos.mpr ⟨i, present⟩)) count
    exact ⟨absent 1 (by omega), absent 5 (by omega)⟩)
  let fiberEquiv (r : ZMod 6) : { i : Fin 11 // profileWeight p i = r } ≃ { x // weight x = r } :=
    Fintype.equivOfCardEq (by
      simp only [Fintype.card_subtype]
      exact (count_profile (profile_length listed) r).trans (same r))
  let equiv := (Equiv.sigmaFiberEquiv (profileWeight p)).symm.trans
    ((Equiv.sigmaCongrRight fiberEquiv).trans (Equiv.sigmaFiberEquiv weight))
  exact ⟨p, listed, equiv, fun i => (fiberEquiv (profileWeight p i) ⟨i, rfl⟩).2⟩

end Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.ElevenDeletion

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.ElevenDeletion.profiles_nodup_multisets' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.ElevenDeletion.profiles_nodup_multisets

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.ElevenDeletion.exists_profile_equiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.ElevenDeletion.exists_profile_equiv
