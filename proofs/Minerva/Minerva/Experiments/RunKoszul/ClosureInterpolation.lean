import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.ZMod.Basic

/-!
# Interpolation on finite closure families

Comparable last deletions identify the canonical removable generators of an
intersection-closed envelope. The zeta coefficient of an envelope member is
the alternating sum of the function over its deletion cube. Grouping these
coefficients by feasible closure identifies a nonzero monomial generating
a minimal hit in an intersection-closed feasible subfamily.
-/

namespace Minerva.Experiments.RunKoszul.ClosureInterpolation

open scoped BigOperators

variable {Name : Type*} [DecidableEq Name]

/-- The names that can be individually erased while staying in the envelope. -/
noncomputable def removable (envelope : Finset Name → Prop) (T : Finset Name) : Finset Name := by
  classical
  exact T.filter fun x => envelope (T.erase x)

theorem mem_removable {envelope : Finset Name → Prop} {T : Finset Name} {x : Name} :
    x ∈ removable envelope T ↔ x ∈ T ∧ envelope (T.erase x) := by
  classical
  exact Finset.mem_filter

private theorem removable_subset (envelope : Finset Name → Prop) (T : Finset Name) :
    removable envelope T ⊆ T := fun _ hx => (mem_removable.mp hx).1

/-- Every vertex of the deletion cube remains in the envelope. -/
theorem sdiff_mem_of_subset_removable {envelope : Finset Name → Prop}
    (inter : ∀ ⦃H T⦄, envelope H → envelope T → envelope (H ∩ T))
    {T S : Finset Name} (hT : envelope T) (hS : S ⊆ removable envelope T) :
    envelope (T \ S) := by
  induction S using Finset.induction_on with
  | empty => simpa using hT
  | insert x S _ ih =>
    have hx := mem_removable.mp (hS (Finset.mem_insert_self x S))
    have earlier := ih ((Finset.subset_insert x S).trans hS)
    have step := inter earlier hx.2
    have same : (T \ S) ∩ T.erase x = T \ insert x S := by
      rw [Finset.sdiff_insert, Finset.erase_eq T x, ← Finset.inter_sdiff_assoc,
        Finset.inter_eq_left.mpr Finset.sdiff_subset, Finset.erase_eq]
    rwa [same] at step

/-- The removable names generate their member even when the other member is
incomparable with it. -/
theorem removable_subset_iff {envelope : Finset Name → Prop}
    (inter : ∀ ⦃H T⦄, envelope H → envelope T → envelope (H ∩ T))
    (lastDeletion : ∀ ⦃H T⦄, envelope H → envelope T → H ⊂ T →
      ∃ x ∈ T, x ∉ H ∧ envelope (T.erase x))
    {T J : Finset Name} (hT : envelope T) (hJ : envelope J) :
    removable envelope T ⊆ J ↔ T ⊆ J := by
  refine ⟨fun contains => ?_, fun contains => (removable_subset envelope T).trans contains⟩
  have eq : J ∩ T = T := by
    by_contra unequal
    obtain ⟨x, hx, outside, erased⟩ := lastDeletion (inter hJ hT) hT
      (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, unequal⟩)
    exact outside (Finset.mem_inter.mpr ⟨contains (mem_removable.mpr ⟨hx, erased⟩), hx⟩)
  rw [← eq]
  exact Finset.inter_subset_left

private noncomputable def membersWithin (family : Finset Name → Prop) (K : Finset Name) :
    Finset (Finset Name) := by
  classical
  exact K.powerset.filter family

omit [DecidableEq Name] in
private theorem mem_membersWithin {family : Finset Name → Prop} {J K : Finset Name} :
    J ∈ membersWithin family K ↔ J ⊆ K ∧ family J := by
  classical
  simp [membersWithin]

private def lowerSum {R : Type*} [AddCommMonoid R] (family : Finset (Finset Name))
    (coeff : Finset Name → R) (J : Finset Name) : R :=
  ∑ T ∈ family, if T ⊆ J then coeff T else 0

/-- A zeta expansion can be solved by adding one member of maximal cardinality
at a time. Its new coefficient does not affect any previous member. -/
private theorem exists_zeta_coefficients {R : Type*} [AddCommGroup R]
    (family : Finset (Finset Name)) (f : Finset Name → R) :
    ∃ coeff, ∀ J ∈ family, lowerSum family coeff J = f J := by
  classical
  refine Finset.induction_on_max_value Finset.card family ?_ ?_
  · exact ⟨0, by simp⟩
  · intro T previous fresh largest ih
    obtain ⟨coeff, hCoeff⟩ := ih
    let updated (H : Finset Name) : R :=
      if H = T then f T - lowerSum previous coeff T else coeff H
    refine ⟨updated, ?_⟩
    intro J hJ
    have unchanged : lowerSum previous updated J = lowerSum previous coeff J := by
      unfold lowerSum
      apply Finset.sum_congr rfl
      intro H hH
      simp [updated, show H ≠ T from fun eq => fresh (eq ▸ hH)]
    change (∑ H ∈ insert T previous, if H ⊆ J then updated H else 0) = f J
    rw [Finset.sum_insert fresh]
    change (if T ⊆ J then updated T else 0) + lowerSum previous updated J = f J
    rw [unchanged]
    rcases Finset.mem_insert.mp hJ with rfl | inPrevious
    · simp [updated]
    · have notBelow : ¬ T ⊆ J := fun below =>
        fresh (Finset.eq_of_subset_of_card_le below (largest J inPrevious) ▸ inPrevious)
      rw [if_neg notBelow, zero_add, hCoeff J inPrevious]

/-- The alternating sum on the deletion cube at a finite set. -/
def signedCubeCoefficient {R : Type*} [CommRing R] (f : Finset Name → R)
    (T axes : Finset Name) : R :=
  ∑ S ∈ axes.powerset, (-1 : R) ^ S.card * f (T \ S)

private theorem signedCubeCoefficient_zmod_two (f : Finset Name → ZMod 2)
    (T axes : Finset Name) :
    signedCubeCoefficient f T axes = ∑ S ∈ axes.powerset, f (T \ S) := by
  have sign : (-1 : ZMod 2) = 1 := by decide
  simp [signedCubeCoefficient, sign]

/-- A zeta term survives a deletion cube exactly when its index is contained
in the starting member and contains every removable name. -/
private theorem sum_cube_term {R : Type*} [CommRing R] (T axes H : Finset Name) (c : R) :
    (∑ S ∈ axes.powerset, (-1 : R) ^ S.card * (if H ⊆ T \ S then c else 0)) =
      if H ⊆ T ∧ axes ⊆ H then c else 0 := by
  classical
  by_cases below : H ⊆ T
  · have filterEq : axes.powerset.filter (fun S => H ⊆ T \ S) = (axes \ H).powerset := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_sdiff, below, true_and,
        disjoint_comm (a := H) (b := S)]
    have count : (∑ S ∈ (axes \ H).powerset, (-1 : R) ^ S.card) = (0 : R) ^ (axes \ H).card := by
      simpa only [neg_add_cancel, Finset.prod_const] using
        (Finset.prod_add_one (f := fun _ : Name => (-1 : R)) (axes \ H)).symm
    simp only [mul_ite, mul_zero]
    rw [← Finset.sum_filter, filterEq, ← Finset.sum_mul, count]
    by_cases contains : axes ⊆ H
    · simp [below, contains, Finset.sdiff_eq_empty_iff_subset.mpr contains]
    · have diff : (axes \ H).card ≠ 0 :=
        Finset.card_ne_zero.mpr (Finset.sdiff_nonempty.mpr contains)
      simp [below, contains, zero_pow diff]
  · simp only [below, false_and, if_false]
    apply Finset.sum_eq_zero
    intro S _
    rw [if_neg fun h => below (h.trans Finset.sdiff_subset), mul_zero]

private theorem coefficient_eq_cube {R : Type*} [CommRing R] {envelope : Finset Name → Prop}
    (inter : ∀ ⦃H T⦄, envelope H → envelope T → envelope (H ∩ T))
    (lastDeletion : ∀ ⦃H T⦄, envelope H → envelope T → H ⊂ T →
      ∃ x ∈ T, x ∉ H ∧ envelope (T.erase x))
    {K T : Finset Name} (hT : T ∈ membersWithin envelope K)
    {f coeff : Finset Name → R}
    (expand : ∀ J ∈ membersWithin envelope K, lowerSum (membersWithin envelope K) coeff J = f J) :
    signedCubeCoefficient f T (removable envelope T) = coeff T := by
  classical
  have ⟨bounded, inEnvelope⟩ := mem_membersWithin.mp hT
  unfold signedCubeCoefficient
  calc
    _ = ∑ S ∈ (removable envelope T).powerset,
        (-1 : R) ^ S.card * lowerSum (membersWithin envelope K) coeff (T \ S) := by
      apply Finset.sum_congr rfl
      intro S hS
      rw [expand (T \ S) (mem_membersWithin.mpr
        ⟨Finset.sdiff_subset.trans bounded,
          sdiff_mem_of_subset_removable inter inEnvelope (Finset.mem_powerset.mp hS)⟩)]
    _ = ∑ H ∈ membersWithin envelope K,
        ∑ S ∈ (removable envelope T).powerset,
          (-1 : R) ^ S.card * (if H ⊆ T \ S then coeff H else 0) := by
      simp_rw [lowerSum, Finset.mul_sum]
      exact Finset.sum_comm
    _ = ∑ H ∈ membersWithin envelope K, if H = T then coeff H else 0 := by
      apply Finset.sum_congr rfl
      intro H hH
      rw [sum_cube_term]
      by_cases same : H = T
      · subst H
        simp [removable_subset]
      · have notBoth : ¬ (H ⊆ T ∧ removable envelope T ⊆ H) := fun both =>
          same (Finset.Subset.antisymm both.1 ((removable_subset_iff inter lastDeletion
            inEnvelope (mem_membersWithin.mp hH).2).mp both.2))
        simp [same, notBoth]
    _ = coeff T := by simp [hT]

private theorem signedCubeCoefficient_expands_membership {R : Type*} [CommRing R]
    {envelope : Finset Name → Prop} {K : Finset Name} (f : Finset Name → R)
    (inter : ∀ ⦃H T⦄, envelope H → envelope T → envelope (H ∩ T))
    (lastDeletion : ∀ ⦃H T⦄, envelope H → envelope T → H ⊂ T →
      ∃ x ∈ T, x ∉ H ∧ envelope (T.erase x))
    {J : Finset Name} (hJ : envelope J) (bounded : J ⊆ K) :
    (∑ T ∈ membersWithin envelope K, if removable envelope T ⊆ J
      then signedCubeCoefficient f T (removable envelope T) else 0) = f J := by
  classical
  obtain ⟨coeff, expand⟩ := exists_zeta_coefficients (membersWithin envelope K) f
  rw [← expand J (mem_membersWithin.mpr ⟨bounded, hJ⟩)]
  unfold lowerSum
  apply Finset.sum_congr rfl
  intro T hT
  simp only [removable_subset_iff inter lastDeletion (mem_membersWithin.mp hT).2 hJ,
    coefficient_eq_cube inter lastDeletion hT expand]

/-- Vanishing signed coefficients above the chosen degree give a bounded
membership expansion on the envelope. -/
theorem exists_interpolating_coefficients_signed {R : Type*} [CommRing R]
    {envelope : Finset Name → Prop} {K : Finset Name} {degree : Nat} (f : Finset Name → R)
    (inter : ∀ ⦃H T⦄, envelope H → envelope T → envelope (H ∩ T))
    (lastDeletion : ∀ ⦃H T⦄, envelope H → envelope T → H ⊂ T →
      ∃ x ∈ T, x ∉ H ∧ envelope (T.erase x))
    (vanish : ∀ ⦃T⦄, envelope T → T ⊆ K → degree < (removable envelope T).card →
      signedCubeCoefficient f T (removable envelope T) = 0) :
    ∃ terms : Finset (Finset Name), ∃ coeff : Finset Name → R,
      (∀ T ∈ terms, removable envelope T ⊆ K ∧ (removable envelope T).card ≤ degree) ∧
      ∀ ⦃J⦄, envelope J → J ⊆ K →
        (∑ T ∈ terms, if removable envelope T ⊆ J then coeff T else 0) = f J := by
  classical
  let family := membersWithin envelope K
  let terms := family.filter fun T => (removable envelope T).card ≤ degree
  refine ⟨terms, fun T => signedCubeCoefficient f T (removable envelope T), ?_, ?_⟩
  · intro T hT
    have ⟨member, small⟩ := Finset.mem_filter.mp hT
    exact ⟨(removable_subset envelope T).trans (mem_membersWithin.mp member).1, small⟩
  · intro J hJ bounded
    rw [← signedCubeCoefficient_expands_membership f inter lastDeletion hJ bounded]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro T member omitted
    have ⟨within, inEnvelope⟩ := mem_membersWithin.mp member
    have large : degree < (removable envelope T).card :=
      Nat.lt_of_not_ge fun small => omitted (Finset.mem_filter.mpr ⟨member, small⟩)
    change (if removable envelope T ⊆ J then signedCubeCoefficient f T (removable envelope T)
      else 0) = 0
    simp [vanish inEnvelope within large]

/-- Vanishing high-dimensional cube sums give a sum of membership monomials
of bounded degree on the part of the envelope below the finite bound. The
form used here evaluates a square-free monomial by containment of its support. -/
theorem exists_interpolating_coefficients {envelope : Finset Name → Prop} {K : Finset Name}
    {degree : Nat} (f : Finset Name → ZMod 2)
    (inter : ∀ ⦃H T⦄, envelope H → envelope T → envelope (H ∩ T))
    (lastDeletion : ∀ ⦃H T⦄, envelope H → envelope T → H ⊂ T →
      ∃ x ∈ T, x ∉ H ∧ envelope (T.erase x))
    (parity : ∀ ⦃T⦄, envelope T → T ⊆ K → degree < (removable envelope T).card →
      ∑ S ∈ (removable envelope T).powerset, f (T \ S) = 0) :
    ∃ terms : Finset (Finset Name), ∃ coeff : Finset Name → ZMod 2,
      (∀ T ∈ terms, removable envelope T ⊆ K ∧ (removable envelope T).card ≤ degree) ∧
      ∀ ⦃J⦄, envelope J → J ⊆ K →
        (∑ T ∈ terms, if removable envelope T ⊆ J then coeff T else 0) = f J := by
  apply exists_interpolating_coefficients_signed f inter lastDeletion
  intro T hT bounded large
  rw [signedCubeCoefficient_zmod_two]
  exact parity hT bounded large

private def Closes (feasible : Finset Name → Prop) (X H : Finset Name) : Prop :=
  feasible H ∧ ∀ ⦃J⦄, feasible J → (X ⊆ J ↔ H ⊆ J)

/-- A feasible upper bound admits a least feasible superset of each seed. -/
private theorem exists_closure {feasible : Finset Name → Prop}
    (inter : ∀ ⦃H T⦄, feasible H → feasible T → feasible (H ∩ T))
    {X K : Finset Name} (hK : feasible K) (hX : X ⊆ K) :
    ∃ H ⊆ K, Closes feasible X H := by
  classical
  let candidates := (membersWithin feasible K).filter fun H => X ⊆ H
  have top : K ∈ candidates := Finset.mem_filter.mpr
    ⟨mem_membersWithin.mpr ⟨Finset.Subset.rfl, hK⟩, hX⟩
  obtain ⟨H, hH, smallest⟩ := candidates.exists_min_image Finset.card ⟨K, top⟩
  have ⟨member, contains⟩ := Finset.mem_filter.mp hH
  have ⟨bounded, accepted⟩ := mem_membersWithin.mp member
  refine ⟨H, bounded, accepted, fun {J} hJ => ⟨fun containsSeed => ?_, contains.trans⟩⟩
  have both : H ∩ J ∈ candidates := Finset.mem_filter.mpr
    ⟨mem_membersWithin.mpr ⟨Finset.inter_subset_left.trans bounded, inter accepted hJ⟩,
      fun _ hx => Finset.mem_inter.mpr ⟨contains hx, containsSeed hx⟩⟩
  have eq : H ∩ J = H := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
    (smallest (H ∩ J) both)
  rw [← eq]
  exact Finset.inter_subset_right

omit [DecidableEq Name] in
private theorem closes_unique {feasible : Finset Name → Prop} {X H J : Finset Name}
    (hH : Closes feasible X H) (hJ : Closes feasible X J) : H = J := by
  have containsH := (hH.2 hH.1).mpr Finset.Subset.rfl
  have containsJ := (hJ.2 hJ.1).mpr Finset.Subset.rfl
  exact Finset.Subset.antisymm ((hH.2 hJ.1).mp containsJ) ((hJ.2 hH.1).mp containsH)

private theorem lowerSum_eq_self_of_zero_below {R : Type*} [AddCommMonoid R]
    (family : Finset (Finset Name)) (coeff : Finset Name → R) {J : Finset Name}
    (member : J ∈ family) (vanish : ∀ H ∈ family, H ⊂ J → coeff H = 0) :
    lowerSum family coeff J = coeff J := by
  classical
  unfold lowerSum
  calc
    _ = if J ⊆ J then coeff J else 0 := by
      apply Finset.sum_eq_single_of_mem J member
      intro H hH unequal
      by_cases below : H ⊆ J
      · rw [if_pos below, vanish H hH (Finset.ssubset_iff_subset_ne.mpr ⟨below, unequal⟩)]
      · exact if_neg below
    _ = _ := by simp

/-- Grouping by feasible closure finds an actual nonzero term for the
minimal feasible hit. -/
private theorem exists_generating_term_of_membership_sum {Index R : Type*} [AddCommMonoid R]
    {feasible : Finset Name → Prop} {K : Finset Name}
    (f : Finset Name → R)
    (inter : ∀ ⦃H T⦄, feasible H → feasible T → feasible (H ∩ T))
    (hK : feasible K) (hit : f K ≠ 0)
    (minimal : ∀ ⦃J⦄, feasible J → J ⊂ K → f J = 0)
    (terms : Finset Index) (support : Index → Finset Name) (coeff : Index → R)
    (bounded : ∀ i ∈ terms, support i ⊆ K)
    (expand : ∀ ⦃J⦄, feasible J → J ⊆ K →
      (∑ i ∈ terms, if support i ⊆ J then coeff i else 0) = f J) :
    ∃ i ∈ terms, Closes feasible (support i) K ∧ coeff i ≠ 0 := by
  classical
  let family := membersWithin feasible K
  let grouped (H : Finset Name) : R :=
    ∑ i ∈ terms, if Closes feasible (support i) H then coeff i else 0
  have groupedExpand : ∀ J ∈ family, lowerSum family grouped J = f J := by
    intro J hJ
    have ⟨inside, accepted⟩ := mem_membersWithin.mp hJ
    calc
      _ = ∑ H ∈ family, ∑ i ∈ terms,
          if H ⊆ J then (if Closes feasible (support i) H then coeff i else 0) else 0 := by
        unfold lowerSum grouped
        apply Finset.sum_congr rfl
        intro H _
        split <;> simp_all
      _ = ∑ i ∈ terms, ∑ H ∈ family,
          if H ⊆ J then (if Closes feasible (support i) H then coeff i else 0) else 0 :=
        Finset.sum_comm
      _ = ∑ i ∈ terms, if support i ⊆ J then coeff i else 0 := by
        apply Finset.sum_congr rfl
        intro i hi
        obtain ⟨C, below, closed⟩ := exists_closure inter hK (bounded i hi)
        have member : C ∈ family := mem_membersWithin.mpr ⟨below, closed.1⟩
        calc
          _ = if C ⊆ J then (if Closes feasible (support i) C then coeff i else 0) else 0 := by
            apply Finset.sum_eq_single_of_mem C member
            intro H _ unequal
            have notClosed : ¬ Closes feasible (support i) H := fun h =>
              unequal (closes_unique h closed)
            simp [notClosed]
          _ = _ := by simp only [if_pos closed, closed.2 accepted]
      _ = _ := expand accepted inside
  have zeroBelow : ∀ J ∈ family, J ⊂ K → grouped J = 0 := by
    intro J
    induction J using Finset.strongInductionOn with
    | _ J ih =>
      intro member strict
      have expanded := groupedExpand J member
      rw [lowerSum_eq_self_of_zero_below family grouped member
        (fun H hH smaller => ih H smaller hH (smaller.trans strict))] at expanded
      exact expanded.trans (minimal (mem_membersWithin.mp member).2 strict)
  have inFamily : K ∈ family := mem_membersWithin.mpr ⟨Finset.Subset.rfl, hK⟩
  have groupedK : grouped K = f K :=
    (lowerSum_eq_self_of_zero_below family grouped inFamily zeroBelow).symm.trans
      (groupedExpand K inFamily)
  by_contra none
  apply hit
  rw [← groupedK]
  unfold grouped
  apply Finset.sum_eq_zero
  intro i hi
  by_cases closed : Closes feasible (support i) K
  · rw [if_pos closed]
    by_contra nonzero
    exact none ⟨i, hi, closed, nonzero⟩
  · exact if_neg closed

/-- A minimal feasible nonzero value of a membership sum has a seed of no
larger degree. This grouping step uses only intersection closure of the
feasible family and works with coefficients in any additive commutative monoid. -/
theorem exists_seed_of_membership_sum {Index R : Type*} [AddCommMonoid R]
    {feasible : Finset Name → Prop} {K : Finset Name} {degree : Nat}
    (f : Finset Name → R)
    (inter : ∀ ⦃H T⦄, feasible H → feasible T → feasible (H ∩ T))
    (hK : feasible K) (hit : f K ≠ 0)
    (minimal : ∀ ⦃J⦄, feasible J → J ⊂ K → f J = 0)
    (terms : Finset Index) (support : Index → Finset Name) (coeff : Index → R)
    (small : ∀ i ∈ terms, support i ⊆ K ∧ (support i).card ≤ degree)
    (expand : ∀ ⦃J⦄, feasible J → J ⊆ K →
      (∑ i ∈ terms, if support i ⊆ J then coeff i else 0) = f J) :
    ∃ X ⊆ K, X.card ≤ degree ∧ ∀ ⦃J⦄, feasible J → (X ⊆ J ↔ K ⊆ J) := by
  obtain ⟨i, hi, closed, _⟩ := exists_generating_term_of_membership_sum f inter hK hit minimal
    terms support coeff (fun i hi => (small i hi).1) expand
  exact ⟨support i, (small i hi).1, (small i hi).2, closed.2⟩

/-- A minimal feasible hit has an actual envelope member whose removable
support generates the hit and whose signed cube coefficient is nonzero. -/
theorem exists_generating_cube_coefficient {R : Type*} [CommRing R]
    {envelope feasible : Finset Name → Prop} {K : Finset Name} (f : Finset Name → R)
    (envelopeInter : ∀ ⦃H T⦄, envelope H → envelope T → envelope (H ∩ T))
    (lastDeletion : ∀ ⦃H T⦄, envelope H → envelope T → H ⊂ T →
      ∃ x ∈ T, x ∉ H ∧ envelope (T.erase x))
    (feasibleInter : ∀ ⦃H T⦄, feasible H → feasible T → feasible (H ∩ T))
    (within : ∀ ⦃J⦄, feasible J → envelope J)
    (hK : feasible K) (hit : f K ≠ 0)
    (minimal : ∀ ⦃J⦄, feasible J → J ⊂ K → f J = 0) :
    ∃ T ⊆ K, envelope T ∧ signedCubeCoefficient f T (removable envelope T) ≠ 0 ∧
      ∀ ⦃J⦄, feasible J → (removable envelope T ⊆ J ↔ K ⊆ J) := by
  obtain ⟨T, hT, closed, nonzero⟩ :=
    exists_generating_term_of_membership_sum f feasibleInter hK hit minimal
      (membersWithin envelope K) (removable envelope)
      (fun T => signedCubeCoefficient f T (removable envelope T))
      (fun T member => (removable_subset envelope T).trans (mem_membersWithin.mp member).1)
      (fun _ accepted bounded =>
        signedCubeCoefficient_expands_membership f envelopeInter lastDeletion
          (within accepted) bounded)
  have ⟨bounded, inEnvelope⟩ := mem_membersWithin.mp hT
  exact ⟨T, bounded, inEnvelope, nonzero, closed.2⟩

/-- A bound on the degree of the signed coefficients bounds a generating
seed of every minimal feasible hit. -/
theorem exists_seed_of_cube_signed {R : Type*} [CommRing R]
    {envelope feasible : Finset Name → Prop} {K : Finset Name} {degree : Nat} (f : Finset Name → R)
    (envelopeInter : ∀ ⦃H T⦄, envelope H → envelope T → envelope (H ∩ T))
    (lastDeletion : ∀ ⦃H T⦄, envelope H → envelope T → H ⊂ T →
      ∃ x ∈ T, x ∉ H ∧ envelope (T.erase x))
    (feasibleInter : ∀ ⦃H T⦄, feasible H → feasible T → feasible (H ∩ T))
    (within : ∀ ⦃J⦄, feasible J → envelope J)
    (hK : feasible K) (hit : f K ≠ 0)
    (minimal : ∀ ⦃J⦄, feasible J → J ⊂ K → f J = 0)
    (vanish : ∀ ⦃T⦄, envelope T → T ⊆ K → degree < (removable envelope T).card →
      signedCubeCoefficient f T (removable envelope T) = 0) :
    ∃ X ⊆ K, X.card ≤ degree ∧ ∀ ⦃J⦄, feasible J → (X ⊆ J ↔ K ⊆ J) := by
  obtain ⟨T, bounded, hT, nonzero, closed⟩ := exists_generating_cube_coefficient
    f envelopeInter lastDeletion feasibleInter within hK hit minimal
  exact ⟨removable envelope T, (removable_subset envelope T).trans bounded,
    Nat.le_of_not_gt (fun large => nonzero (vanish hT bounded large)), closed⟩

/-- A minimal hit in the feasible subfamily has a seed bounded by the degree
certified on the envelope's deletion cubes. The minimal hit itself is a
sufficient bound for all finite sums used in the proof. -/
theorem exists_seed_of_cube_parity {envelope feasible : Finset Name → Prop}
    {K : Finset Name} {degree : Nat} (f : Finset Name → ZMod 2)
    (envelopeInter : ∀ ⦃H T⦄, envelope H → envelope T → envelope (H ∩ T))
    (lastDeletion : ∀ ⦃H T⦄, envelope H → envelope T → H ⊂ T →
      ∃ x ∈ T, x ∉ H ∧ envelope (T.erase x))
    (feasibleInter : ∀ ⦃H T⦄, feasible H → feasible T → feasible (H ∩ T))
    (within : ∀ ⦃J⦄, feasible J → envelope J)
    (hK : feasible K) (hit : f K ≠ 0)
    (minimal : ∀ ⦃J⦄, feasible J → J ⊂ K → f J = 0)
    (parity : ∀ ⦃T⦄, envelope T → T ⊆ K → degree < (removable envelope T).card →
      ∑ S ∈ (removable envelope T).powerset, f (T \ S) = 0) :
    ∃ X ⊆ K, X.card ≤ degree ∧ ∀ ⦃J⦄, feasible J → (X ⊆ J ↔ K ⊆ J) := by
  apply exists_seed_of_cube_signed f envelopeInter lastDeletion feasibleInter within hK hit minimal
  intro T hT bounded large
  rw [signedCubeCoefficient_zmod_two]
  exact parity hT bounded large

end Minerva.Experiments.RunKoszul.ClosureInterpolation

/--
info: 'Minerva.Experiments.RunKoszul.ClosureInterpolation.removable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.ClosureInterpolation.removable

/--
info: 'Minerva.Experiments.RunKoszul.ClosureInterpolation.mem_removable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.ClosureInterpolation.mem_removable

/--
info: 'Minerva.Experiments.RunKoszul.ClosureInterpolation.sdiff_mem_of_subset_removable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.ClosureInterpolation.sdiff_mem_of_subset_removable

/--
info: 'Minerva.Experiments.RunKoszul.ClosureInterpolation.removable_subset_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.ClosureInterpolation.removable_subset_iff

/--
info: 'Minerva.Experiments.RunKoszul.ClosureInterpolation.exists_interpolating_coefficients' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.ClosureInterpolation.exists_interpolating_coefficients

/--
info: 'Minerva.Experiments.RunKoszul.ClosureInterpolation.exists_seed_of_membership_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.ClosureInterpolation.exists_seed_of_membership_sum

/--
info: 'Minerva.Experiments.RunKoszul.ClosureInterpolation.exists_seed_of_cube_parity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.ClosureInterpolation.exists_seed_of_cube_parity

/--
info: 'Minerva.Experiments.RunKoszul.ClosureInterpolation.signedCubeCoefficient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.ClosureInterpolation.signedCubeCoefficient

/--
info: 'Minerva.Experiments.RunKoszul.ClosureInterpolation.exists_interpolating_coefficients_signed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.ClosureInterpolation.exists_interpolating_coefficients_signed

/--
info: 'Minerva.Experiments.RunKoszul.ClosureInterpolation.exists_generating_cube_coefficient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.ClosureInterpolation.exists_generating_cube_coefficient

/--
info: 'Minerva.Experiments.RunKoszul.ClosureInterpolation.exists_seed_of_cube_signed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.ClosureInterpolation.exists_seed_of_cube_signed
