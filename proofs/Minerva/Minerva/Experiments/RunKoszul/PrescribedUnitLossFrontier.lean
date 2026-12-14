import Minerva.Experiments.RunKoszul.PrescribedUnitLoss

/-!
# The nine-name frontier for prescribed unit-shift losses

A generating cube with at least five axes of weights two and four has a
smaller generator when every other contextual name has weight zero or
three. The signed coefficient bounds force this configuration when a
context has one name fewer than twice its rank.
-/

namespace Minerva.Experiments.RunKoszul.EndingCells.LiveHiding

open scoped BigOperators
open ClosureInterpolation (removable signedCubeCoefficient mem_removable)

section Deletions

variable {Name : Type*} [DecidableEq Name]

private theorem exists_sum_two {weight : Name → ZMod 6} {axes : Finset Name}
    (large : 1 < axes.card) (even : ∀ x ∈ axes, weight x = 2 ∨ weight x = 4) :
    ∃ U ⊆ axes, (∑ x ∈ U, weight x) = 2 := by
  by_cases hasTwo : ∃ x ∈ axes, weight x = 2
  · obtain ⟨x, present, two⟩ := hasTwo
    exact ⟨{x}, Finset.singleton_subset_iff.mpr present, by simpa using two⟩
  · obtain ⟨x, hx, y, hy, different⟩ := Finset.one_lt_card.mp large
    have four (z : Name) (present : z ∈ axes) : weight z = 4 :=
      (even z present).resolve_left (fun two => hasTwo ⟨z, present, two⟩)
    refine ⟨{x, y}, Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hy⟩, ?_⟩
    rw [Finset.sum_insert (by simpa using different), Finset.sum_singleton, four x hx, four y hy]
    decide

private theorem exists_short_zero_sum {weight : Name → ZMod 6} {axes : Finset Name}
    (large : 4 < axes.card) (even : ∀ x ∈ axes, weight x = 2 ∨ weight x = 4) :
    ∃ X ⊆ axes, X.Nonempty ∧ X.card ≤ 3 ∧ (∑ x ∈ X, weight x) = 0 ∧
      ∃ Z ⊆ X, (∑ x ∈ Z, weight x) = 2 := by
  by_cases mixed : (∃ x ∈ axes, weight x = 2) ∧ (∃ y ∈ axes, weight y = 4)
  · obtain ⟨⟨x, hx, two⟩, ⟨y, hy, four⟩⟩ := mixed
    have different : x ≠ y := by
      intro same
      exact (by decide : (2 : ZMod 6) ≠ 4) (two.symm.trans (same ▸ four))
    refine ⟨{x, y}, Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hy⟩,
      ⟨x, by simp⟩, by simp [different], ?_, {x}, by simp, by simpa using two⟩
    rw [Finset.sum_insert (by simpa using different), Finset.sum_singleton, two, four]
    decide
  · obtain ⟨X, within, count⟩ := Finset.exists_subset_card_eq (n := 3) (by omega : 3 ≤ axes.card)
    have uniform : ∃ w : ZMod 6, (w = 2 ∨ w = 4) ∧ ∀ x ∈ axes, weight x = w := by
      by_cases hasTwo : ∃ x ∈ axes, weight x = 2
      · exact ⟨2, Or.inl rfl, fun x hx =>
          (even x hx).resolve_right (fun four => mixed ⟨hasTwo, x, hx, four⟩)⟩
      · exact ⟨4, Or.inr rfl, fun x hx =>
          (even x hx).resolve_left (fun two => hasTwo ⟨x, hx, two⟩)⟩
    obtain ⟨w, hw, constant⟩ := uniform
    have sumX : (∑ x ∈ X, weight x) = 0 := by
      rw [Finset.sum_congr rfl (fun x hx => constant x (within hx)), Finset.sum_const, count]
      rcases hw with rfl | rfl <;> decide
    refine ⟨X, within, Finset.card_pos.mp (by omega), by omega, sumX, ?_⟩
    exact exists_sum_two (by omega) (fun x hx => even x (within hx))

private theorem sum_zeroes_and_threes {weight : Name → ZMod 6} {Y : Finset Name}
    (weights : ∀ x ∈ Y, weight x = 0 ∨ weight x = 3) :
    (∑ x ∈ Y, weight x) = 0 ∨ (∑ x ∈ Y, weight x) = 3 := by
  induction Y using Finset.induction_on with
  | empty => simp
  | @insert x Y fresh ih =>
    rw [Finset.sum_insert fresh]
    have prior := ih (fun y hy => weights y (Finset.mem_insert_of_mem hy))
    rcases weights x (Finset.mem_insert_self x Y) with w | w
    · rwa [w, zero_add]
    · rcases prior with zero | three
      · exact Or.inr (by rw [w, zero, add_zero])
      · exact Or.inl (by rw [w, three]; decide)

private theorem sum_eq_or_add_three {weight : Name → ZMod 6} {K axes D X : Finset Name}
    (weights : ∀ x ∈ K \ axes, weight x = 0 ∨ weight x = 3)
    (included : D ⊆ K) (part : D ∩ axes = X) :
    (∑ x ∈ D, weight x) = (∑ x ∈ X, weight x) ∨
      (∑ x ∈ D, weight x) = (∑ x ∈ X, weight x) + 3 := by
  have sub : X ⊆ D := part ▸ Finset.inter_subset_left
  have outside : ∀ x ∈ D \ X, weight x = 0 ∨ weight x = 3 := by
    intro x hx
    obtain ⟨inD, outX⟩ := Finset.mem_sdiff.mp hx
    exact weights x (Finset.mem_sdiff.mpr
      ⟨included inD, fun inAxes => outX (part ▸ Finset.mem_inter.mpr ⟨inD, inAxes⟩)⟩)
  rw [← Finset.sum_sdiff sub, add_comm]
  rcases sum_zeroes_and_threes outside with zero | three
  · exact Or.inl (by rw [zero, add_zero])
  · exact Or.inr (by rw [three])

private theorem exists_deletion_inter_eq {deletion : Finset Name → Prop} {axes X : Finset Name}
    (empty : deletion ∅) (union : ∀ ⦃D F⦄, deletion D → deletion F → deletion (D ∪ F))
    (single : ∀ x ∈ axes, ∃ D, deletion D ∧ D ∩ axes = {x}) (included : X ⊆ axes) :
    ∃ D, deletion D ∧ D ∩ axes = X := by
  induction X using Finset.induction_on with
  | empty => exact ⟨∅, empty, by simp⟩
  | @insert x X _ ih =>
    obtain ⟨Dx, hx, partX⟩ := single x (included (Finset.mem_insert_self x X))
    obtain ⟨D, hD, part⟩ := ih ((Finset.subset_insert x X).trans included)
    exact ⟨Dx ∪ D, union hx hD, by rw [Finset.union_inter_distrib_right, partX, part,
      Finset.singleton_union]⟩

private theorem sum_union_of_zero_sdiff {weight : Name → ZMod 6} {D P : Finset Name}
    (zero : ∀ x ∈ P \ D, weight x = 0) : (∑ x ∈ D ∪ P, weight x) = ∑ x ∈ D, weight x := by
  rw [← Finset.sum_sdiff (Finset.subset_union_left : D ⊆ D ∪ P),
    Finset.union_sdiff_left, Finset.sum_eq_zero zero, zero_add]

-- Read the envelope path backwards. A new deletion can keep weight two
-- by adding weight zero. Adding weight three would force forbidden weight five.
private theorem weight_eq_zero_on_path_sdiff {envelope : Finset Name → Prop}
    {weight : Name → ZMod 6} {K T D : Finset Name}
    (inter : ∀ ⦃H J⦄, envelope H → envelope J → envelope (H ∩ J))
    (lastDeletion : ∀ ⦃H J⦄, envelope H → envelope J → H ⊂ J →
      ∃ x ∈ J, x ∉ H ∧ envelope (J.erase x))
    (hT : envelope T) (hK : envelope K) (below : T ⊆ K)
    (weights : ∀ x ∈ K \ T, weight x = 0 ∨ weight x = 3)
    (avoidsFive : ∀ ⦃J⦄, J ⊆ K → envelope (K \ J) → (∑ x ∈ J, weight x) ≠ 5)
    (includedD : D ⊆ K) (pairD : envelope (K \ D)) (weightD : (∑ x ∈ D, weight x) = 2) :
    ∀ x ∈ (K \ T) \ D, weight x = 0 := by
  suffices absorb : ∀ R : Finset Name, envelope R → R ⊆ K → T ⊆ R →
      (∀ x ∈ (K \ R) \ D, weight x = 0) → ∀ x ∈ (K \ T) \ D, weight x = 0 by
    exact absorb K hK Finset.Subset.rfl below (by simp)
  intro R
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    intro hR belowR aboveT absorbed
    by_cases same : T = R
    · exact same ▸ absorbed
    obtain ⟨x, inR, outT, erased⟩ :=
      lastDeletion hT hR (Finset.ssubset_iff_subset_ne.mpr ⟨aboveT, same⟩)
    have keep : T ⊆ R.erase x := Finset.subset_erase.mpr ⟨aboveT, outT⟩
    have remove : K \ R.erase x = insert x (K \ R) := by
      rw [← Finset.sdiff_singleton_eq_erase, Finset.sdiff_sdiff_eq_sdiff_union
        (Finset.singleton_subset_iff.mpr (belowR inR)), Finset.union_singleton]
    exact ih _ (Finset.erase_ssubset inR) erased ((Finset.erase_subset x R).trans belowR) keep
      (by
        intro y hy
        rw [remove] at hy
        obtain ⟨removed, outD⟩ := Finset.mem_sdiff.mp hy
        rcases Finset.mem_insert.mp removed with same | prior
        · subst y
          rcases weights x (Finset.mem_sdiff.mpr ⟨belowR inR, outT⟩) with zero | three
          · exact zero
          · exfalso
            have paired : envelope (K \ (D ∪ (K \ R.erase x))) := by
              rw [Finset.sdiff_union_distrib, Finset.sdiff_sdiff_eq_self
                ((Finset.erase_subset x R).trans belowR)]
              exact inter pairD erased
            rw [remove, Finset.union_insert] at paired
            apply avoidsFive (Finset.insert_subset_iff.mpr
              ⟨belowR inR, Finset.union_subset includedD Finset.sdiff_subset⟩) paired
            have fresh : x ∉ D ∪ (K \ R) := by simp [outD, inR]
            rw [Finset.sum_insert fresh, three, sum_union_of_zero_sdiff absorbed, weightD]
            decide
        · exact absorbed y (Finset.mem_sdiff.mpr ⟨prior, outD⟩))

private theorem exists_generating_erase_of_even_cube
    {envelope feasible : Finset Name → Prop} {weight : Name → ZMod 6}
    {K T axes : Finset Name}
    (envelopeInter : ∀ ⦃H J⦄, envelope H → envelope J → envelope (H ∩ J))
    (lastDeletion : ∀ ⦃H J⦄, envelope H → envelope J → H ⊂ J →
      ∃ x ∈ J, x ∉ H ∧ envelope (J.erase x))
    (feasibleInter : ∀ ⦃H J⦄, feasible H → feasible J → feasible (H ∩ J))
    (within : ∀ ⦃J⦄, feasible J → envelope J)
    (hK : feasible K) (hT : envelope T) (below : T ⊆ K)
    (removableAxes : axes ⊆ removable envelope T) (large : 4 < axes.card)
    (even : ∀ x ∈ axes, weight x = 2 ∨ weight x = 4)
    (weights : ∀ x ∈ K \ axes, weight x = 0 ∨ weight x = 3)
    (avoidsFive : ∀ ⦃D⦄, D ⊆ K → envelope (K \ D) → (∑ x ∈ D, weight x) ≠ 5)
    (avoidsZero : ∀ ⦃D⦄, D ⊆ K → feasible (K \ D) → D.Nonempty → (∑ x ∈ D, weight x) ≠ 0)
    (generates : ∀ ⦃J⦄, feasible J → axes ⊆ J → K ⊆ J) :
    ∃ x ∈ axes, ∀ ⦃J⦄, feasible J → axes.erase x ⊆ J → K ⊆ J := by
  classical
  have inT : axes ⊆ T := fun _ hx => (mem_removable.mp (removableAxes hx)).1
  have inK := inT.trans below
  let deletion (D : Finset Name) := D ⊆ K ∧ feasible (K \ D)
  have union : ∀ ⦃D F : Finset Name⦄, deletion D → deletion F → deletion (D ∪ F) := by
    intro D F hd hf
    refine ⟨Finset.union_subset hd.1 hf.1, ?_⟩
    rw [Finset.sdiff_union_distrib]
    exact feasibleInter hd.2 hf.2
  by_contra none
  have singleton (x : Name) (hx : x ∈ axes) : ∃ D, deletion D ∧ D ∩ axes = {x} := by
    by_contra noDeletion
    apply none
    refine ⟨x, hx, ?_⟩
    intro J hJ keeps
    by_contra notAll
    have outJ : x ∉ J := by
      intro included
      apply notAll (generates hJ _)
      rw [← Finset.insert_erase hx]
      exact Finset.insert_subset_iff.mpr ⟨included, keeps⟩
    have axesPart : (K \ J) ∩ axes = {x} := by
      ext y
      simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨_, absent⟩, inAxes⟩
        by_contra different
        exact absent (keeps (Finset.mem_erase.mpr ⟨different, inAxes⟩))
      · rintro rfl
        exact ⟨⟨inK hx, outJ⟩, hx⟩
    have feasibleCompl : feasible (K \ (K \ J)) := by
      rw [Finset.sdiff_sdiff_self_left]
      exact feasibleInter hK hJ
    exact noDeletion ⟨K \ J, ⟨Finset.sdiff_subset, feasibleCompl⟩, axesPart⟩
  obtain ⟨X, inAxes, nonempty, short, sumX, Z, inX, sumZ⟩ := exists_short_zero_sum large even
  have empty : deletion ∅ := ⟨Finset.empty_subset _, by simpa using hK⟩
  obtain ⟨DZ, feasibleZ, partZ⟩ := exists_deletion_inter_eq empty union singleton (inX.trans inAxes)
  obtain ⟨DF, feasibleF, partF⟩ := exists_deletion_inter_eq empty union singleton
    (Finset.sdiff_subset.trans inAxes : X \ Z ⊆ axes)
  let D := DZ ∪ DF
  have feasibleD : deletion D := union feasibleZ feasibleF
  have partD : D ∩ axes = X := by
    change (DZ ∪ DF) ∩ axes = X
    rw [Finset.union_inter_distrib_right, partZ, partF, Finset.union_sdiff_of_subset inX]
  have sumDZ : (∑ x ∈ DZ, weight x) = 2 := by
    rcases sum_eq_or_add_three weights feasibleZ.1 partZ with same | extra
    · exact same.trans sumZ
    · exfalso
      apply avoidsFive feasibleZ.1 (within feasibleZ.2)
      rw [extra, sumZ]
      decide
  have sumD : (∑ x ∈ D, weight x) = 3 := by
    rcases sum_eq_or_add_three weights feasibleD.1 partD with same | extra
    · exfalso
      refine avoidsZero feasibleD.1 feasibleD.2 ?_ (same.trans sumX)
      obtain ⟨x, hx⟩ := nonempty
      exact ⟨x, (Finset.mem_inter.mp (partD.symm ▸ hx)).1⟩
    · rw [extra, sumX, zero_add]
  let P := K \ T
  have zeroOutsideZ : ∀ x ∈ P \ DZ, weight x = 0 :=
    weight_eq_zero_on_path_sdiff envelopeInter lastDeletion hT (within hK) below
      (fun _ hx => weights _ ((Finset.sdiff_subset_sdiff_right K inT) hx))
      avoidsFive feasibleZ.1 (within feasibleZ.2) sumDZ
  have zeroOutsideD : ∀ x ∈ P \ D, weight x = 0 :=
    fun x hx => zeroOutsideZ x ((Finset.sdiff_subset_sdiff_right P Finset.subset_union_left) hx)
  have room : 1 < (axes \ X).card := by
    rw [Finset.card_sdiff_of_subset inAxes]
    omega
  obtain ⟨U, free, sumU⟩ := exists_sum_two room (fun x hx => even x (Finset.mem_sdiff.mp hx).1)
  have Uaxes := free.trans Finset.sdiff_subset
  have cube : envelope (K \ (P ∪ U)) := by
    rw [← Finset.sdiff_sdiff_eq_sdiff_union (Uaxes.trans inK),
      Finset.sdiff_sdiff_eq_self (Finset.sdiff_subset.trans below : T \ U ⊆ K)]
    exact ClosureInterpolation.sdiff_mem_of_subset_removable envelopeInter hT
      (Uaxes.trans removableAxes)
  have pairDU : envelope (K \ (D ∪ P ∪ U)) := by
    rw [Finset.union_assoc, Finset.sdiff_union_distrib]
    exact envelopeInter (within feasibleD.2) cube
  have disjoint : Disjoint (D ∪ P) U := Finset.disjoint_left.mpr fun x hx hy => by
    rcases Finset.mem_union.mp hx with inD | inP
    · have ⟨inAxes, outX⟩ := Finset.mem_sdiff.mp (free hy)
      exact outX (partD ▸ Finset.mem_inter.mpr ⟨inD, inAxes⟩)
    · exact (Finset.mem_sdiff.mp inP).2 (inT (Uaxes hy))
  apply avoidsFive (Finset.union_subset (Finset.union_subset feasibleD.1 Finset.sdiff_subset)
    (Uaxes.trans inK)) pairDU
  rw [Finset.sum_union disjoint, sum_union_of_zero_sdiff zeroOutsideD, sumD, sumU]
  decide

end Deletions

universe v

variable {Event : Type v} [DecidableEq Event]
variable {A : Automaton (ZMod 6) Event} {source : ZMod 6} {weight : Event → ZMod 6}
variable [∀ state a b, Decidable (A.declared state a b)]

/-- A rank lower bound above four requires at least twice as many
contextual names. If every weight is zero, two, three or four, the count
of weight-two-or-four names strictly exceeds that rank lower bound. -/
theorem prescribed_unit_rank_frontier
    {total residual : RunClass A source} {hidden a b : Event} {K : Finset Event} {r : Nat}
    (translation : ActsByTranslations A weight) (inverse : InverseCube A source)
    (distinct : Distinct total) (ending : Snoc residual hidden total)
    (mask : ∀ state, A.declared state a b ↔ state ≠ 1)
    (feasible : FeasibleContext total residual hidden K a b)
    (zero : source + (∑ x ∈ K, weight x) = 0)
    (minimal : ∀ ⦃J⦄, J ⊂ K → FeasibleContext total residual hidden J a b →
      source + (∑ x ∈ J, weight x) ≠ 0)
    (large : 4 < r) (rankAtLeast : ∀ ⦃X⦄, ContextClosure total residual hidden a b X K → r ≤ X.card) :
    2 * r ≤ K.card ∧
      ((∀ x ∈ K, weight x = 0 ∨ weight x = 2 ∨ weight x = 3 ∨ weight x = 4) →
        r < (K.filter fun x => weight x = 2 ∨ weight x = 4).card) := by
  classical
  have residualDistinct := distinct_of_snoc distinct ending
  have referenceSquare : ActualSquare residual K a b := by
    obtain ⟨_, context⟩ := feasible
    exact context.square
  let envelope := PairFaceEnvelope residual K a b
  let feasibleBelow (J : Finset Event) := FeasibleContext total residual hidden J a b ∧ J ⊆ K
  have envelopeInter : ∀ ⦃H J⦄, envelope H → envelope J → envelope (H ∩ J) :=
    fun _ _ hH hJ => hH.inter inverse residualDistinct hJ
  have lastDeletion : ∀ ⦃H J⦄, envelope H → envelope J → H ⊂ J →
      ∃ x ∈ J, x ∉ H ∧ envelope (J.erase x) :=
    fun _ _ hH hJ sub => PairFaceEnvelope.exists_erase inverse residualDistinct referenceSquare hH hJ sub
  have feasibleInter : ∀ ⦃H J⦄, feasibleBelow H → feasibleBelow J → feasibleBelow (H ∩ J) :=
    fun _ _ hH hJ => ⟨hH.1.inter inverse distinct ending hJ.1, Finset.inter_subset_left.trans hH.2⟩
  have within : ∀ ⦃J⦄, feasibleBelow J → envelope J := fun _ hJ => hJ.1.pairFaceEnvelope hJ.2
  have closes {X : Finset Event} (sub : X ⊆ K)
      (generates : ∀ ⦃J⦄, feasibleBelow J → X ⊆ J → K ⊆ J) :
      ContextClosure total residual hidden a b X K := by
    refine ⟨feasible, sub, fun J hJ keeps => ?_⟩
    exact (generates ⟨hJ.inter inverse distinct ending feasible, Finset.inter_subset_right⟩
      (Finset.subset_inter keeps sub)).trans Finset.inter_subset_left
  have avoidsOne {J : Finset Event} (member : envelope J) :
      source + (∑ x ∈ J, weight x) ≠ 1 :=
    (mask _).mp (member.declared_sum inverse translation residualDistinct referenceSquare)
  have cubeAvoids {T : Finset Event} (member : envelope T) :
      ∀ S ⊆ removable envelope T, source + (∑ x ∈ T \ S, weight x) ≠ 1 :=
    fun _ included =>
      avoidsOne (ClosureInterpolation.sdiff_mem_of_subset_removable envelopeInter member included)
  let indicator (R : Type) [CommRing R] (J : Finset Event) : R :=
    if source + (∑ x ∈ J, weight x) = 0 then 1 else 0
  have generatingCube (R : Type) [CommRing R] [Nontrivial R] :
      ∃ T ⊆ K, envelope T ∧
        signedCubeCoefficient (indicator R) T (removable envelope T) ≠ 0 ∧
        ContextClosure total residual hidden a b (removable envelope T) K := by
    obtain ⟨T, sub, member, nonzero, generates⟩ :=
      ClosureInterpolation.exists_generating_cube_coefficient (indicator R)
        envelopeInter lastDeletion feasibleInter within ⟨feasible, Finset.Subset.rfl⟩
        (by simp [indicator, zero])
        (fun _ possible proper => by simp [indicator, minimal proper possible.1])
    exact ⟨T, sub, member, nonzero, closes (fun _ hx => sub (mem_removable.mp hx).1)
      (fun _ hJ keeps => (generates hJ).mp keeps)⟩
  let evens := K.filter (fun x => weight x = 2 ∨ weight x = 4)
  let threes := K.filter (fun x => weight x = 3)
  obtain ⟨T, Tsub, hT, nonzeroTwo, closesTwo⟩ := generatingCube (ZMod 2)
  let axes := removable envelope T
  have axesInT : axes ⊆ T := fun _ hx => (mem_removable.mp hx).1
  have axesInK := axesInT.trans Tsub
  have rankAxes : r ≤ axes.card := rankAtLeast closesTwo
  have manyAxes : 4 < axes.card := large.trans_le rankAxes
  have evenAxes (x : Event) (hx : x ∈ axes) : weight x = 2 ∨ weight x = 4 := by
    by_contra notEven
    apply nonzeroTwo
    exact UnitShiftCubes.sum_signed_zeroIndicator_sdiff_eq_zero_mod_two source weight
      axesInT manyAxes (cubeAvoids hT)
      ⟨x, hx, fun two => notEven (Or.inl two), fun four => notEven (Or.inr four)⟩
  have axesInEvens : axes ⊆ evens := fun x hx => Finset.mem_filter.mpr ⟨axesInK hx, evenAxes x hx⟩
  have needEvens : r ≤ evens.card := rankAxes.trans (Finset.card_le_card axesInEvens)
  have needThrees : r ≤ threes.card + 1 := by
    obtain ⟨J, Jsub, hJ, nonzeroThree, closesThree⟩ := generatingCube (ZMod 3)
    let support := removable envelope J
    have supportInJ : support ⊆ J := fun _ hx => (mem_removable.mp hx).1
    have countSupport : r ≤ support.card := rankAtLeast closesThree
    have counted : (support.filter (fun x => weight x = 3)).card ≤ threes.card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (supportInJ.trans Jsub))
    have partition : (support.filter (fun x => weight x = 3)).card +
        (support.filter (fun x => weight x ≠ 3)).card = support.card :=
      Finset.card_filter_add_card_filter_not (s := support) (fun x => weight x = 3)
    by_contra few
    have tooMany : 1 < (support.filter (fun x => weight x ≠ 3)).card := by omega
    apply nonzeroThree
    exact UnitShiftCubes.sum_signed_zeroIndicator_sdiff_eq_zero_mod_three source weight
      supportInJ (large.trans_le countSupport) (cubeAvoids hJ) tooMany
  have disjoint : Disjoint evens threes := Finset.disjoint_left.mpr fun x he ht => by
    have even := (Finset.mem_filter.mp he).2
    rw [(Finset.mem_filter.mp ht).2] at even
    exact (by decide : ¬ ((3 : ZMod 6) = 2 ∨ (3 : ZMod 6) = 4)) even
  have unionSub : evens ∪ threes ⊆ K := Finset.union_subset
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have cardUnion := Finset.card_union_of_disjoint disjoint
  have totalCount : evens.card + threes.card ≤ K.card := cardUnion ▸ Finset.card_le_card unionSub
  have impossible (evenAtMost : evens.card ≤ r)
      (weights : ∀ x ∈ K \ evens, weight x = 0 ∨ weight x = 3) : False := by
    have same : axes = evens := Finset.eq_of_subset_of_card_le axesInEvens (evenAtMost.trans rankAxes)
    have outsideWeights : ∀ x ∈ K \ axes, weight x = 0 ∨ weight x = 3 := by
      rw [same]
      exact weights
    have stateAfter {D : Finset Event} (sub : D ⊆ K) :
        source + (∑ x ∈ K \ D, weight x) = -(∑ x ∈ D, weight x) := by
      calc
        _ = source + (∑ x ∈ K, weight x) - (∑ x ∈ D, weight x) := by
          rw [← Finset.sum_sdiff sub, ← add_assoc, add_sub_cancel_right]
        _ = _ := by rw [zero, zero_sub]
    have avoidsFive {D : Finset Event} (sub : D ⊆ K) (pair : envelope (K \ D)) :
        (∑ x ∈ D, weight x) ≠ 5 := by
      intro sumD
      apply avoidsOne pair
      rw [stateAfter sub, sumD]
      decide
    have avoidsZero {D : Finset Event} (sub : D ⊆ K) (hD : feasibleBelow (K \ D))
        (present : D.Nonempty) : (∑ x ∈ D, weight x) ≠ 0 := by
      intro sumD
      obtain ⟨x, hx⟩ := present
      have proper : K \ D ⊂ K := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun same =>
        (Finset.mem_sdiff.mp (same.symm ▸ sub hx)).2 hx⟩
      exact minimal proper hD.1 (by rw [stateAfter sub, sumD, neg_zero])
    obtain ⟨x, hx, generates⟩ := exists_generating_erase_of_even_cube
      envelopeInter lastDeletion feasibleInter within ⟨feasible, Finset.Subset.rfl⟩ hT Tsub
      (show axes ⊆ removable envelope T from Finset.Subset.rfl) manyAxes evenAxes outsideWeights
      (fun _ sub pair => avoidsFive sub pair)
      (fun _ sub selected present => avoidsZero sub selected present)
      (fun _ hJ keeps => closesTwo.least hJ.1 keeps)
    have next := rankAtLeast (closes ((Finset.erase_subset x axes).trans axesInK) generates)
    rw [Finset.card_erase_of_mem hx] at next
    have axesAtMost : axes.card ≤ r := (Finset.card_le_card axesInEvens).trans evenAtMost
    omega
  constructor
  · by_contra short
    have covers : evens ∪ threes = K := Finset.eq_of_subset_of_card_le unionSub (by rw [cardUnion]; omega)
    apply impossible (by omega)
    intro x hx
    obtain ⟨inK, notEven⟩ := Finset.mem_sdiff.mp hx
    have inThree := (Finset.mem_union.mp (covers.symm ▸ inK)).resolve_left notEven
    exact Or.inr (Finset.mem_filter.mp inThree).2
  · intro weights
    change r < evens.card
    by_contra atMost
    apply impossible (by omega)
    intro x hx
    obtain ⟨inK, notEven⟩ := Finset.mem_sdiff.mp hx
    rcases weights x inK with w | w | w | w
    · exact Or.inl w
    · exact (notEven (Finset.mem_filter.mpr ⟨inK, Or.inl w⟩)).elim
    · exact Or.inr w
    · exact (notEven (Finset.mem_filter.mpr ⟨inK, Or.inr w⟩)).elim

/-- A minimal feasible zero context below twice the proposed rank has an
explicitly smaller seed for its global feasible closure. -/
theorem exists_seed_lt_of_prescribed_unit_zero_lt_twice
    {total residual : RunClass A source} {hidden a b : Event} {K : Finset Event} {r : Nat}
    (translation : ActsByTranslations A weight) (inverse : InverseCube A source)
    (distinct : Distinct total) (ending : Snoc residual hidden total)
    (mask : ∀ state, A.declared state a b ↔ state ≠ 1)
    (feasible : FeasibleContext total residual hidden K a b)
    (zero : source + (∑ x ∈ K, weight x) = 0)
    (minimal : ∀ ⦃J⦄, J ⊂ K → FeasibleContext total residual hidden J a b →
      source + (∑ x ∈ J, weight x) ≠ 0)
    (large : 4 < r) (small : K.card < 2 * r) :
    ∃ X, X.card < r ∧ ContextClosure total residual hidden a b X K := by
  classical
  by_contra none
  have rankAtLeast : ∀ ⦃X⦄, ContextClosure total residual hidden a b X K → r ≤ X.card :=
    fun X closes => Nat.le_of_not_gt fun smaller => none ⟨X, smaller, closes⟩
  exact (Nat.not_le_of_gt small)
    (prescribed_unit_rank_frontier translation inverse distinct ending mask feasible zero minimal
      large rankAtLeast).1

/-- A minimal feasible zero context on at most nine names has a global
generating seed of size at most four and loses the prescribed declaration
after appending the hidden unit. -/
theorem exists_small_seed_of_minimal_prescribed_unit_loss_of_card_le_nine
    {total residual : RunClass A source} {hidden a b : Event} {K : Finset Event}
    (translation : ActsByTranslations A weight) (inverse : InverseCube A source)
    (distinct : Distinct total) (ending : Snoc residual hidden total)
    (hiddenOne : weight hidden = 1) (mask : ∀ state, A.declared state a b ↔ state ≠ 1)
    (feasible : FeasibleContext total residual hidden K a b)
    (zero : source + (∑ x ∈ K, weight x) = 0)
    (minimal : ∀ ⦃J⦄, J ⊂ K → FeasibleContext total residual hidden J a b →
      source + (∑ x ∈ J, weight x) ≠ 0)
    (small : K.card ≤ 9) :
    ∃ X raised, X.card ≤ 4 ∧ ContextClosure total residual hidden a b X K ∧
      SquareContext total residual hidden K a b raised ∧ ¬ A.declared raised.target a b := by
  obtain ⟨X, size, closes⟩ :=
    exists_seed_lt_of_prescribed_unit_zero_lt_twice translation inverse distinct ending mask feasible zero
      minimal (r := 5) (by decide) (by omega)
  obtain ⟨raised, context⟩ := feasible
  exact ⟨X, raised, by omega, closes, context,
    (context.unit_loss_iff_sum_eq_zero translation inverse distinct ending hiddenOne mask).mpr zero⟩

/-- A feasible zero reference with at most nine names supplies a seed of
size at most four. Its global closure is a minimal zero for the prescribed
pair and has a blocked residual append. -/
theorem exists_bounded_prescribed_unit_loss_of_card_le_nine
    {total residual : RunClass A source} {hidden a b : Event} {K₀ : Finset Event}
    (translation : ActsByTranslations A weight) (inverse : InverseCube A source)
    (distinct : Distinct total) (ending : Snoc residual hidden total)
    (hiddenOne : weight hidden = 1) (mask : ∀ state, A.declared state a b ↔ state ≠ 1)
    (reference : FeasibleContext total residual hidden K₀ a b)
    (referenceZero : source + (∑ x ∈ K₀, weight x) = 0) (small : K₀.card ≤ 9) :
    ∃ K X raised, K ⊆ K₀ ∧ X.card ≤ 4 ∧ ContextClosure total residual hidden a b X K ∧
      source + (∑ x ∈ K, weight x) = 0 ∧
      (∀ ⦃J⦄, J ⊂ K → FeasibleContext total residual hidden J a b →
        source + (∑ x ∈ J, weight x) ≠ 0) ∧
      SquareContext total residual hidden K a b raised ∧ ¬ A.declared raised.target a b ∧
      (EdgeObstruction total residual hidden K a ∨
        EdgeObstruction total residual hidden K b ∨
        EdgeObstruction total residual hidden (insert a K) b) := by
  classical
  let losesAt (n : Nat) := ∃ K : Finset Event, K.card = n ∧ K ⊆ K₀ ∧
    FeasibleContext total residual hidden K a b ∧ source + (∑ x ∈ K, weight x) = 0
  have someLoss : ∃ n, losesAt n :=
    ⟨K₀.card, K₀, rfl, Finset.Subset.rfl, reference, referenceZero⟩
  obtain ⟨K, size, below, feasible, zero⟩ := Nat.find_spec someLoss
  have minimal : ∀ ⦃J⦄, J ⊂ K → FeasibleContext total residual hidden J a b →
      source + (∑ x ∈ J, weight x) ≠ 0 := by
    intro J proper possible zeroJ
    exact Nat.find_min someLoss (size ▸ Finset.card_lt_card proper)
      ⟨J, rfl, (Finset.ssubset_iff_subset_ne.mp proper).1.trans below, possible, zeroJ⟩
  obtain ⟨X, raised, bounded, closure, context, lost⟩ :=
    exists_small_seed_of_minimal_prescribed_unit_loss_of_card_le_nine
      translation inverse distinct ending hiddenOne mask feasible zero minimal
      ((Finset.card_le_card below).trans small)
  exact ⟨K, X, raised, below, bounded, closure, zero, minimal, context, lost,
    edge_obstruction_of_lost_declaration inverse distinct ending context lost⟩

end Minerva.Experiments.RunKoszul.EndingCells.LiveHiding

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.prescribed_unit_rank_frontier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.prescribed_unit_rank_frontier

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.exists_seed_lt_of_prescribed_unit_zero_lt_twice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.exists_seed_lt_of_prescribed_unit_zero_lt_twice

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.exists_small_seed_of_minimal_prescribed_unit_loss_of_card_le_nine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.exists_small_seed_of_minimal_prescribed_unit_loss_of_card_le_nine

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.exists_bounded_prescribed_unit_loss_of_card_le_nine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.exists_bounded_prescribed_unit_loss_of_card_le_nine
