import Minerva.Experiments.RunKoszul.PrescribedUnitLossFrontier
import Minerva.Experiments.RunKoszul.PrescribedUnitLossTenProfiles
import Minerva.Experiments.RunKoszul.PrescribedUnitLossTenRelaxation

/-!
# Feasible deletions at the ten-name frontier

A hypothetical rank-five minimal zero yields a union-closed family of
feasible deletions on a listed weight profile. Every six-name target must
contain such a deletion, since the target's four-name complement cannot
generate the reference.
-/

namespace Minerva.Experiments.RunKoszul.EndingCells.LiveHiding

open scoped BigOperators

universe v

private theorem card_filter_context_subtype {Event : Type v} (K : Finset Event) (P : Event → Prop)
    [DecidablePred P] :
    (Finset.univ.filter (fun x : ↥K => P x.val)).card = (K.filter P).card := by
  let value : ↥K ↪ Event := Function.Embedding.subtype _
  have allNames : (Finset.univ : Finset ↥K).map value = K := Finset.attach_map_val
  rw [← Finset.card_map (f := value)]
  change ((Finset.univ.filter (P ∘ value)).map value).card = _
  rw [← Finset.filter_map, allNames]

variable {Event : Type v} [DecidableEq Event]
variable {A : Automaton (ZMod 6) Event} {source : ZMod 6} {weight : Event → ZMod 6}
variable [∀ state a b, Decidable (A.declared state a b)]

/-- A rank lower bound of five at a minimal ten-name zero context induces the
finite deletion relaxation. The index bijection names exactly the members of
the context, so the ambient history may contain arbitrary additional names. -/
theorem exists_profile_relaxation_of_ten_name_rank_five
    {total residual : RunClass A source} {hidden a b : Event} {K : Finset Event}
    (translation : ActsByTranslations A weight) (inverse : InverseCube A source)
    (distinct : Distinct total) (ending : Snoc residual hidden total)
    (hiddenOne : weight hidden = 1) (mask : ∀ state, A.declared state a b ↔ state ≠ 1)
    (feasible : FeasibleContext total residual hidden K a b)
    (zero : source + (∑ x ∈ K, weight x) = 0)
    (minimal : ∀ ⦃J⦄, J ⊂ K → FeasibleContext total residual hidden J a b →
      source + (∑ x ∈ J, weight x) ≠ 0)
    (size : K.card = 10)
    (rankAtLeast : ∀ ⦃X⦄, ContextClosure total residual hidden a b X K → 5 ≤ X.card) :
    ∃ p ∈ TenDeletion.profiles, ∃ e : Fin 10 ≃ ↥K,
      (∀ i, weight (e i).val = TenDeletion.profileWeight p i) ∧
      TenDeletion.Relaxation (TenDeletion.profileWeight p)
        (fun D => FeasibleContext total residual hidden
          (K \ D.map (e.toEmbedding.trans (Function.Embedding.subtype _))) a b) := by
  obtain ⟨X, _, bounded, closes, _, _⟩ := exists_small_seed_of_minimal_prescribed_unit_loss
    translation inverse distinct ending hiddenOne mask feasible Finset.Subset.rfl feasible zero minimal
  have bound := (rankAtLeast closes).trans bounded
  let evens := (K.filter fun x => weight x = 2 ∨ weight x = 4).card
  let threes := (K.filter fun x => weight x = 3).card
  change 5 ≤ min K.card (max 4 (min evens (threes + 1))) at bound
  have fiveEvens : 5 ≤ evens := by omega
  have fourThrees : 4 ≤ threes := by omega
  obtain ⟨p, listed, e, weightEq⟩ := TenDeletion.exists_profile_equiv
    (fun x : ↥K => weight x.val) ((Fintype.card_coe K).trans size)
    (by rw [card_filter_context_subtype K (fun x => weight x = 2 ∨ weight x = 4)]; exact fiveEvens)
    (by rw [card_filter_context_subtype K (fun x => weight x = 3)]; exact fourThrees)
  let names : Fin 10 ↪ Event := e.toEmbedding.trans (Function.Embedding.subtype _)
  have allNames : (Finset.univ : Finset (Fin 10)).map names = K := by
    simp only [names, ← Finset.map_map, Finset.map_univ_equiv]
    exact Finset.attach_map_val
  have mapInK (D : Finset (Fin 10)) : D.map names ⊆ K :=
    allNames ▸ Finset.map_subset_map.mpr (Finset.subset_univ D)
  have namesWeight (i : Fin 10) : weight (names i) = TenDeletion.profileWeight p i := weightEq i
  have stateAfter (D : Finset (Fin 10)) :
      source + (∑ x ∈ K \ D.map names, weight x) = -(∑ i ∈ D, TenDeletion.profileWeight p i) := by
    calc
      _ = source + (∑ x ∈ K, weight x) - (∑ x ∈ D.map names, weight x) := by
        rw [← Finset.sum_sdiff (mapInK D), ← add_assoc, add_sub_cancel_right]
      _ = _ := by simp only [zero, zero_sub, Finset.sum_map, namesWeight]
  have referenceSquare : ActualSquare residual K a b := by
    obtain ⟨_, context⟩ := feasible
    exact context.square
  refine ⟨p, listed, e, weightEq, ?_⟩
  change TenDeletion.Relaxation (TenDeletion.profileWeight p)
    (fun D => FeasibleContext total residual hidden (K \ D.map names) a b)
  constructor
  · simpa using feasible
  · intro D E hD hE
    rw [Finset.map_union, Finset.sdiff_union_distrib]
    exact hD.inter inverse distinct ending hE
  · intro D hD nonempty
    have proper : K \ D.map names ⊂ K := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, ?_⟩
      intro equal
      obtain ⟨i, hi⟩ := nonempty
      have inD := Finset.mem_map_of_mem names hi
      exact (Finset.mem_sdiff.mp (equal.symm ▸ mapInK D inD)).2 inD
    refine ⟨?_, ?_⟩
    · intro sumZero
      exact minimal proper hD (by rw [stateAfter, sumZero, neg_zero])
    · intro sumFive
      have pair := hD.pairFaceEnvelope Finset.sdiff_subset
      apply (mask _).mp (pair.declared_sum inverse translation
        (distinct_of_snoc distinct ending) referenceSquare)
      rw [stateAfter, sumFive]
      decide
  · intro T targetSize
    let seed := K \ T.map names
    have seedInK : seed ⊆ K := Finset.sdiff_subset
    have seedSize : seed.card = 4 := by
      rw [show seed = K \ T.map names from rfl, Finset.card_sdiff_of_subset (mapInK T),
        Finset.card_map, size, targetSize]
    obtain ⟨J, Jcloses⟩ := exists_context_closure inverse distinct ending feasible seedInK
    have Jsub := Jcloses.least feasible seedInK
    have notAll : ¬ K ⊆ J := by
      intro all
      have equal := Finset.Subset.antisymm Jsub all
      have large := rankAtLeast (equal ▸ Jcloses)
      omega
    let D := Finset.univ.filter fun i : Fin 10 => names i ∉ J
    have mapD : D.map names = K \ J := by
      change ((Finset.univ.filter ((· ∉ J) ∘ names)).map names) = K \ J
      rw [← Finset.filter_map, allNames, Finset.sdiff_eq_filter]
    refine ⟨D, ?_, Finset.map_nonempty.mp (mapD.symm ▸ Finset.sdiff_nonempty.mpr notAll), ?_⟩
    · intro i inD
      by_contra outsideT
      have inSeed : names i ∈ seed := Finset.mem_sdiff.mpr
        ⟨(e i).property, fun inMap => outsideT ((Finset.mem_map' names).mp inMap)⟩
      exact (Finset.mem_filter.mp inD).2 (Jcloses.contains inSeed)
    · rw [mapD, Finset.sdiff_sdiff_eq_self Jsub]
      exact Jcloses.feasible

/-- Excluding all canonical ten-name profiles yields a four-name generator
for each minimal prescribed zero through size ten. -/
theorem exists_seed_of_minimal_prescribed_unit_zero_of_profiles_excluded
    {total residual : RunClass A source} {hidden a b : Event} {K : Finset Event}
    (excluded : ∀ p ∈ TenDeletion.profiles, ∀ D, ¬ TenDeletion.Relaxation (TenDeletion.profileWeight p) D)
    (translation : ActsByTranslations A weight) (inverse : InverseCube A source)
    (distinct : Distinct total) (ending : Snoc residual hidden total)
    (hiddenOne : weight hidden = 1) (mask : ∀ state, A.declared state a b ↔ state ≠ 1)
    (feasible : FeasibleContext total residual hidden K a b)
    (zero : source + (∑ x ∈ K, weight x) = 0)
    (minimal : ∀ ⦃J⦄, J ⊂ K → FeasibleContext total residual hidden J a b →
      source + (∑ x ∈ J, weight x) ≠ 0)
    (small : K.card ≤ 10) :
    ∃ X, X.card ≤ 4 ∧ ContextClosure total residual hidden a b X K := by
  by_contra noSeed
  have rankAtLeast : ∀ ⦃X⦄, ContextClosure total residual hidden a b X K → 5 ≤ X.card := by
    intro X closes
    by_contra less
    exact noSeed ⟨X, by omega, closes⟩
  have ten := (prescribed_unit_rank_frontier translation inverse distinct ending mask feasible zero
    minimal (r := 5) (by decide) rankAtLeast).1
  obtain ⟨p, listed, _, _, relaxation⟩ := exists_profile_relaxation_of_ten_name_rank_five
    translation inverse distinct ending hiddenOne mask feasible zero minimal (by omega) rankAtLeast
  exact excluded p listed _ relaxation

end Minerva.Experiments.RunKoszul.EndingCells.LiveHiding

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.exists_profile_relaxation_of_ten_name_rank_five' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.exists_profile_relaxation_of_ten_name_rank_five

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.exists_seed_of_minimal_prescribed_unit_zero_of_profiles_excluded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.exists_seed_of_minimal_prescribed_unit_zero_of_profiles_excluded
