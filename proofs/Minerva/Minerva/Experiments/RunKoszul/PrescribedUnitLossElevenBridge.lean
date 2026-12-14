import Minerva.Experiments.RunKoszul.PrescribedUnitLossFrontier
import Minerva.Experiments.RunKoszul.PrescribedUnitLossElevenProfiles
import Minerva.Experiments.RunKoszul.PrescribedUnitLossElevenRelaxation
import Minerva.Experiments.RunKoszul.PrescribedUnitLossTenVerified
import Mathlib.Data.Finset.Preimage

/-!
# Feasible deletions at the eleven-name frontier

A hypothetical minimal zero of rank at least five yields a union-closed
deletion family hitting every seven-set. Erasing a zero-weight name from that
family would give an excluded ten-name family. The remaining count bounds
allow a weight-preserving relabelling by one of the eleven-name profiles.
-/

namespace Minerva.Experiments.RunKoszul.EndingCells.LiveHiding

open scoped BigOperators

universe v

variable {Event : Type v} [DecidableEq Event]

omit [DecidableEq Event] in
private theorem card_filter_context_subtype (K : Finset Event) (P : Event → Prop)
    [DecidablePred P] :
    (Finset.univ.filter (fun x : ↥K => P x.val)).card = (K.filter P).card := by
  let value : ↥K ↪ Event := Function.Embedding.subtype _
  have allNames : (Finset.univ : Finset ↥K).map value = K := Finset.attach_map_val
  rw [← Finset.card_map (f := value)]
  change ((Finset.univ.filter (P ∘ value)).map value).card = _
  rw [← Finset.filter_map, allNames]

private def contextEmbedding {n : Nat} {K : Finset Event} (e : Fin n ≃ ↥K) : Fin n ↪ Event :=
  e.toEmbedding.trans (Function.Embedding.subtype _)

private theorem reindex_deletions {n target : Nat} {K : Finset Event}
    {weight : Event → ZMod 6} {indexedWeight : Fin n → ZMod 6} {deletion : Finset Event → Prop}
    (e : Fin n ≃ ↥K) (weightEq : ∀ i, weight (e i).val = indexedWeight i)
    (empty : deletion ∅)
    (union : ∀ ⦃D E : Finset Event⦄, deletion D → deletion E → deletion (D ∪ E))
    (allowed : ∀ ⦃D : Finset Event⦄, D ⊆ K → deletion D → D.Nonempty →
      (∑ x ∈ D, weight x) ≠ 0 ∧ (∑ x ∈ D, weight x) ≠ 5)
    (hits : ∀ T : Finset Event, T ⊆ K → T.card = target → ∃ D ⊆ T, D.Nonempty ∧ deletion D) :
    Deletion.Relaxation target indexedWeight (fun D => deletion (D.map (contextEmbedding e))) := by
  have mapInK (D : Finset (Fin n)) : D.map (contextEmbedding e) ⊆ K := by
    intro x hx
    obtain ⟨i, _, equal⟩ := Finset.mem_map.mp hx
    exact equal ▸ (e i).property
  constructor
  · simpa using empty
  · intro D E hD hE
    rw [Finset.map_union]
    exact union hD hE
  · intro D hD nonempty
    simpa only [Finset.sum_map, show ∀ i, weight (contextEmbedding e i) = indexedWeight i from weightEq]
      using allowed (mapInK D) hD (Finset.map_nonempty.mpr nonempty)
  · intro T size
    obtain ⟨D, sub, nonempty, member⟩ := hits (T.map (contextEmbedding e)) (mapInK T)
      (by rwa [Finset.card_map])
    obtain ⟨indexed, below, rfl⟩ := Finset.subset_map_iff.mp sub
    exact ⟨indexed, below, Finset.map_nonempty.mp nonempty, member⟩

-- The projected deletion family forgets the zero name while keeping all
-- other event names and their original weights.
private theorem zero_name_excluded {K : Finset Event} {weight : Event → ZMod 6}
    {deletion : Finset Event → Prop} (size : K.card = 11)
    (evens : 5 ≤ (K.filter fun x => weight x = 2 ∨ weight x = 4).card)
    (threes : 4 ≤ (K.filter fun x => weight x = 3).card)
    (empty : deletion ∅)
    (union : ∀ ⦃D E : Finset Event⦄, deletion D → deletion E → deletion (D ∪ E))
    (allowed : ∀ ⦃D : Finset Event⦄, D ⊆ K → deletion D → D.Nonempty →
      (∑ x ∈ D, weight x) ≠ 0 ∧ (∑ x ∈ D, weight x) ≠ 5)
    (hits : ∀ T : Finset Event, T ⊆ K → T.card = 7 → ∃ D ⊆ T, D.Nonempty ∧ deletion D)
    (z : Event) (inK : z ∈ K) : weight z ≠ 0 := by
  intro zero
  let rest := K.erase z
  have restSize : rest.card = 10 := by
    rw [show rest = K.erase z from rfl, Finset.card_erase_of_mem inK, size]
  have preserveCount (P : Event → Prop) [DecidablePred P] (outside : ¬ P z) :
      (Finset.univ.filter (fun x : ↥rest => P x.val)).card = (K.filter P).card := by
    rw [card_filter_context_subtype, show rest = K.erase z from rfl, Finset.filter_erase,
      Finset.erase_eq_of_notMem (fun hz => outside (Finset.mem_filter.mp hz).2)]
  obtain ⟨p, listed, e, eqWeight⟩ := TenDeletion.exists_profile_equiv
    (fun x : ↥rest => weight x.val) ((Fintype.card_coe rest).trans restSize)
    (by rwa [preserveCount (fun x => weight x = 2 ∨ weight x = 4) (by rw [zero]; decide)])
    (by rwa [preserveCount (fun x => weight x = 3) (by rw [zero]; decide)])
  let projected (D : Finset Event) := ∃ E ⊆ K, deletion E ∧ E.erase z = D
  have sum_erase (D : Finset Event) : (∑ x ∈ D.erase z, weight x) = ∑ x ∈ D, weight x := by
    by_cases hz : z ∈ D
    · simpa only [zero, add_zero] using Finset.sum_erase_add D weight hz
    · rw [Finset.erase_eq_of_notMem hz]
  have projectedUnion {D E : Finset Event} (hD : projected D) (hE : projected E) :
      projected (D ∪ E) := by
    obtain ⟨D', subD, memberD, rfl⟩ := hD
    obtain ⟨E', subE, memberE, rfl⟩ := hE
    exact ⟨D' ∪ E', Finset.union_subset subD subE, union memberD memberE,
      Finset.erase_union_distrib _ _ _⟩
  have projectedAllowed {D : Finset Event} (_ : D ⊆ rest) (member : projected D)
      (nonempty : D.Nonempty) : (∑ x ∈ D, weight x) ≠ 0 ∧ (∑ x ∈ D, weight x) ≠ 5 := by
    obtain ⟨E, sub, hE, rfl⟩ := member
    rw [sum_erase]
    exact allowed sub hE (nonempty.mono (Finset.erase_subset _ _))
  have projectedHits (T : Finset Event) (sub : T ⊆ rest) (card : T.card = 6) :
      ∃ D ⊆ T, D.Nonempty ∧ projected D := by
    have zNotInT : z ∉ T := fun hz => Finset.notMem_erase z K (sub hz)
    have targetInK : insert z T ⊆ K :=
      Finset.insert_subset_iff.mpr ⟨inK, sub.trans (Finset.erase_subset _ _)⟩
    have targetSize : (insert z T).card = 7 := by rw [Finset.card_insert_of_notMem zNotInT, card]
    obtain ⟨D, inside, nonempty, member⟩ := hits _ targetInK targetSize
    have below := inside.trans targetInK
    refine ⟨D.erase z, ?_, ?_, D, below, member, rfl⟩
    · intro x hx
      obtain ⟨different, present⟩ := Finset.mem_erase.mp hx
      exact (Finset.mem_insert.mp (inside present)).resolve_left different
    · rw [Finset.nonempty_iff_ne_empty]
      intro erased
      apply (allowed below member nonempty).1
      rw [← sum_erase D, erased, Finset.sum_empty]
  exact TenDeletion.profiles_excluded p listed _
    (reindex_deletions (deletion := projected) e eqWeight
      ⟨∅, Finset.empty_subset _, empty, by simp⟩ @projectedUnion @projectedAllowed projectedHits)

variable {A : Automaton (ZMod 6) Event} {source : ZMod 6} {weight : Event → ZMod 6}
variable [∀ state a b, Decidable (A.declared state a b)]

/-- A rank lower bound of five at a minimal eleven-name zero context
induces the deletion relaxation at a listed profile. The indexed names
are exactly those of the context, allowing arbitrary additional names
and declarations in the input history. -/
theorem exists_profile_relaxation_of_eleven_name_rank_five
    {total residual : RunClass A source} {hidden a b : Event} {K : Finset Event}
    (translation : ActsByTranslations A weight) (inverse : InverseCube A source)
    (distinct : Distinct total) (ending : Snoc residual hidden total)
    (hiddenOne : weight hidden = 1) (mask : ∀ state, A.declared state a b ↔ state ≠ 1)
    (feasible : FeasibleContext total residual hidden K a b)
    (zero : source + (∑ x ∈ K, weight x) = 0)
    (minimal : ∀ ⦃J⦄, J ⊂ K → FeasibleContext total residual hidden J a b →
      source + (∑ x ∈ J, weight x) ≠ 0)
    (size : K.card = 11)
    (rankAtLeast : ∀ ⦃X⦄, ContextClosure total residual hidden a b X K → 5 ≤ X.card) :
    ∃ p ∈ ElevenDeletion.profiles, ∃ e : Fin 11 ≃ ↥K,
      (∀ i, weight (e i).val = ElevenDeletion.profileWeight p i) ∧
      ElevenDeletion.Relaxation (ElevenDeletion.profileWeight p)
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
  have strict := (prescribed_unit_rank_frontier translation inverse distinct ending mask feasible
    zero minimal (by decide) rankAtLeast).2
  have referenceSquare : ActualSquare residual K a b := by
    obtain ⟨_, context⟩ := feasible
    exact context.square
  let deletion (D : Finset Event) := FeasibleContext total residual hidden (K \ D) a b
  have empty : deletion ∅ := by simpa [deletion] using feasible
  have union {D E : Finset Event} (hD : deletion D) (hE : deletion E) : deletion (D ∪ E) := by
    change FeasibleContext total residual hidden (K \ (D ∪ E)) a b
    rw [Finset.sdiff_union_distrib]
    exact hD.inter inverse distinct ending hE
  have allowed {D : Finset Event} (sub : D ⊆ K) (member : deletion D) (nonempty : D.Nonempty) :
      (∑ x ∈ D, weight x) ≠ 0 ∧ (∑ x ∈ D, weight x) ≠ 5 := by
    have stateAfter : source + (∑ x ∈ K \ D, weight x) = -(∑ x ∈ D, weight x) := by
      calc
        _ = source + (∑ x ∈ K, weight x) - (∑ x ∈ D, weight x) := by
          rw [← Finset.sum_sdiff sub, ← add_assoc, add_sub_cancel_right]
        _ = _ := by rw [zero, zero_sub]
    have proper : K \ D ⊂ K := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, ?_⟩
      intro equal
      obtain ⟨x, hx⟩ := nonempty
      exact (Finset.mem_sdiff.mp (equal.symm ▸ sub hx)).2 hx
    refine ⟨?_, ?_⟩
    · intro sumZero
      exact minimal proper member (by rw [stateAfter, sumZero, neg_zero])
    · intro sumFive
      have pair := member.pairFaceEnvelope Finset.sdiff_subset
      apply (mask _).mp (pair.declared_sum inverse translation
        (distinct_of_snoc distinct ending) referenceSquare)
      rw [stateAfter, sumFive]
      decide
  have hits (T : Finset Event) (sub : T ⊆ K) (targetSize : T.card = 7) :
      ∃ D ⊆ T, D.Nonempty ∧ deletion D := by
    let seed := K \ T
    have seedInK : seed ⊆ K := Finset.sdiff_subset
    have seedSize : seed.card = 4 := by
      rw [show seed = K \ T from rfl, Finset.card_sdiff_of_subset sub, size, targetSize]
    obtain ⟨J, Jcloses⟩ := exists_context_closure inverse distinct ending feasible seedInK
    have Jsub := Jcloses.least feasible seedInK
    have notAll : ¬ K ⊆ J := by
      intro all
      have equal := Finset.Subset.antisymm Jsub all
      have large := rankAtLeast (equal ▸ Jcloses)
      omega
    refine ⟨K \ J, ?_, Finset.sdiff_nonempty.mpr notAll, ?_⟩
    · intro x hx
      obtain ⟨present, absent⟩ := Finset.mem_sdiff.mp hx
      exact not_not.mp fun outsideT => absent (Jcloses.contains (Finset.mem_sdiff.mpr ⟨present, outsideT⟩))
    · change FeasibleContext total residual hidden (K \ (K \ J)) a b
      rw [Finset.sdiff_sdiff_eq_self Jsub]
      exact Jcloses.feasible
  have zeroFree (z : ↥K) : weight z.val ≠ 0 :=
    zero_name_excluded (deletion := deletion) size fiveEvens fourThrees empty @union @allowed
      hits z.val z.property
  obtain ⟨p, listed, e, weightEq⟩ := ElevenDeletion.exists_profile_equiv
    (fun x : ↥K => weight x.val) ((Fintype.card_coe K).trans size) zeroFree
    (by rwa [card_filter_context_subtype K (fun x => weight x = 2 ∨ weight x = 4)])
    (by rwa [card_filter_context_subtype K (fun x => weight x = 3)])
    (by
      intro noOdd
      rw [card_filter_context_subtype K (fun x => weight x = 2 ∨ weight x = 4)]
      apply strict
      intro x hx
      have hr := noOdd ⟨x, hx⟩
      exact (by decide : ∀ r : ZMod 6, r ≠ 1 → r ≠ 5 → r = 0 ∨ r = 2 ∨ r = 3 ∨ r = 4)
        _ hr.1 hr.2)
  exact ⟨p, listed, e, weightEq, reindex_deletions e weightEq empty @union @allowed hits⟩

end Minerva.Experiments.RunKoszul.EndingCells.LiveHiding

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.exists_profile_relaxation_of_eleven_name_rank_five' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.exists_profile_relaxation_of_eleven_name_rank_five
