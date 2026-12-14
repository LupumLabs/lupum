import Minerva.Experiments.CutLogic.Medvedev

/-!
# Medvedev frames cover the punctured cut frames

The question. Is every `J(E) - {E}`, for a finite nonempty history `E`, a
p-morphic image of the Medvedev frame on its events, so that `Log(F3d)` is the logic of the
Medvedev frames? The report takes a uniform map from Grilletti (2022). Fix, for every
event `e`, a maximal event above it, its link. A nonempty set `R` of events goes to the cut that
omits the events whose whole up-set lies in `R` and the links of the events of `R`.

What the module owns:

* `maximalLink e`, a chosen maximal event above `e` (`le_maximalLink`, `maximal_maximalLink`),
  and `coverRemoved R`, the up-set of events the cover omits (`isUpperSet_coverRemoved`,
  `coverRemoved_mono`);
* `medvedevCover`: the map from `Medvedev E` to `J(E) - {E}`, for every finite poset `E`. It is
  monotone (`medvedevCoverHom`) and has the back condition (`upLift_medvedevCover`). For a
  nonempty set `R` and a proper cut `Y` above its image, the witness is the set of events `i`
  of `R` with `i ∉ Y`, or whose link lies outside both `Y` and `R` (`coverRemoved_witness`).
  The links are those chosen by `maximalLink`;
* `isImage_medvedev_punctured`: for every finite nonempty poset `E`, the Medvedev frame on its
  events maps onto `J(E) - {E}`;
* `medvedevCongr`: Medvedev frames on equivalent types are isomorphic;
* `puncturedCutLogic_eq_medvedevLogic`: `Log(F3d) = medvedevLogic`.

Non-claims. `medvedevLogic` is this development's definition, the logic of the frames
`Medvedev (Fin n)`. Its agreement with Medvedev's logic in the literature, where the logic is
presented through these frames, is taken as definitional and is not proved here; nothing about
finite problems is proved. That `Log(F3d)` is Medvedev's logic is attributed
to Grilletti (AiML 14, 2022, Theorem 3.1, the locator given intake); the citation
was checked bibliographically and through two citing papers, not opened at the theorem
itself. The proof here does not depend on it.
-/

namespace Minerva.Experiments.CutLogic

open MinervaOrder.Intuitionistic MinervaOrder.ResidualReindexing

open Classical

universe u v a

section Cover

variable {E : Type u} [PartialOrder E] [Finite E]

/-- A chosen maximal event above `e`, from Mathlib's `Finite.exists_le_maximal`. -/
noncomputable def maximalLink (e : E) : E :=
  Classical.choose (Finite.exists_le_maximal (p := fun _ : E => True) (a := e) trivial)

theorem le_maximalLink (e : E) : e ≤ maximalLink e :=
  (Classical.choose_spec (Finite.exists_le_maximal (p := fun _ : E => True) (a := e) trivial)).1

theorem maximal_maximalLink (e : E) {x : E} (above : maximalLink e ≤ x) : x = maximalLink e :=
  le_antisymm ((Classical.choose_spec (Finite.exists_le_maximal (p := fun _ : E => True)
    (a := e) trivial)).2.2 trivial above) above

/-- The events the cover omits at `R`: those whose up-set lies in `R`, and the links of `R`. -/
def coverRemoved (R : Finset E) : Set E := {e | Set.Ici e ⊆ ↑R} ∪ maximalLink '' ↑R

theorem isUpperSet_coverRemoved (R : Finset E) : IsUpperSet (coverRemoved R) := by
  rintro x y below (inside | ⟨e, member, rfl⟩)
  · exact Or.inl ((Set.Ici_subset_Ici.mpr below).trans inside)
  · exact Or.inr ⟨e, member, (maximal_maximalLink e below).symm⟩

theorem coverRemoved_mono {R S : Finset E} (le : S ⊆ R) : coverRemoved S ⊆ coverRemoved R := by
  rintro x (inside | ⟨e, member, rfl⟩)
  · exact Or.inl (inside.trans (Finset.coe_subset.mpr le))
  · exact Or.inr ⟨e, le member, rfl⟩

/-- The cut that omits `coverRemoved R`. -/
def coverCut (R : Finset E) : LowerSet E :=
  (⟨coverRemoved R, isUpperSet_coverRemoved R⟩ : UpperSet E).compl

theorem mem_coverCut {R : Finset E} {e : E} : e ∈ coverCut R ↔ e ∉ coverRemoved R := Iff.rfl

/-- The cover of `J(E) - {E}` by the Medvedev frame on `E`. -/
noncomputable def medvedevCover (R : Medvedev E) : Punctured (LowerSet E) :=
  ⟨coverCut (OrderDual.ofDual R).1, by
    obtain ⟨e, member⟩ := (OrderDual.ofDual R).2
    exact ne_top_of_not_mem (e := maximalLink e) fun inside => inside (Or.inr ⟨e, member, rfl⟩)⟩

theorem medvedevCover_mono : Monotone (medvedevCover (E := E)) := fun R S le _ member outside =>
  member (coverRemoved_mono (show (OrderDual.ofDual S).1 ⊆ (OrderDual.ofDual R).1 from le) outside)

/-- The cover as a monotone map. -/
noncomputable def medvedevCoverHom : Medvedev E →o Punctured (LowerSet E) :=
  ⟨medvedevCover, medvedevCover_mono⟩

/-- The back witness: the events of `R` outside `Y`, or whose link lies outside `Y` and `R`. -/
theorem coverRemoved_witness {R : Finset E} {Y : LowerSet E}
    (inside : (Y : Set E)ᶜ ⊆ coverRemoved R) :
    coverRemoved (R.filter fun i => i ∉ Y ∨ (maximalLink i ∉ Y ∧ maximalLink i ∉ R)) =
      (Y : Set E)ᶜ := by
  set S := R.filter fun i => i ∉ Y ∨ (maximalLink i ∉ Y ∧ maximalLink i ∉ R)
  have mem_S : ∀ i, i ∈ S ↔ i ∈ R ∧ (i ∉ Y ∨ (maximalLink i ∉ Y ∧ maximalLink i ∉ R)) := fun i =>
    Finset.mem_filter
  have linkOut : ∀ i, i ∉ Y → maximalLink i ∉ Y := fun i out linked =>
    out (Y.lower (le_maximalLink i) linked)
  ext u
  constructor
  · rintro (up | ⟨i, member, rfl⟩)
    · by_contra inY
      rw [Set.mem_compl_iff, not_not] at inY
      have selected := (mem_S u).mp (up (Set.self_mem_Ici))
      rcases selected.2 with out | ⟨_, notR⟩
      · exact out (by simpa using inY)
      · exact notR ((mem_S _).mp (up (le_maximalLink u))).1
    · rcases ((mem_S i).mp member).2 with out | ⟨out, _⟩
      · exact linkOut i out
      · exact out
  · intro out
    rcases inside out with up | ⟨i, member, rfl⟩
    · refine Or.inl fun v above => (mem_S v).mpr ⟨up above, Or.inl fun inY => ?_⟩
      exact out (Y.lower above inY)
    · by_cases inY : i ∈ Y
      · by_cases inR : maximalLink i ∈ R
        · refine Or.inl fun v above => ?_
          rw [maximal_maximalLink i above]
          exact (mem_S _).mpr ⟨inR, Or.inl out⟩
        · exact Or.inr ⟨i, (mem_S i).mpr ⟨member, Or.inr ⟨out, inR⟩⟩, rfl⟩
      · exact Or.inr ⟨i, (mem_S i).mpr ⟨member, Or.inl inY⟩, rfl⟩

theorem upLift_medvedevCover : UpLift (medvedevCoverHom (E := E)) := by
  intro R Y below
  set S := (OrderDual.ofDual R).1.filter
    fun i => i ∉ Y.1 ∨ (maximalLink i ∉ Y.1 ∧ maximalLink i ∉ (OrderDual.ofDual R).1)
  have inside : (Y.1 : Set E)ᶜ ⊆ coverRemoved (OrderDual.ofDual R).1 := fun e out => by
    by_contra kept
    exact out (below (show e ∈ coverCut _ from kept))
  have equal := coverRemoved_witness inside
  have nonempty : S.Nonempty := by
    obtain ⟨e, out⟩ := exists_not_mem_of_ne_top Y.2
    refine Finset.nonempty_iff_ne_empty.mpr fun empty => ?_
    have : e ∈ coverRemoved S := equal.symm ▸ out
    rw [empty] at this
    rcases this with up | ⟨_, member, _⟩
    · exact Finset.notMem_empty e (up (Set.self_mem_Ici))
    · exact Finset.notMem_empty _ member
  refine ⟨OrderDual.toDual ⟨S, nonempty⟩, ?_, ?_⟩
  · exact show S ⊆ (OrderDual.ofDual R).1 from Finset.filter_subset _ _
  · refine Subtype.ext (SetLike.coe_injective (Set.ext fun e => ?_))
    change e ∉ coverRemoved S ↔ e ∈ Y.1
    rw [equal, Set.mem_compl_iff, not_not]
    rfl

theorem isImage_medvedev_punctured [Nonempty E] :
    IsImage (Medvedev E) (Punctured (LowerSet E)) := by
  haveI := Fintype.ofFinite E
  refine ⟨medvedevCoverHom, upLift_medvedevCover, fun Y => ?_⟩
  let root : Medvedev E := OrderDual.toDual ⟨Finset.univ, Finset.univ_nonempty⟩
  have bottom : medvedevCoverHom root ≤ Y := fun e member =>
    absurd (Or.inl fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) member
  obtain ⟨S, -, image⟩ := upLift_medvedevCover bottom
  exact ⟨S, image⟩

end Cover

section Congr

variable {ι : Type u} {κ : Type v}

/-- Medvedev frames on equivalent types are isomorphic. -/
def medvedevCongr (e : ι ≃ κ) : Medvedev ι ≃o Medvedev κ :=
  OrderIso.dual
    { toEquiv := e.finsetCongr.subtypeEquiv fun S => by
        rw [Equiv.finsetCongr_apply, Finset.map_nonempty]
      map_rel_iff' := by
        intro S T
        change S.1.map e.toEmbedding ⊆ T.1.map e.toEmbedding ↔ S.1 ⊆ T.1
        exact Finset.map_subset_map }

end Congr

section Logic

variable (Atom : Type a)

/-- `Log(F3d) = medvedevLogic`, the logic of the frames `Medvedev (Fin n)`. -/
theorem puncturedCutLogic_eq_medvedevLogic : puncturedCutLogic Atom = medvedevLogic Atom := by
  refine le_antisymm (puncturedCutLogic_subset_medvedevLogic Atom) fun φ valid E _ _ _ => ?_
  haveI := Fintype.ofFinite E
  exact Valid.of_isImage
    ((IsImage.of_orderIso (medvedevCongr (Fintype.equivFin E).symm)).trans
      isImage_medvedev_punctured)
    (valid (Fintype.card E))

end Logic

end Minerva.Experiments.CutLogic

/-- info: 'Minerva.Experiments.CutLogic.le_maximalLink' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.le_maximalLink

/-- info: 'Minerva.Experiments.CutLogic.maximal_maximalLink' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.maximal_maximalLink

/-- info: 'Minerva.Experiments.CutLogic.isUpperSet_coverRemoved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.isUpperSet_coverRemoved

/-- info: 'Minerva.Experiments.CutLogic.coverRemoved_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.coverRemoved_mono

/-- info: 'Minerva.Experiments.CutLogic.mem_coverCut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.mem_coverCut

/-- info: 'Minerva.Experiments.CutLogic.medvedevCover_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.medvedevCover_mono

/-- info: 'Minerva.Experiments.CutLogic.coverRemoved_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.coverRemoved_witness

/-- info: 'Minerva.Experiments.CutLogic.upLift_medvedevCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.upLift_medvedevCover

/-- info: 'Minerva.Experiments.CutLogic.isImage_medvedev_punctured' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.isImage_medvedev_punctured

/-- info: 'Minerva.Experiments.CutLogic.puncturedCutLogic_eq_medvedevLogic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.puncturedCutLogic_eq_medvedevLogic
