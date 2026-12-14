/- The reversible compacted domain of an accepted wire map. -/
import EpochBasis.RefoundDecode

open Aeneas Aeneas.Std Result
open minerva

namespace EpochBasis.RefoundDomain

abbrev Map := Refound.Map
abbrev Dot := Refound.Dot
abbrev Certified := RefoundDecode.Certified

/-- A surviving source identity with its exact stored image. -/
structure Survivor (map : Map) where
  source : Dot
  image : Dot
  stored : Refound.lookupDot source map.compacted.entries = some image

theorem Survivor.source_injective (map : Map) :
    Function.Injective (Survivor.source (map := map)) := by
  rintro ⟨source, image, stored⟩ ⟨other, image', stored'⟩ same
  dsimp only at same
  cases same
  have images := Option.some.inj (stored.symm.trans stored')
  cases images
  rfl

instance (map : Map) : Finite (Survivor map) := by
  letI : Fintype { pair : Dot × Dot // pair ∈ map.compacted.entries } :=
    map.compacted.entries.finite_toSet.fintype
  apply Finite.of_injective (fun survivor : Survivor map =>
    (⟨(survivor.source, survivor.image), Refound.lookupDot_mem survivor.stored⟩ :
      { pair // pair ∈ map.compacted.entries }))
  intro left right same
  exact Survivor.source_injective map (congrArg (fun pair => pair.val.1) same)

noncomputable instance (map : Map) : Fintype (Survivor map) := Fintype.ofFinite _

theorem Survivor.translates {map : Map} (survivor : Survivor map) :
    metis.rhapsody.refound.RefoundMap.translate map survivor.source = ok (some survivor.image) :=
  Refound.translate_compacted map survivor.source survivor.image survivor.stored

/-- Nonzero counters bounded by the map's live count at their own station. -/
abbrev LiveImage (map : Certified) :=
  { image : Dot // image.counter.val.val ≤ (Refound.live map.val image).val }

def Certified.image (map : Certified) (survivor : Survivor map.val) : LiveImage map :=
  ⟨survivor.image, by
    obtain ⟨station, bound⟩ := map.property.compacted.range survivor.source survivor.image survivor.stored
    simpa only [Refound.live, station] using bound⟩

theorem Certified.image_bijective (map : Certified) : Function.Bijective map.image := by
  constructor
  · intro left right same
    have images : left.image = right.image := congrArg Subtype.val same
    apply Survivor.source_injective map.val
    apply map.property.compacted.injective left.source right.source left.image left.stored
    rw [images]
    exact right.stored
  · rintro ⟨image, bound⟩
    obtain ⟨source, stored⟩ := map.property.domain.complete image bound
    exact ⟨⟨source, image, stored⟩, rfl⟩

instance (map : Certified) : Finite (LiveImage map) :=
  Finite.of_surjective map.image map.image_bijective.2

noncomputable instance (map : Certified) : Fintype (LiveImage map) := Fintype.ofFinite _

/-- Compaction is reversible on its retained identities, independently of source occurrence multiplicity. -/
noncomputable def Certified.compactionEquiv (map : Certified) : Survivor map.val ≃ LiveImage map :=
  Equiv.ofBijective map.image map.image_bijective

theorem Certified.compactionEquiv_image (map : Certified) (survivor : Survivor map.val) :
    (map.compactionEquiv survivor).val = survivor.image := rfl

theorem Certified.card_eq (map : Certified) :
    Fintype.card (Survivor map.val) = Fintype.card (LiveImage map) :=
  Fintype.card_congr map.compactionEquiv

/-- The inverse image is the unique source returned by actual translation, and lies inside the cut. -/
theorem Certified.preimage_unique (map : Certified) (image : LiveImage map) :
    ∃! source : Dot, metis.rhapsody.refound.RefoundMap.translate map.val source = ok (some image.val) ∧
      source.counter.val.val ≤ (Refound.ceiling map.val source).val := by
  let survivor := map.compactionEquiv.symm image
  have images : survivor.image = image.val :=
    congrArg Subtype.val (map.compactionEquiv.apply_symm_apply image)
  refine ⟨survivor.source, ⟨?_, ?_⟩, ?_⟩
  · simpa only [images] using survivor.translates
  · exact map.property.domain.source survivor.source survivor.image survivor.stored
  · intro source agrees
    exact map.translate_injective source survivor.source image.val agrees.1
      (by simpa only [images] using survivor.translates)

end EpochBasis.RefoundDomain

/-- info: 'EpochBasis.RefoundDomain.Survivor.source_injective' depends on axioms: [propext] -/
#guard_msgs in
#print axioms EpochBasis.RefoundDomain.Survivor.source_injective

/-- info: 'EpochBasis.RefoundDomain.Survivor.translates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.RefoundDomain.Survivor.translates

/-- info: 'EpochBasis.RefoundDomain.Certified.image_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.RefoundDomain.Certified.image_bijective

/-- info: 'EpochBasis.RefoundDomain.Certified.compactionEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.RefoundDomain.Certified.compactionEquiv

/-- info: 'EpochBasis.RefoundDomain.Certified.compactionEquiv_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.RefoundDomain.Certified.compactionEquiv_image

/-- info: 'EpochBasis.RefoundDomain.Certified.card_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.RefoundDomain.Certified.card_eq

/-- info: 'EpochBasis.RefoundDomain.Certified.preimage_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.RefoundDomain.Certified.preimage_unique
