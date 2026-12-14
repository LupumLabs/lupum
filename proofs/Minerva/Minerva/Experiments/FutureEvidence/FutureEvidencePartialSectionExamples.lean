import Minerva.Experiments.FutureEvidence.FutureEvidencePartialRows
import Minerva.Experiments.FutureEvidence.FutureEvidenceThresholdRegions

namespace MinervaOrder.FutureEvidence.PartialSections.Examples

open CategoryTheory ThresholdRegions

universe u

variable {Atom : Type u} [DecidableEq Atom]

def nonemptyRegion : Table (∅ : Finset Atom) := Table.constant ∅ 1

theorem nonemptyRegion_holds (w : Finset Atom) : nonemptyRegion.Holds w ↔ w.Nonempty := by
  change (1 : ℕ∞) ≤ (w \ ∅).card ↔ w.Nonempty
  rw [Finset.sdiff_empty]
  change ((1 : Nat) : ℕ∞) ≤ w.card ↔ w.Nonempty
  rw [ENat.coe_le_coe, ← Finset.card_pos]
  omega

/-- Its root fibre can be empty even though a partial section is available. -/
def nonemptyDisplay : Finset Atom ⥤ Type u where
  obj w := { _x : PUnit.{u + 1} // w.Nonempty }
  map f := ↾fun x => ⟨x.val, x.property.mono (leOfHom f)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def nonemptyEntry : Entry (nonemptyDisplay (Atom := Atom)) ∅ where
  domain := nonemptyRegion.domain ∅
  value _ active := ⟨PUnit.unit, (nonemptyRegion_holds _).mp active⟩
  naturality _ _ _ := rfl

omit [DecidableEq Atom] in
theorem nonemptyDisplay_empty : IsEmpty ((nonemptyDisplay (Atom := Atom)).obj ∅) :=
  ⟨fun x => Finset.not_nonempty_empty x.property⟩

theorem nonemptyEntry_active (w : Finset Atom) (f : (∅ : Finset Atom) ⟶ w) :
    nonemptyEntry.domain.app f ↔ w.Nonempty := nonemptyRegion_holds w

theorem nonemptyEntry_empty_now_inhabited_later (a : Atom) :
    (nonemptyEntry (Atom := Atom)).behavior.app (𝟙 ∅) = ∅ ∧
      (nonemptyEntry.behavior.app (homOfLE (Finset.empty_subset {a}))).Nonempty := by
  constructor
  · classical
    simp [Entry.behavior, nonemptyEntry_active]
  · have active : nonemptyEntry.domain.app (homOfLE (Finset.empty_subset {a})) :=
      (nonemptyEntry_active {a} _).mpr (Finset.singleton_nonempty a)
    rw [Entry.behavior_app_of_active _ _ active]
    exact Finset.singleton_nonempty _

theorem nonemptyEntry_singleton_represented (a : Atom) :
    ∃ seed : Seeds.Seed (nonemptyDisplay (Atom := Atom)) {a},
      seed.birth = {a} ∧ Seeds.denote [seed] =
        nonemptyEntry.behavior.restrict (homOfLE (Finset.empty_subset {a})) := by
  have active : nonemptyEntry.domain.app (homOfLE (Finset.empty_subset {a})) :=
    (nonemptyEntry_active {a} _).mpr (Finset.singleton_nonempty a)
  exact ⟨nonemptyEntry.toSeed _ active, rfl, Entry.toSeed_denote _ _ active⟩

theorem nonemptyEntry_not_seed_representable [Infinite Atom]
    (p : List (Seeds.Seed (nonemptyDisplay (Atom := Atom)) ∅)) :
    Seeds.denote p ≠ denote [nonemptyEntry] := by
  classical
  intro same
  let births := p.toFinset.biUnion (fun s => s.birth)
  obtain ⟨a, outside⟩ := births.finite_toSet.infinite_compl.nonempty
  let f : (∅ : Finset Atom) ⟶ {a} := homOfLE (Finset.empty_subset _)
  let value : (nonemptyDisplay (Atom := Atom)).obj {a} := ⟨PUnit.unit, by simp⟩
  have active : nonemptyEntry.domain.app f := (nonemptyEntry_active {a} f).mpr (by simp)
  have member : value ∈ (denote [nonemptyEntry]).app f :=
    (mem_denote _ _ _).mpr ⟨nonemptyEntry, by simp, active, rfl⟩
  rw [← same] at member
  obtain ⟨s, hs, below, _⟩ := (Seeds.mem_denote p f value).mp member
  obtain ⟨b, hb⟩ := s.value.property
  have equal : b = a := Finset.mem_singleton.mp (below hb)
  have in_birth : a ∈ s.birth := equal ▸ hb
  exact outside (Finset.mem_biUnion.mpr ⟨s, List.mem_toFinset.mpr hs, in_birth⟩)

end MinervaOrder.FutureEvidence.PartialSections.Examples

/-- info: 'MinervaOrder.FutureEvidence.PartialSections.Examples.nonemptyRegion_holds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.PartialSections.Examples.nonemptyRegion_holds

/-- info: 'MinervaOrder.FutureEvidence.PartialSections.Examples.nonemptyDisplay_empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.PartialSections.Examples.nonemptyDisplay_empty

/-- info: 'MinervaOrder.FutureEvidence.PartialSections.Examples.nonemptyEntry_active' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.PartialSections.Examples.nonemptyEntry_active

/-- info: 'MinervaOrder.FutureEvidence.PartialSections.Examples.nonemptyEntry_not_seed_representable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.PartialSections.Examples.nonemptyEntry_not_seed_representable

/-- info: 'MinervaOrder.FutureEvidence.PartialSections.Examples.nonemptyDisplay' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.PartialSections.Examples.nonemptyDisplay

/-- info: 'MinervaOrder.FutureEvidence.PartialSections.Examples.nonemptyEntry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.PartialSections.Examples.nonemptyEntry

/-- info: 'MinervaOrder.FutureEvidence.PartialSections.Examples.nonemptyEntry_empty_now_inhabited_later' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.PartialSections.Examples.nonemptyEntry_empty_now_inhabited_later

/-- info: 'MinervaOrder.FutureEvidence.PartialSections.Examples.nonemptyEntry_singleton_represented' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.PartialSections.Examples.nonemptyEntry_singleton_represented
