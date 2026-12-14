import Minerva.Intuit.WeightedObserver.Principal.Frame
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-! Distinct subset residues bound sectors. A three-way subset witness bounds
worlds in each sector, independently of numeric weights and grid magnitude. -/

namespace Minerva.Intuit.WeightedObserver.Principal

variable {Atom : Type*} [Fintype Atom] [DecidableEq Atom] (w : Cost Atom) (d : Nat)

theorem sector_card : Fintype.card (Sector w d) = (starts w d).card :=
  Fintype.card_coe _

theorem sector_card_le : Fintype.card (Sector w d) ≤ 2 ^ Fintype.card Atom := by
  rw [sector_card, starts]
  calc
    ((w.critical ∅).image (· % d)).card ≤ (w.critical ∅).card := Finset.card_image_le
    _ ≤ ((Finset.univ : Finset Atom).powerset).card := by
      unfold Cost.critical
      simp only [Finset.sdiff_empty]
      exact Finset.card_image_le
    _ = 2 ^ Fintype.card Atom := by rw [Finset.card_powerset, Finset.card_univ]

theorem sector_card_le_grid (positive : 0 < d) : Fintype.card (Sector w d) ≤ d := by
  have bounded := Fintype.card_le_of_injective
    (fun I : Sector w d => (⟨I.val, start_lt w d positive I⟩ : Fin d))
    (fun _ _ equal => Subtype.ext (congrArg Fin.val equal))
  simpa only [Fintype.card_fin] using bounded

theorem world_card : Fintype.card (World w d) =
    ∑ I : Sector w d, ∑ S : Finset Atom, (table w d I S).card := by
  rw [Fintype.card_congr (worldEquiv w d), Fintype.card_sigma]
  simp only [Fintype.card_sigma, Fintype.card_coe]

private noncomputable def thresholdWitness (world : World w d) : Finset Atom :=
  Classical.choose (Finset.mem_image.mp world.member)

private theorem thresholdWitness_spec (world : World w d) :
    thresholdWitness w d world ⊆ Finset.univ \ world.present ∧
      boundary w d world.sector.val (world.present ∪ thresholdWitness w d world) =
        world.threshold := by
  obtain ⟨member, equal⟩ := Classical.choose_spec (Finset.mem_image.mp world.member)
  exact ⟨Finset.mem_powerset.mp member, equal⟩

private noncomputable def encoding (world : World w d) : Sector w d × (Atom → Fin 3) :=
  (world.sector, fun atom =>
    if atom ∈ world.present then 0 else if atom ∈ thresholdWitness w d world then 1 else 2)

private theorem encoding_present (world : World w d) (atom : Atom) :
    (encoding w d world).2 atom = 0 ↔ atom ∈ world.present := by
  dsimp only [encoding]
  split_ifs <;> simp_all

private theorem encoding_witness (world : World w d) (atom : Atom) :
    (encoding w d world).2 atom = 1 ↔ atom ∈ thresholdWitness w d world := by
  have disjoint : atom ∈ thresholdWitness w d world → atom ∉ world.present :=
    fun member => (Finset.mem_sdiff.mp ((thresholdWitness_spec w d world).1 member)).2
  dsimp only [encoding]
  split_ifs <;> simp_all

private theorem encoding_injective : Function.Injective (encoding w d) := by
  intro left right equal
  have sector : left.sector = right.sector := congrArg Prod.fst equal
  have present : left.present = right.present := by
    ext atom
    rw [← encoding_present w d left atom, ← encoding_present w d right atom]
    exact (congrArg (fun code => code.2 atom = 0) equal).to_iff
  have witness : thresholdWitness w d left = thresholdWitness w d right := by
    ext atom
    rw [← encoding_witness w d left atom, ← encoding_witness w d right atom]
    exact (congrArg (fun code => code.2 atom = 1) equal).to_iff
  apply World.ext w d sector present
  rw [← (thresholdWitness_spec w d left).2, ← (thresholdWitness_spec w d right).2,
    sector, present, witness]

theorem world_card_le_sectors :
    Fintype.card (World w d) ≤ Fintype.card (Sector w d) * 3 ^ Fintype.card Atom := by
  have bounded := Fintype.card_le_of_injective (encoding w d) (encoding_injective w d)
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] using bounded

theorem world_card_le : Fintype.card (World w d) ≤ 6 ^ Fintype.card Atom := by
  calc
    Fintype.card (World w d) ≤ Fintype.card (Sector w d) * 3 ^ Fintype.card Atom :=
      world_card_le_sectors w d
    _ ≤ 2 ^ Fintype.card Atom * 3 ^ Fintype.card Atom :=
      Nat.mul_le_mul_right _ (sector_card_le w d)
    _ = 6 ^ Fintype.card Atom := by rw [← Nat.mul_pow]

end Minerva.Intuit.WeightedObserver.Principal

/-- info: 'Minerva.Intuit.WeightedObserver.Principal.sector_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Principal.sector_card
/-- info: 'Minerva.Intuit.WeightedObserver.Principal.sector_card_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Principal.sector_card_le
/--
info: 'Minerva.Intuit.WeightedObserver.Principal.sector_card_le_grid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Principal.sector_card_le_grid
/-- info: 'Minerva.Intuit.WeightedObserver.Principal.world_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Principal.world_card
/--
info: 'Minerva.Intuit.WeightedObserver.Principal.world_card_le_sectors' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Principal.world_card_le_sectors
/-- info: 'Minerva.Intuit.WeightedObserver.Principal.world_card_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Principal.world_card_le
