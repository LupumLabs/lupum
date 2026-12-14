import Minerva.Intuit.WeightedObserver.Frame
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

/-! World count depends on finite support, not numeric weight magnitude.
A critical-subset witness gives a three-way encoding for each atom. -/

namespace Minerva.Intuit.WeightedObserver

variable {Atom : Type*} [Fintype Atom] [DecidableEq Atom] (w : Cost Atom)

theorem world_card : Fintype.card (World w) =
    ∑ present : Finset Atom, (w.critical present).card := by
  rw [Fintype.card_congr (worldEquiv w), Fintype.card_sigma]
  simp only [Fintype.card_coe]

private noncomputable def thresholdWitness (world : World w) : Finset Atom :=
  Classical.choose ((w.mem_critical_iff).mp world.critical)

private theorem thresholdWitness_spec (world : World w) :
    thresholdWitness w world ⊆ Finset.univ \ world.present ∧
      w.sum (thresholdWitness w world) = world.threshold :=
  Classical.choose_spec ((w.mem_critical_iff).mp world.critical)

private noncomputable def encoding (world : World w) (atom : Atom) : Fin 3 :=
  if atom ∈ world.present then 0 else if atom ∈ thresholdWitness w world then 1 else 2

private theorem encoding_present (world : World w) (atom : Atom) :
    encoding w world atom = 0 ↔ atom ∈ world.present := by
  unfold encoding
  split_ifs <;> simp_all

private theorem encoding_witness (world : World w) (atom : Atom) :
    encoding w world atom = 1 ↔ atom ∈ thresholdWitness w world := by
  have disjoint : atom ∈ thresholdWitness w world → atom ∉ world.present :=
    fun member => (Finset.mem_sdiff.mp ((thresholdWitness_spec w world).1 member)).2
  unfold encoding
  split_ifs <;> simp_all

private theorem encoding_injective : Function.Injective (encoding w) := by
  intro left right equal
  have present : left.present = right.present := by
    ext atom
    rw [← encoding_present w left atom, ← encoding_present w right atom]
    exact (congrArg (fun code => code atom = 0) equal).to_iff
  have witness : thresholdWitness w left = thresholdWitness w right := by
    ext atom
    rw [← encoding_witness w left atom, ← encoding_witness w right atom]
    exact (congrArg (fun code => code atom = 1) equal).to_iff
  apply World.ext w present
  rw [← (thresholdWitness_spec w left).2, ← (thresholdWitness_spec w right).2, witness]

theorem world_card_le : Fintype.card (World w) ≤ 3 ^ Fintype.card Atom := by
  have bounded := Fintype.card_le_of_injective (encoding w) (encoding_injective w)
  simpa only [Fintype.card_fun, Fintype.card_fin] using bounded

end Minerva.Intuit.WeightedObserver

/-- info: 'Minerva.Intuit.WeightedObserver.world_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.world_card
/-- info: 'Minerva.Intuit.WeightedObserver.world_card_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.world_card_le
