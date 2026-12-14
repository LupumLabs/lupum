import MinervaOrder.ThresholdBounds

/-!
# Threshold abstraction regressions

The race has distinct reachable terminal values in the same cell. An interior
seed must lift by two genuine increments, retaining its other coordinate. The
remaining examples exercise normalization, Boolean inhibition, huge heights,
zero-height coordinates, and an empty action family.
-/

namespace MinervaOrder.Threshold.Examples

open MinervaOrder.SignedEnvelope MinervaOrder.FairClosure

/-- Unsorted duplicates and trivial or out-of-range atoms have canonical cuts. -/
theorem normalized_cuts :
    (Partition.normalize 7 [5, 0, 2, 5, 9, 7, 2]).boundaries = [0, 2, 5, 7] := by
  have hc : insert 0 (Partition.normalize 7 [5, 0, 2, 5, 9, 7, 2]).cuts =
      [0, 2, 5, 7].toFinset := by decide
  unfold Partition.boundaries
  rw [hc]
  exact (List.toFinset_sort (r := (· ≤ ·)) (by decide)).mpr (by decide)

theorem cell_interiors :
    ((List.range 8).map (Partition.normalize 7 [5, 2]).index) = [0, 0, 1, 1, 1, 2, 2, 3] := by
  decide

/-- A huge cap contributes one cut, without enumerating its numeric range. -/
theorem huge_cap :
    (Partition.normalize 18446744073709551615 []).size = 1 ∧
    (Partition.normalize 18446744073709551615 []).index 18446744073709551614 = 0 ∧
    (Partition.normalize 18446744073709551615 []).index 18446744073709551615 = 1 := by decide

def race : Program ![3, 1] where
  guard := ![.neg (.threshold 1 1), .const true]

def seed : Box ![3, 1] := ⟨![0, 0], by decide⟩
def interior : Box ![3, 1] := ⟨![1, 0], by decide⟩
def early : Box ![3, 1] := ⟨![0, 1], by decide⟩
def late : Box ![3, 1] := ⟨![1, 1], by decide⟩
def boundary : Box ![3, 1] := ⟨![3, 0], by decide⟩
def finalCap : Box ![3, 1] := ⟨![3, 1], by decide⟩

/-- Terminal inequality does not survive ordinary path projection. -/
theorem collapsed_terminals :
    race.net early = early ∧ race.net late = late ∧ early ≠ late ∧
      race.project early = race.project late := by decide

theorem collapsed_fork : Fork race.net seed :=
  ⟨early, late, ⟨[1], by decide⟩, ⟨[0, 1], by decide⟩,
    collapsed_terminals.1, collapsed_terminals.2.1, collapsed_terminals.2.2.1⟩

/-- The amplification theorem, rather than projected endpoint inequality, transfers this fork. -/
theorem amplified_quotient_fork : Fork race.quotient.net (race.project seed) :=
  race.project_fork collapsed_fork

theorem race_not_confluent : ¬ConfluentFrom race.net seed :=
  fun hc => (race.confluentFrom_iff_not_fork seed).mp hc collapsed_fork

/-- An interior source takes two unit steps; its second coordinate is retained. -/
theorem interior_boundary_word :
    stepWord (unit race.net) [0, 0] interior = boundary ∧
    race.project boundary = unit race.quotient.net 0 (race.project interior) ∧
    race.project (unit race.net 0 interior) = race.project interior := by decide

theorem amplified_endpoints :
    stepWord (unit race.net) [0, 0, 0, 1] seed = finalCap ∧
    race.net finalCap = finalCap ∧ race.project early ≠ race.project finalCap := by decide

/-- Trivial threshold normalization occurs inside arbitrary Boolean expressions. -/
def trivialGuard : Guard (Fin 1) :=
  .conj (.threshold 0 0) (.neg (.disj (.threshold 0 8) (.const false)))

theorem trivial_guard_translation :
    trivialGuard.translate (fun _ => Partition.normalize 7 [0, 8]) =
      .conj (.const true) (.neg (.disj (.const false) (.const false))) := by decide

def zero : Program (fun _ : Fin 1 => 0) where
  guard _ := .const true

theorem zero_height :
    zero.height 0 = 0 ∧ CommonFixed (unit zero.net) ⟨fun _ => 0, by decide⟩ := by decide

/-- Empty coordinates have one state and no actions. -/
def empty : Program (fun i : Empty => nomatch i) where
  guard i := nomatch i

theorem empty_confluent (s : Box (fun i : Empty => nomatch i)) : ConfluentFrom empty.net s := by
  intro x _ y z hy hz
  have hf : CommonFixed (unit empty.net) x := fun i => nomatch i
  rw [hf.reduces_eq hy, hf.reduces_eq hz]
  exact ⟨x, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩

end MinervaOrder.Threshold.Examples

/-- info: 'MinervaOrder.Threshold.Examples.normalized_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Examples.normalized_cuts

/-- info: 'MinervaOrder.Threshold.Examples.cell_interiors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Examples.cell_interiors

/-- info: 'MinervaOrder.Threshold.Examples.huge_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Examples.huge_cap

/-- info: 'MinervaOrder.Threshold.Examples.collapsed_terminals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Examples.collapsed_terminals

/-- info: 'MinervaOrder.Threshold.Examples.collapsed_fork' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Examples.collapsed_fork

/-- info: 'MinervaOrder.Threshold.Examples.amplified_quotient_fork' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Examples.amplified_quotient_fork

/-- info: 'MinervaOrder.Threshold.Examples.race_not_confluent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Examples.race_not_confluent

/-- info: 'MinervaOrder.Threshold.Examples.interior_boundary_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Examples.interior_boundary_word

/-- info: 'MinervaOrder.Threshold.Examples.amplified_endpoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Examples.amplified_endpoints

/-- info: 'MinervaOrder.Threshold.Examples.trivial_guard_translation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Examples.trivial_guard_translation

/-- info: 'MinervaOrder.Threshold.Examples.zero_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Examples.zero_height

/-- info: 'MinervaOrder.Threshold.Examples.empty_confluent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Examples.empty_confluent
