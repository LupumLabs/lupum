import Mathlib.Data.Fin.VecNotation
import Minerva.Experiments.CutLogic.Cuts

/-! The five-event Boolean witness for the twelve-world layered boundary. -/

namespace Minerva.Experiments.CutLogic.LayeredCapacityBoundary

open MinervaOrder.FloorFamily

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

/-- The Boolean antimatroid on five independent events. -/
def cube : Family (Fin 5) := (Finset.univ : Finset (Fin 5)).powerset

abbrev Source := FeasiblePunctured cube

/-- The principal ideals of `r < W₁,…,W₅ < U₁,U₂ < V₁,V₂ < m₁,m₂`, in
that order. The comparisons between different layers are complete. -/
def frame : Family (Fin 12) :=
  {{0}, {0, 1}, {0, 2}, {0, 3}, {0, 4}, {0, 5},
    {0, 1, 2, 3, 4, 5, 6}, {0, 1, 2, 3, 4, 5, 7},
    {0, 1, 2, 3, 4, 5, 6, 7, 8}, {0, 1, 2, 3, 4, 5, 6, 7, 9},
    {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10}, {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11}}

abbrev Target := Feasible frame

private def world (i : Fin 12) : Target :=
  (![⟨{0}, by decide⟩, ⟨{0, 1}, by decide⟩, ⟨{0, 2}, by decide⟩, ⟨{0, 3}, by decide⟩,
    ⟨{0, 4}, by decide⟩, ⟨{0, 5}, by decide⟩,
    ⟨{0, 1, 2, 3, 4, 5, 6}, by decide⟩, ⟨{0, 1, 2, 3, 4, 5, 7}, by decide⟩,
    ⟨{0, 1, 2, 3, 4, 5, 6, 7, 8}, by decide⟩, ⟨{0, 1, 2, 3, 4, 5, 6, 7, 9}, by decide⟩,
    ⟨{0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10}, by decide⟩,
    ⟨{0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11}, by decide⟩] : Fin 12 → Target) i

theorem cube_antimatroid : Antimatroid cube ∧ Rooted cube := by decide

theorem source_card : Fintype.card Source = 31 := by decide

theorem target_card : Fintype.card Target = 12 := by decide

private def labelIndex : Fin 31 → Fin 12 :=
  ![0, 1, 2, 11, 3, 8, 6, 11, 4, 7, 8, 11, 8, 8, 8, 11,
    5, 6, 7, 11, 7, 8, 9, 11, 6, 9, 8, 11, 10, 10, 10]

/-- Label each proper feasible set by its integer mask, with event zero the least significant
bit. The omitted full set has mask 31. -/
def label (x : Source) : Target :=
  world (labelIndex (Fin.ofNat 31
    ((if 0 ∈ x.1 then 1 else 0) + (if 1 ∈ x.1 then 2 else 0) +
     (if 2 ∈ x.1 then 4 else 0) + (if 3 ∈ x.1 then 8 else 0) +
     (if 4 ∈ x.1 then 16 else 0))))

theorem root_preimage :
    ∀ x : Source, label x = world 0 ↔ x.val = ∅ := by
  decide

/-- The image of every source principal future is exactly the corresponding target future. -/
theorem principalFuture :
    ∀ x : Source, ∀ q : Target, (∃ y : Source, x ≤ y ∧ label y = q) ↔ label x ≤ q := by
  decide

theorem isImage : IsImage Source Target := by
  have onto : ∀ q : Target, ∃ x : Source, label x = q := by decide
  refine ⟨⟨label, ?_⟩, ?_, onto⟩
  · intro x y below
    exact (principalFuture x (label y)).mp ⟨y, below, rfl⟩
  · intro x q below
    exact (principalFuture x q).mpr below

end Minerva.Experiments.CutLogic.LayeredCapacityBoundary

/-- info: 'Minerva.Experiments.CutLogic.LayeredCapacityBoundary.cube_antimatroid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.LayeredCapacityBoundary.cube_antimatroid
/-- info: 'Minerva.Experiments.CutLogic.LayeredCapacityBoundary.source_card' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.LayeredCapacityBoundary.source_card
/-- info: 'Minerva.Experiments.CutLogic.LayeredCapacityBoundary.target_card' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.LayeredCapacityBoundary.target_card
/-- info: 'Minerva.Experiments.CutLogic.LayeredCapacityBoundary.root_preimage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.LayeredCapacityBoundary.root_preimage
/-- info: 'Minerva.Experiments.CutLogic.LayeredCapacityBoundary.principalFuture' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.LayeredCapacityBoundary.principalFuture
/-- info: 'Minerva.Experiments.CutLogic.LayeredCapacityBoundary.isImage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.LayeredCapacityBoundary.isImage
