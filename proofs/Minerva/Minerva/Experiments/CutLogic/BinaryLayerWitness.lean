import Mathlib.Data.Fin.VecNotation
import Minerva.Experiments.CutLogic.EnabledCapacity

/-! Lower and upper capacity bounds for four successive two-point antichain layers. -/

namespace Minerva.Experiments.CutLogic.BinaryLayerWitness

open MinervaOrder.FloorFamily MinervaOrder.ResidualReindexing

set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

/-- The Boolean antimatroid on the six events a through f, numbered from zero. -/
def cube : Family (Fin 6) := (Finset.univ : Finset (Fin 6)).powerset

abbrev Source := FeasiblePunctured cube

/-- The principal ideals of a root followed by four two-point antichain layers. -/
def frame : Family (Fin 9) :=
  {{0}, {0, 1}, {0, 2}, {0, 1, 2, 3}, {0, 1, 2, 4},
    {0, 1, 2, 3, 4, 5}, {0, 1, 2, 3, 4, 6},
    {0, 1, 2, 3, 4, 5, 6, 7}, {0, 1, 2, 3, 4, 5, 6, 8}}

abbrev Target := Feasible frame

def world (i : Fin 9) : Target :=
  (![⟨{0}, by decide⟩, ⟨{0, 1}, by decide⟩, ⟨{0, 2}, by decide⟩,
    ⟨{0, 1, 2, 3}, by decide⟩, ⟨{0, 1, 2, 4}, by decide⟩,
    ⟨{0, 1, 2, 3, 4, 5}, by decide⟩, ⟨{0, 1, 2, 3, 4, 6}, by decide⟩,
    ⟨{0, 1, 2, 3, 4, 5, 6, 7}, by decide⟩,
    ⟨{0, 1, 2, 3, 4, 5, 6, 8}, by decide⟩] : Fin 9 → Target) i

theorem cube_antimatroid : Antimatroid cube ∧ Rooted cube := by decide +kernel

theorem cube_carrier : carrier cube = Finset.univ := by decide

theorem source_card : Fintype.card Source = 63 := by decide

theorem target_card : Fintype.card Target = 9 := by decide

theorem world_le_iff : ∀ i j : Fin 9, world i ≤ world j ↔
    i = j ∨ (i.val + 1) / 2 < (j.val + 1) / 2 := by decide

/-- The empty history. -/
def root : Source := ⟨∅, by decide⟩

private def leftPair : Finset (Fin 6) := {0, 3}
private def rightPair : Finset (Fin 6) := {1, 2}
private def leftTriple : Finset (Fin 6) := {0, 3, 4}
private def rightTriple : Finset (Fin 6) := {1, 2, 5}

/-- The top pair separates omissions confined to ab or cdef. Among the mixed omissions,
the next pair separates the cross pairs ad and bc from omissions containing neither.
Among omissions still unassigned, the next pair separates ade and bcf from omissions
containing neither. Every strict enlargement of either triple short of the full event
set goes to its corresponding point in the lowest pair. -/
private def labelIndex (missing : Finset (Fin 6)) : Fin 9 :=
  if missing = Finset.univ then 0
  else if missing ⊆ {0, 1} then 7
  else if missing ∩ {0, 1} = ∅ then 8
  else if missing = leftPair ∨ missing = rightPair then 5
  else if ¬ (leftPair ⊆ missing ∨ rightPair ⊆ missing) then 6
  else if missing = leftTriple ∨ missing = rightTriple then 3
  else if leftTriple ⊆ missing then 1
  else if rightTriple ⊆ missing then 2
  else 4

def label (x : Source) : Target := world (labelIndex (Finset.univ \ x.val))

theorem root_preimage : ∀ x : Source, label x = world 0 ↔ x = root := by decide

theorem enabled_at_root : (enabled cube root.val).card = 6 := by decide

/-- The image of every source principal future is exactly the target principal future. -/
theorem principalFuture :
    ∀ x : Source, ∀ q : Target, (∃ y : Source, x ≤ y ∧ label y = q) ↔ label x ≤ q := by
  decide +kernel

private def projection : Source →o Target :=
  ⟨label, fun x y below => (principalFuture x (label y)).mp ⟨y, below, rfl⟩⟩

private theorem projection_lifts_and_surjects :
    UpLift projection ∧ Function.Surjective projection := by
  constructor
  · intro x q below
    exact (principalFuture x q).mpr below
  · have rootBelow : ∀ q : Target, label root ≤ q := by decide
    intro q
    obtain ⟨x, _, hit⟩ := (principalFuture root q).mpr (rootBelow q)
    exact ⟨x, hit⟩

theorem isImage : IsImage Source Target :=
  ⟨projection, projection_lifts_and_surjects⟩

/-- A maximal representative of the target root can have more than five enabled events. -/
theorem capacity_exceeds_five :
    ∃ f : Source →o Target, UpLift f ∧ Function.Surjective f ∧
      (∀ x : Source, f x = world 0 ↔ x = root) ∧
      MaximalFiber f root ∧ 5 < (enabled cube root.val).card := by
  refine ⟨projection, projection_lifts_and_surjects.1, projection_lifts_and_surjects.2,
    root_preimage, ?_, ?_⟩
  · intro y _ same
    have hit := (root_preimage root).mpr rfl
    exact ((root_preimage y).mp (same.trans hit)).le
  · rw [enabled_at_root]
    decide

private def first (i : Bool) : Target := world (if i then 2 else 1)
private def second (i : Bool) : Target := world (if i then 4 else 3)
private def third (i : Bool) : Target := world (if i then 6 else 5)
private def peak (i : Bool) : Target := world (if i then 8 else 7)

private theorem root_cover (i : Bool) : world 0 ⋖ first i :=
  ⟨by revert i; decide, fun v low high => by revert i v low high; decide⟩

private theorem first_cover (i j : Bool) : first i ⋖ second j :=
  ⟨by revert i j; decide, fun v low high => by revert i j v low high; decide⟩

private def second_bowtie (i : Bool) : BowtieAt (second i) where
  middle := third
  peak := peak
  middle_inj := by intro a b; revert a b; decide
  peak_inj := by intro a b; revert a b; decide
  cover j := ⟨by revert i j; decide, fun v low high => by revert i j v low high; decide⟩
  below := by decide
  maximal := by intro j v; revert j v; decide
  exhaustive := by revert i; decide

/-- Every maximal root representative of this cone enables at most seven events. -/
theorem capacity_le_seven {α : Type*} [DecidableEq α] {A : Family α}
    {f : FeasiblePunctured A →o Target} (anti : Antimatroid A) (lifts : UpLift f)
    {X : FeasiblePunctured A} (last : MaximalFiber f X) (rootImage : f X = world 0) :
    (enabled A X.val).card ≤ 7 := by
  obtain ⟨y, Xy, yHit⟩ := lifts (rootImage ▸ (root_cover false).le)
  obtain ⟨z, Xz, zHit⟩ := lifts (rootImage ▸ (root_cover true).le)
  obtain ⟨Y, yY, fy, lastY⟩ := exists_le_maximalFiber f y
  obtain ⟨Z, zZ, fz, lastZ⟩ := exists_le_maximalFiber f z
  have YHit := fy.trans yHit
  have ZHit := fz.trans zHit
  have child_bound {W : FeasiblePunctured A} (lastW : MaximalFiber f W)
      (i : Bool) (hit : f W = first i) : (enabled A W.val).card ≤ 4 :=
    enabled_card_le_four_of_aligned_bowties anti lifts lastW
      (hit ▸ first_cover i false) (hit ▸ first_cover i true) (by decide)
      (second_bowtie false) (second_bowtie true) (fun _ => rfl)
  have diff : f Y ≠ f Z := by rw [YHit, ZHit]; decide
  have strict := enabled_card_lt_add_of_distinct_grandchildren anti lifts last lastY lastZ
    (Xy.trans yY) (Xz.trans zZ) (rootImage ▸ YHit ▸ root_cover false)
    (rootImage ▸ ZHit ▸ root_cover true) diff
    (YHit ▸ first_cover false false) (ZHit ▸ first_cover true true) (by decide)
  have boundY := child_bound lastY false YHit
  have boundZ := child_bound lastZ true ZHit
  omega

end Minerva.Experiments.CutLogic.BinaryLayerWitness

/-- info: 'Minerva.Experiments.CutLogic.BinaryLayerWitness.cube_antimatroid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.BinaryLayerWitness.cube_antimatroid
/-- info: 'Minerva.Experiments.CutLogic.BinaryLayerWitness.cube_carrier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.BinaryLayerWitness.cube_carrier
/-- info: 'Minerva.Experiments.CutLogic.BinaryLayerWitness.source_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.BinaryLayerWitness.source_card
/-- info: 'Minerva.Experiments.CutLogic.BinaryLayerWitness.target_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.BinaryLayerWitness.target_card
/-- info: 'Minerva.Experiments.CutLogic.BinaryLayerWitness.world_le_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.BinaryLayerWitness.world_le_iff
/-- info: 'Minerva.Experiments.CutLogic.BinaryLayerWitness.root_preimage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.BinaryLayerWitness.root_preimage
/-- info: 'Minerva.Experiments.CutLogic.BinaryLayerWitness.enabled_at_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.BinaryLayerWitness.enabled_at_root
/-- info: 'Minerva.Experiments.CutLogic.BinaryLayerWitness.principalFuture' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.BinaryLayerWitness.principalFuture
/-- info: 'Minerva.Experiments.CutLogic.BinaryLayerWitness.isImage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.BinaryLayerWitness.isImage
/-- info: 'Minerva.Experiments.CutLogic.BinaryLayerWitness.capacity_exceeds_five' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.BinaryLayerWitness.capacity_exceeds_five
/-- info: 'Minerva.Experiments.CutLogic.BinaryLayerWitness.capacity_le_seven' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.BinaryLayerWitness.capacity_le_seven
