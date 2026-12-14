import Minerva.Experiments.AdditiveCapBlockMargins
import Minerva.Experiments.AdditiveCapSixBLower

set_option warningAsError true

/-!
# Substituting the same proper child at the SixB boundary

The complete parent table is specified by its leading digits and child labels.
The integer construction inserts each child cap once per coarse support.
-/

namespace Minerva.Experiments.AdditiveCapCertificates.SixB

open AdditiveCapBlockMargins
open AdditiveCapFiberLift (blockCell)

variable {width : Nat}

/-- All suffixes at coarse admissions pass. Exactly at a seed, use the repeated child. -/
def parentTable (child : Table width width width) : Table (6 * width) (6 * width) (6 * width) :=
  fun p =>
    let digit := (finProdFinEquiv (m := 6) (n := width)).symm
    let x := digit p.1
    let y := digit p.2.1
    let z := digit p.2.2
    let coarse := (x.1, y.1, z.1)
    table coarse || ((List.finRange 6).any (fun j => coarse == boundary j) &&
      child (x.2, y.2, z.2))

theorem parentTable_blockCell_iff (child : Table width width width)
    (p : Cell 6 6 6) (s : Cell width width width) :
    parentTable child (blockCell p s) = true ↔
      table p = true ∨ (∃ j : Fin 6, p = boundary j) ∧ child s = true := by
  simp [parentTable, blockCell, List.any_eq_true]

theorem parentTable_child (child : Table width width width)
    (j : Fin 6) (s : Cell width width width) :
    parentTable child (blockCell (boundary j) s) = child s := by
  have refused : ¬ table (boundary j) = true :=
    fun h => (table_eq_true_iff _).mp h j le_rfl
  rw [Bool.eq_iff_iff, parentTable_blockCell_iff]
  simp [refused]

theorem parentTable_proper {child : Table width width width} (proper : ∃ s, child s = false) :
    ∃ p, parentTable child p = false := by
  obtain ⟨s, refused⟩ := proper
  exact ⟨blockCell (boundary 0) s, (parentTable_child child 0 s).trans refused⟩

private theorem exists_blockCell (p : Cell (6 * width) (6 * width) (6 * width)) :
    ∃ coarse : Cell 6 6 6, ∃ suffix : Cell width width width, blockCell coarse suffix = p := by
  let layout := finProdFinEquiv (m := 6) (n := width)
  let x := layout.symm p.1
  let y := layout.symm p.2.1
  let z := layout.symm p.2.2
  refine ⟨(x.1, y.1, z.1), (x.2, y.2, z.2), ?_⟩
  exact Prod.ext (layout.apply_symm_apply p.1)
    (Prod.ext (layout.apply_symm_apply p.2.1) (layout.apply_symm_apply p.2.2))

private def selectedProfile (support : Finset (Fin 6)) (coordinate : Fin 6 → Fin 6)
    (profile : Fin width → Int) (digit : Fin 6) (s : Fin width) : Int :=
  if digit ∈ support.image coordinate then profile s else 0

private theorem selectedProfile_monotone {support : Finset (Fin 6)}
    {coordinate : Fin 6 → Fin 6} {profile : Fin width → Int}
    (ordered : Monotone profile) (digit : Fin 6) :
    Monotone (selectedProfile support coordinate profile digit) := by
  intro r s hrs
  by_cases h : digit ∈ support.image coordinate
  · simpa [selectedProfile, h] using ordered hrs
  · simp [selectedProfile, h]

private theorem selectedProfile_bounded {support : Finset (Fin 6)}
    {coordinate : Fin 6 → Fin 6} {profile : Fin width → Int} {bound : Nat}
    (bounded : ∀ s, (profile s).natAbs ≤ bound) (digit : Fin 6) (s : Fin width) :
    -(bound : Int) ≤ selectedProfile support coordinate profile digit s ∧
      selectedProfile support coordinate profile digit s ≤ (bound : Int) := by
  by_cases h : digit ∈ support.image coordinate
  · have hi : profile s ≤ (profile s).natAbs := Int.le_natAbs
    have lo : -(profile s) ≤ (-(profile s)).natAbs := Int.le_natAbs
    rw [Int.natAbs_neg] at lo
    have hs := Int.ofNat_le.mpr (bounded s)
    simp only [selectedProfile, if_pos h]
    omega
  · simp [selectedProfile, h]

/-- A common magnitude bound after absorbing a child cap's threshold into its first axis. -/
def ShiftedProfilesBounded (cap : Cap width width width) (bound : Nat) : Prop :=
  ∀ i : Fin width, (cap.x i - cap.threshold).natAbs ≤ bound ∧
    (cap.y i).natAbs ≤ bound ∧ (cap.z i).natAbs ≤ bound

private def shiftedMagnitudes (caps : List (Cap width width width)) : List Nat :=
  caps.flatMap fun cap => (List.finRange width).flatMap fun i =>
    [(cap.x i - cap.threshold).natAbs, (cap.y i).natAbs, (cap.z i).natAbs]

/-- Take the maximum magnitude of all threshold-normalized coefficients in the child list. -/
def childCoefficientBound (caps : List (Cap width width width)) : Nat :=
  (0 :: shiftedMagnitudes caps).max (List.cons_ne_nil _ _)

theorem childCoefficientBound_bounded {caps : List (Cap width width width)}
    {cap : Cap width width width} (member : cap ∈ caps) :
    ShiftedProfilesBounded cap (childCoefficientBound caps) := by
  intro i
  have leBound (value : Nat) (inLevel :
      value ∈ [(cap.x i - cap.threshold).natAbs, (cap.y i).natAbs, (cap.z i).natAbs]) :
      value ≤ childCoefficientBound caps := by
    have inMagnitudes : value ∈ shiftedMagnitudes caps :=
      List.mem_flatMap.mpr ⟨cap, member, List.mem_flatMap.mpr ⟨i, by simp, inLevel⟩⟩
    exact List.le_max_of_mem (List.mem_cons_of_mem 0 inMagnitudes)
  exact ⟨leBound _ (by simp), leBound _ (by simp), leBound _ (by simp)⟩

private def childOffsets (group : Fin 2) (cap : Cap width width width) : Offsets 6 width where
  x := selectedProfile (coarseSupport group) (fun j => (boundary j).1)
    (fun s => cap.x s - cap.threshold)
  y := selectedProfile (coarseSupport group) (fun j => (boundary j).2.1) cap.y
  z := selectedProfile (coarseSupport group) (fun j => (boundary j).2.2) cap.z

private theorem childOffsets_bounded (group : Fin 2) {cap : Cap width width width} {bound : Nat}
    (bounded : ShiftedProfilesBounded cap bound) : (childOffsets group cap).Bounded bound :=
  ⟨selectedProfile_bounded (fun s => (bounded s).1),
    selectedProfile_bounded (fun s => (bounded s).2.1),
    selectedProfile_bounded (fun s => (bounded s).2.2)⟩

private theorem childOffsets_monotone (group : Fin 2) {cap : Cap width width width}
    (ordered : cap.ProfilesMonotone) :
    (∀ i, Monotone ((childOffsets group cap).x i)) ∧
      (∀ i, Monotone ((childOffsets group cap).y i)) ∧
      ∀ i, Monotone ((childOffsets group cap).z i) :=
  ⟨selectedProfile_monotone (fun _ _ h => sub_le_sub_right (ordered.1 h) _),
    selectedProfile_monotone ordered.2.1, selectedProfile_monotone ordered.2.2⟩

private theorem coarse_strict (group : Fin 2) :
    StrictMono (coarseCap group).x ∧ StrictMono (coarseCap group).y ∧ StrictMono (coarseCap group).z := by
  refine ⟨Fin.strictMono_iff_lt_succ.mpr fun i => ?_, Fin.strictMono_iff_lt_succ.mpr fun i => ?_,
    Fin.strictMono_iff_lt_succ.mpr fun i => ?_⟩
  · have h := ((coarse_margins group).1 i).1
    omega
  · have h := ((coarse_margins group).1 i).2.1
    omega
  · have h := ((coarse_margins group).1 i).2.2
    omega

private theorem group_covers (j : Fin 6) : ∃ group : Fin 2, j ∈ coarseSupport group := by
  have member : j ∈ coarseSupport 0 ∪ coarseSupport 1 := by
    rw [coarse_support_partition.2.2.2]
    exact Finset.mem_univ j
  rcases Finset.mem_union.mp member with first | second
  · exact ⟨0, first⟩
  · exact ⟨1, second⟩

private theorem coarse_at_threshold {group : Fin 2} {j : Fin 6} (selected : j ∈ coarseSupport group) :
    (coarseCap group).load (boundary j) = (coarseCap group).threshold := by
  simpa only [if_pos selected] using (coarse_margins group).2.2 j

private theorem coarse_unselected_lt {group : Fin 2} {j : Fin 6}
    (unselected : j ∉ coarseSupport group) :
    (coarseCap group).load (boundary j) < (coarseCap group).threshold := by
  have gap := (coarse_margins group).2.2 j
  simp only [if_neg unselected] at gap
  omega

private def gluedChildCap (bound : Nat) (group : Fin 2) (cap : Cap width width width) :
    Cap (6 * width) (6 * width) (6 * width) :=
  glueCap bound (coarseCap group) (childOffsets group cap)

private theorem glued_accepts_child (bound : Nat) (cap : Cap width width width) {group : Fin 2}
    {j : Fin 6} (selected : j ∈ coarseSupport group) (s : Cell width width width) :
    (gluedChildCap bound group cap).Accepts (blockCell (boundary j) s) ↔ cap.Accepts s := by
  have aligned (coordinate : Fin 6 → Fin 6) : coordinate j ∈ (coarseSupport group).image coordinate :=
    Finset.mem_image_of_mem coordinate selected
  apply glueCap_accepts_on_threshold (coarse_at_threshold selected)
  simp only [childOffsets, selectedProfile, if_pos (aligned _), Cap.load]
  omega

/-- The constructed list contains one copy of each child cap for each of the two groups. -/
def parentCaps (bound : Nat) (caps : List (Cap width width width)) :
    List (Cap (6 * width) (6 * width) (6 * width)) :=
  caps.map (gluedChildCap bound 0) ++ caps.map (gluedChildCap bound 1)

theorem parentCaps_length (bound : Nat) (caps : List (Cap width width width)) :
    (parentCaps bound caps).length = 2 * caps.length := by
  simp [parentCaps, Nat.two_mul]

private theorem mem_parentCaps {bound : Nat} {caps : List (Cap width width width)}
    {parentCap : Cap (6 * width) (6 * width) (6 * width)} :
    parentCap ∈ parentCaps bound caps ↔
      ∃ group : Fin 2, ∃ cap ∈ caps, gluedChildCap bound group cap = parentCap := by
  simp [parentCaps]

/-- Positive child demand supplies a cap in each group to cover strictly higher refusal blocks. -/
theorem parentCaps_realizes {child : Table width width width} {caps : List (Cap width width width)}
    (cover : Realizes child caps) (proper : ∃ s, child s = false) {bound : Nat}
    (bounded : ∀ cap ∈ caps, ShiftedProfilesBounded cap bound) :
    Realizes (parentTable child) (parentCaps bound caps) := by
  have childCap : ∃ cap, cap ∈ caps := by
    obtain ⟨s, refused⟩ := proper
    have nonempty : caps ≠ [] := by
      intro empty
      have admitted : child s = true := (cover.2 s).mpr (by simp [empty])
      rw [refused] at admitted
      contradiction
    exact List.exists_mem_of_ne_nil _ nonempty
  refine ⟨?_, ?_⟩
  · intro _ member
    obtain ⟨group, cap, inChild, rfl⟩ := mem_parentCaps.mp member
    exact glueCap_monotone (childOffsets_bounded group (bounded cap inChild)) (coarse_strict group)
      (childOffsets_monotone group (cover.1 cap inChild))
  · intro p
    obtain ⟨coarse, suffix, rfl⟩ := exists_blockCell p
    rw [parentTable_blockCell_iff]
    constructor
    · intro admitted _ member
      obtain ⟨group, cap, inChild, rfl⟩ := mem_parentCaps.mp member
      have strict := glueCap_preserves_strict_coarse (coarse := coarseCap group)
        (childOffsets_bounded group (bounded cap inChild)) coarse suffix
      rcases admitted with coarseAdmission | ⟨⟨j, rfl⟩, childAdmission⟩
      · apply strict.1
        have gap : (coarseCap group).load coarse ≤ (coarseCap group).threshold - 1 :=
          (coarse_margins group).2.1 coarse.1 coarse.2.1 coarse.2.2 coarseAdmission
        omega
      · by_cases selected : j ∈ coarseSupport group
        · exact (glued_accepts_child bound cap selected suffix).mpr
            ((cover.2 suffix).mp childAdmission cap inChild)
        · exact strict.1 (coarse_unselected_lt selected)
    · intro allAccept
      by_cases atSeed : ∃ j : Fin 6, coarse = boundary j
      · obtain ⟨j, rfl⟩ := atSeed
        obtain ⟨group, selected⟩ := group_covers j
        refine Or.inr ⟨⟨j, rfl⟩, (cover.2 suffix).mpr ?_⟩
        intro cap inChild
        exact (glued_accepts_child bound cap selected suffix).mp
          (allAccept _ (mem_parentCaps.mpr ⟨group, cap, inChild, rfl⟩))
      · refine Or.inl ((table_eq_true_iff coarse).mpr ?_)
        intro j below
        obtain ⟨group, selected⟩ := group_covers j
        obtain ⟨cap, inChild⟩ := childCap
        have rejected := glueCap_rejects_above_threshold
          (childOffsets_bounded group (bounded cap inChild)) (coarse_strict group)
          (coarse_at_threshold selected) below (fun eq => atSeed ⟨j, eq.symm⟩) suffix
        have accepted := allAccept _ (mem_parentCaps.mpr ⟨group, cap, inChild, rfl⟩)
        exact (not_lt_of_ge accepted) rejected

/-- A repeated proper child with a least-size cap list gives a parent of exactly twice that size. -/
theorem parent_exact_twice [NeZero width] {child : Table width width width}
    {caps : List (Cap width width width)} (cover : Realizes child caps) (proper : ∃ s, child s = false)
    (least : ∀ other : List (Cap width width width), Realizes child other → caps.length ≤ other.length) :
    (∃ parent : List (Cap (6 * width) (6 * width) (6 * width)),
      parent.length = 2 * caps.length ∧ Realizes (parentTable child) parent) ∧
    ∀ parent : List (Cap (6 * width) (6 * width) (6 * width)),
      Realizes (parentTable child) parent → 2 * caps.length ≤ parent.length := by
  refine ⟨⟨parentCaps (childCoefficientBound caps) caps, parentCaps_length _ _,
    parentCaps_realizes cover proper (fun _ member => childCoefficientBound_bounded member)⟩, ?_⟩
  intro _ parentCover
  refine equal_demand_lower_bound
    (fun coarse admitted suffix => (parentTable_blockCell_iff child coarse suffix).mpr (Or.inl admitted))
    parentCover caps.length ?_
  intro j restricted restrictedCover
  exact least restricted (by simpa only [parentTable_child] using restrictedCover)

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.SixB.parentTable_blockCell_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms parentTable_blockCell_iff

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.SixB.parentTable_proper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms parentTable_proper

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.SixB.childCoefficientBound_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms childCoefficientBound_bounded

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.SixB.parentCaps_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms parentCaps_length

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.SixB.parentCaps_realizes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms parentCaps_realizes

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.SixB.parent_exact_twice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms parent_exact_twice

end Minerva.Experiments.AdditiveCapCertificates.SixB
