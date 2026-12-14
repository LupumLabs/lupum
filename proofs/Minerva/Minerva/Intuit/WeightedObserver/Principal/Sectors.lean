import Minerva.Intuit.WeightedObserver.Cost
import Mathlib.Algebra.Order.Floor.Div

/-! Canonical sectors use subset-sum breakpoints rather than all grid residues.
The potential is an accounting coordinate, not executable credit. -/

namespace Minerva.Intuit.WeightedObserver.Principal

variable {Atom : Type*} [Fintype Atom] [DecidableEq Atom] (w : Cost Atom) (d : Nat)

def potential (S : Finset Atom) (k : Nat) : Nat := k + w.sum S

def boundary (rho : Nat) (T : Finset Atom) : Nat := (w.sum T - rho) ⌈/⌉ d

omit [Fintype Atom] [DecidableEq Atom] in
theorem boundary_le_iff (positive : 0 < d) (rho q : Nat) (T : Finset Atom) :
    boundary w d rho T ≤ q ↔ w.sum T ≤ rho + d * q := by
  rw [boundary, ceilDiv_le_iff_le_mul positive, Nat.sub_le_iff_le_add]
  omega

omit [Fintype Atom] [DecidableEq Atom] in
theorem boundary_eq (positive : 0 < d) {rho : Nat} (residue : rho < d)
    (T : Finset Atom) : boundary w d rho T =
      w.sum T / d + if rho < w.sum T % d then 1 else 0 := by
  have decomposition := Nat.div_add_mod (w.sum T) d
  have remainder := Nat.mod_lt (w.sum T) positive
  have legal := (boundary_le_iff w d positive rho (boundary w d rho T) T).mp le_rfl
  by_cases split : rho < w.sum T % d
  · rw [if_pos split]
    apply Nat.le_antisymm
    · apply (boundary_le_iff w d positive rho _ T).mpr
      rw [Nat.mul_add, Nat.mul_one]
      omega
    · by_contra below
      have smaller : boundary w d rho T ≤ w.sum T / d := by omega
      have product := Nat.mul_le_mul_left d smaller
      omega
  · rw [if_neg split, Nat.add_zero]
    apply Nat.le_antisymm
    · apply (boundary_le_iff w d positive rho _ T).mpr
      omega
    · by_contra below
      have smaller : boundary w d rho T + 1 ≤ w.sum T / d := by omega
      have product := Nat.mul_le_mul_left d smaller
      rw [Nat.mul_add, Nat.mul_one] at product
      omega

omit [Fintype Atom] [DecidableEq Atom] in
theorem boundary_mono (positive : 0 < d) (rho : Nat) {S T : Finset Atom}
    (nested : S ⊆ T) : boundary w d rho S ≤ boundary w d rho T := by
  apply (boundary_le_iff w d positive rho _ S).mpr
  exact (w.sum_mono nested).trans
    ((boundary_le_iff w d positive rho _ T).mp le_rfl)

def starts : Finset Nat := (w.critical ∅).image (· % d)

abbrev Sector := { start : Nat // start ∈ starts w d }

@[simp] theorem zero_mem_starts : 0 ∈ starts w d := by
  exact Finset.mem_image.mpr ⟨0, w.zero_mem_critical ∅, Nat.zero_mod d⟩

theorem sum_residue_mem_starts (T : Finset Atom) : w.sum T % d ∈ starts w d := by
  apply Finset.mem_image.mpr
  refine ⟨w.sum T, (w.mem_critical_iff).mpr ⟨T, ?_, rfl⟩, rfl⟩
  simp

theorem start_lt (positive : 0 < d) (I : Sector w d) : I.val < d := by
  obtain ⟨t, _, equal⟩ := Finset.mem_image.mp I.property
  rw [← equal]
  exact Nat.mod_lt t positive

def sectorOf (rho : Nat) : Sector w d :=
  ⟨((starts w d).filter (· ≤ rho)).max' ⟨0, by simp⟩,
    (Finset.mem_filter.mp (Finset.max'_mem _ _)).1⟩

theorem sectorOf_le (rho : Nat) : (sectorOf w d rho).val ≤ rho := by
  have member : (sectorOf w d rho).val ∈ (starts w d).filter (· ≤ rho) :=
    Finset.max'_mem _ ⟨0, by simp⟩
  exact (Finset.mem_filter.mp member).2

theorem breakpoint_le_iff {rho breakpoint : Nat} (member : breakpoint ∈ starts w d) :
    breakpoint ≤ (sectorOf w d rho).val ↔ breakpoint ≤ rho := by
  constructor
  · exact fun below => below.trans (sectorOf_le w d rho)
  · exact fun below => Finset.le_max' _ breakpoint (Finset.mem_filter.mpr ⟨member, below⟩)

@[simp] theorem sectorOf_start (I : Sector w d) : sectorOf w d I.val = I := by
  apply Subtype.ext
  exact Nat.le_antisymm (sectorOf_le w d I.val)
    ((breakpoint_le_iff w d I.property).mpr le_rfl)

theorem boundary_sector (positive : 0 < d) {rho : Nat} (residue : rho < d)
    (T : Finset Atom) : boundary w d (sectorOf w d rho).val T = boundary w d rho T := by
  rw [boundary_eq w d positive (start_lt w d positive _) T,
    boundary_eq w d positive residue T]
  have same : ((sectorOf w d rho).val < w.sum T % d) ↔ (rho < w.sum T % d) := by
    have breakpoint := breakpoint_le_iff w d (sum_residue_mem_starts w d T) (rho := rho)
    omega
  simp only [same]

end Minerva.Intuit.WeightedObserver.Principal

/-- info: 'Minerva.Intuit.WeightedObserver.Principal.boundary_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Principal.boundary_le_iff
/-- info: 'Minerva.Intuit.WeightedObserver.Principal.boundary_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Principal.boundary_eq
/-- info: 'Minerva.Intuit.WeightedObserver.Principal.boundary_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Principal.boundary_mono
/-- info: 'Minerva.Intuit.WeightedObserver.Principal.zero_mem_starts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Principal.zero_mem_starts
/-- info: 'Minerva.Intuit.WeightedObserver.Principal.sum_residue_mem_starts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Principal.sum_residue_mem_starts
/-- info: 'Minerva.Intuit.WeightedObserver.Principal.start_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Principal.start_lt
/-- info: 'Minerva.Intuit.WeightedObserver.Principal.sectorOf_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Principal.sectorOf_le
/-- info: 'Minerva.Intuit.WeightedObserver.Principal.breakpoint_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Principal.breakpoint_le_iff
/-- info: 'Minerva.Intuit.WeightedObserver.Principal.sectorOf_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Principal.sectorOf_start
/-- info: 'Minerva.Intuit.WeightedObserver.Principal.boundary_sector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Principal.boundary_sector
