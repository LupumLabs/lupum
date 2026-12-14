import Minerva.Experiments.AdditiveCapFiberLift
import Minerva.Experiments.AdditiveCapSixB

/-!
# The SixB lower bound after substitution

The checked four-subset certificate bounds the number of child blocks in
which any one cap can reject a cell. The incidence count then applies to every
exact parent cover. All suffixes over a coarse admission must be accepted.
The side-24 control checks what happens when only its zero suffix is tested.
-/

namespace Minerva.Experiments.AdditiveCapCertificates.SixB

open AdditiveCapFiberLift

variable {kx ky kz : Nat} [NeZero kx] [NeZero ky] [NeZero kz]

/-- A fine cap accepting the full admitted fibers rejects cells in at most three children. -/
theorem active_children_le_three (cap : Cap (6 * kx) (6 * ky) (6 * kz))
    (acceptsFibers : ∀ p, table p = true → ∀ s, cap.Accepts (blockCell p s)) :
    (activeChildren cap boundary).card ≤ 3 :=
  activeChildren_card_le table boundary accepts_at_most_three cap acceptsFibers

/-- Every child lower bound holds for its parent, and their sum is at most three
times the number of caps in any exact parent cover. -/
theorem child_demand_lower_bound {fine : Table (6 * kx) (6 * ky) (6 * kz)}
    (admittedFibers : ∀ p, table p = true → ∀ s, fine (blockCell p s) = true)
    {caps : List (Cap (6 * kx) (6 * ky) (6 * kz))} (cover : Realizes fine caps)
    (demand : Fin 6 → Nat)
    (childLower : ∀ j (restricted : List (Cap kx ky kz)),
      Realizes (fun s => fine (blockCell (boundary j) s)) restricted → demand j ≤ restricted.length) :
    (∀ j, demand j ≤ caps.length) ∧ (∑ j, demand j) ≤ 3 * caps.length :=
  cover_lower_bound table boundary accepts_at_most_three admittedFibers cover demand childLower

/-- Six children with the same lower bound force at least twice that many parent caps. -/
theorem equal_demand_lower_bound {fine : Table (6 * kx) (6 * ky) (6 * kz)}
    (admittedFibers : ∀ p, table p = true → ∀ s, fine (blockCell p s) = true)
    {caps : List (Cap (6 * kx) (6 * ky) (6 * kz))} (cover : Realizes fine caps) (c : Nat)
    (childLower : ∀ j (restricted : List (Cap kx ky kz)),
      Realizes (fun s => fine (blockCell (boundary j) s)) restricted → c ≤ restricted.length) :
    2 * c ≤ caps.length := by
  have total := (child_demand_lower_bound admittedFibers cover (fun _ => c) childLower).2
  simp at total
  omega

/-- On the side-24 grid this cap uses each full level as its own profile value. -/
def zeroSuffixControlCap : Cap 24 24 24 :=
  ⟨fun i => i.val, fun i => i.val, fun i => i.val, 36⟩

/-- All 130 coarse admissions pass at suffix zero. The same monotone cap rejects
the top suffix in every child, so testing just these representatives loses the lower bound. -/
theorem zero_suffix_accepts_with_six_active :
    zeroSuffixControlCap.ProfilesMonotone ∧
    (∀ p : Cell 6 6 6, table p = true →
      zeroSuffixControlCap.Accepts (blockCell p ((0, 0, 0) : Cell 4 4 4))) ∧
    (∀ i, zeroSuffixControlCap.Rejects (blockCell (boundary i) ((3, 3, 3) : Cell 4 4 4))) ∧
    (activeChildren (kx := 4) (ky := 4) (kz := 4) zeroSuffixControlCap boundary).card = 6 := by
  have profile : Monotone (fun i : Fin 24 => (i.val : Int)) := fun _ _ h => Int.ofNat_le.mpr h
  have pass : ∀ x y z : Fin 6, table (x, y, z) = true →
      zeroSuffixControlCap.Accepts (blockCell (x, y, z) ((0, 0, 0) : Cell 4 4 4)) := by
    unfold Cap.Accepts
    decide
  have reject : ∀ i, zeroSuffixControlCap.Rejects
      (blockCell (boundary i) ((3, 3, 3) : Cell 4 4 4)) := by
    unfold Cap.Rejects
    decide
  refine ⟨⟨profile, profile, profile⟩, fun p => pass p.1 p.2.1 p.2.2, reject, ?_⟩
  have allActive : activeChildren (kx := 4) (ky := 4) (kz := 4) zeroSuffixControlCap boundary =
      Finset.univ := by
    ext i
    simp only [activeChildren, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact ⟨(3, 3, 3), reject i⟩
  simp [allActive]

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.SixB.active_children_le_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms active_children_le_three

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.SixB.child_demand_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms child_demand_lower_bound

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.SixB.equal_demand_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms equal_demand_lower_bound

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.SixB.zero_suffix_accepts_with_six_active' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms zero_suffix_accepts_with_six_active

end Minerva.Experiments.AdditiveCapCertificates.SixB
