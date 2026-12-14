import Minerva.Experiments.AdditiveCapSixBFamily

/-!
# Boundary controls for the SixB digit construction

The depth-two labels use two applications of the paper's digit rule, starting
from a refused endpoint. Full singleton children give a separate control for
the proper-child hypothesis.
-/

namespace Minerva.Experiments.AdditiveCapCertificates.SixB.Examples

open AdditiveCapFiberLift (blockCell)

theorem refusal_is_outside_child_blocks :
    blockCell ((0, 3, 5) : Cell 6 6 6) ((0, 0, 0) : Cell 6 6 6) = (0, 18, 30) ∧
      boundary 0 ≤ (0, 3, 5) ∧ (∀ i : Fin 6, boundary i ≠ (0, 3, 5)) := by decide

private abbrev depthTwo : Table 36 36 36 := family 2

theorem adjacent_labels :
    depthTwo (0, 18, 30) = false ∧ depthTwo (0, 17, 30) = true ∧
      depthTwo (0, 18, 29) = true ∧ depthTwo (30, 18, 0) = true := by decide

theorem off_template_minimal_refusal :
    depthTwo (0, 18, 30) = false ∧
      ∀ p : Cell 36 36 36, p ≤ (0, 18, 30) → p ≠ (0, 18, 30) → depthTwo p = true := by
  obtain ⟨_, _, cover⟩ := (family_exact 2).1
  refine ⟨adjacent_labels.1, ?_⟩
  intro p below distinct
  have step : p.2.1 < 18 ∨ p.2.2 < 30 := by
    by_contra! h
    exact distinct (Prod.ext (le_antisymm below.1 (Fin.zero_le _))
      (Prod.ext (le_antisymm below.2.1 h.1) (le_antisymm below.2.2 h.2)))
  rcases step with y | z
  · exact cover.downwardClosed (q := ((0, 17, 30) : Cell 36 36 36))
      ⟨below.1, Nat.le_of_lt_succ y, below.2.2⟩ adjacent_labels.2.1
  · exact cover.downwardClosed (q := ((0, 18, 29) : Cell 36 36 36))
      ⟨below.1, below.2.1, Nat.le_of_lt_succ z⟩ adjacent_labels.2.2.1

private def fullChild : Table 1 1 1 := fun _ => true

theorem full_singleton_child_zero_caps : Realizes fullChild [] :=
  (checkCover_iff fullChild []).mp (by decide)

theorem full_singleton_parent_refusal :
    (∀ i : Fin 6, parentTable fullChild (boundary i) = true) ∧
      parentTable fullChild (0, 3, 5) = false := by decide

theorem full_singleton_parent_requires_caps : ¬ Realizes (parentTable fullChild) [] := by
  intro cover
  have accepted := (cover.2 (0, 3, 5)).mpr (by simp)
  rw [full_singleton_parent_refusal.2] at accepted
  exact Bool.noConfusion accepted

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.SixB.Examples.refusal_is_outside_child_blocks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms refusal_is_outside_child_blocks

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.SixB.Examples.adjacent_labels' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms adjacent_labels

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.SixB.Examples.off_template_minimal_refusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms off_template_minimal_refusal

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.SixB.Examples.full_singleton_child_zero_caps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms full_singleton_child_zero_caps

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.SixB.Examples.full_singleton_parent_refusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms full_singleton_parent_refusal

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.SixB.Examples.full_singleton_parent_requires_caps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms full_singleton_parent_requires_caps

end Minerva.Experiments.AdditiveCapCertificates.SixB.Examples
