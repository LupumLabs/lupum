import Minerva.Affect.Geometry.BoundaryReconstruction

namespace Minerva.Affect.Geometry.FiniteBoundary.ReconstructionExamples

def coordinate (i : Bool) (p : Bool × Bool) : Bool := if i then p.1 else p.2

def diagonal : Finset (Bool × Bool) := {(false, false), (true, true)}

def antidiagonal : Finset (Bool × Bool) := {(false, true), (true, false)}

/-- Point separation does not recover correlations between different rows. -/
theorem coordinates_separate : Function.Injective (fun p i => coordinate i p) := by
  intro p q same
  exact Prod.ext (congrFun same true) (congrFun same false)

theorem diagonal_reconstruct : reconstruct coordinate diagonal = Finset.univ := by
  unfold reconstruct joint coordinate diagonal
  decide

theorem diagonal_not_lossless : ¬ Lossless coordinate diagonal := by
  rw [lossless_iff_reconstruct_eq]
  rw [diagonal_reconstruct]
  decide

/-- Equal local possibilities admit incompatible observations of their joint witnesses. -/
theorem equal_marginals_distinct_observations :
    Fills coordinate (fun _ => Finset.univ) diagonal ∧
    Fills coordinate (fun _ => Finset.univ) antidiagonal ∧
    diagonal.image (fun p => decide (p.1 = p.2)) = {true} ∧
    antidiagonal.image (fun p => decide (p.1 = p.2)) = {false} := by
  unfold Fills coordinate diagonal antidiagonal
  decide

/-- Surjective commuting maps preserve realization but need not preserve reconstruction. -/
theorem commuting_surjections_not_lossless :
    let r : Bool → Bool × Bool → Bool × Bool := fun _ p => p
    let g : Bool × Bool → Bool × Bool := id
    let k : Bool → Bool × Bool → Bool := coordinate
    (∀ i u, coordinate i (g u) = k i (r i u)) ∧
    Function.Surjective g ∧ (∀ i, Function.Surjective (k i)) ∧
    Lossless r diagonal ∧ ¬ Lossless coordinate (diagonal.image g) ∧
    ¬ JointLifting r (fun i => diagonal.image (r i)) coordinate g k := by
  dsimp only
  refine ⟨fun _ _ => rfl, Function.surjective_id, ?_, ?_, ?_, ?_⟩
  · intro i b
    exact ⟨(b, b), by cases i <;> rfl⟩
  · unfold Lossless diagonal
    decide
  · simpa only [Finset.image_id] using diagonal_not_lossless
  · unfold JointLifting coordinate diagonal
    decide

end Minerva.Affect.Geometry.FiniteBoundary.ReconstructionExamples

/-- info: 'Minerva.Affect.Geometry.FiniteBoundary.ReconstructionExamples.coordinate' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.FiniteBoundary.ReconstructionExamples.coordinate

/-- info: 'Minerva.Affect.Geometry.FiniteBoundary.ReconstructionExamples.diagonal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.FiniteBoundary.ReconstructionExamples.diagonal

/-- info: 'Minerva.Affect.Geometry.FiniteBoundary.ReconstructionExamples.antidiagonal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.FiniteBoundary.ReconstructionExamples.antidiagonal

/-- info: 'Minerva.Affect.Geometry.FiniteBoundary.ReconstructionExamples.coordinates_separate' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.FiniteBoundary.ReconstructionExamples.coordinates_separate

/-- info: 'Minerva.Affect.Geometry.FiniteBoundary.ReconstructionExamples.diagonal_reconstruct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.FiniteBoundary.ReconstructionExamples.diagonal_reconstruct

/-- info: 'Minerva.Affect.Geometry.FiniteBoundary.ReconstructionExamples.diagonal_not_lossless' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.FiniteBoundary.ReconstructionExamples.diagonal_not_lossless

/-- info: 'Minerva.Affect.Geometry.FiniteBoundary.ReconstructionExamples.equal_marginals_distinct_observations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.FiniteBoundary.ReconstructionExamples.equal_marginals_distinct_observations

/-- info: 'Minerva.Affect.Geometry.FiniteBoundary.ReconstructionExamples.commuting_surjections_not_lossless' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.FiniteBoundary.ReconstructionExamples.commuting_surjections_not_lossless
