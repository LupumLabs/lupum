import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Pi

/-! Exact images distinguish a jointly realizable finite boundary from matching marginals. -/

namespace Minerva.Affect.Geometry.FiniteBoundary

variable {I U : Type*} {V : I → Type*} [∀ i, DecidableEq (V i)]

/-- A filler reproduces every prescribed local observation, including all its witnesses. -/
def Fills (restrict : ∀ i, U → V i) (faces : ∀ i, Finset (V i)) (X : Finset U) : Prop :=
  ∀ i, X.image (restrict i) = faces i

/-- Witness data and its exact-image certificate travel together. -/
structure Filling (restrict : ∀ i, U → V i) (faces : ∀ i, Finset (V i)) where
  witnesses : Finset U
  exact_images : Fills restrict faces witnesses

variable [Fintype I] [Fintype U]

/-- The largest possible filler candidate in the declared finite universe. -/
def joint (restrict : ∀ i, U → V i) (faces : ∀ i, Finset (V i)) : Finset U :=
  Finset.univ.filter fun u => ∀ i, restrict i u ∈ faces i

theorem mem_joint (restrict : ∀ i, U → V i) (faces : ∀ i, Finset (V i)) (u : U) :
    u ∈ joint restrict faces ↔ ∀ i, restrict i u ∈ faces i := by
  simp [joint]

theorem fills_subset_joint {restrict : ∀ i, U → V i} {faces : ∀ i, Finset (V i)}
    {X : Finset U} (h : Fills restrict faces X) : X ⊆ joint restrict faces := by
  intro u hu
  apply (mem_joint _ _ _).mpr
  intro i
  rw [← h i]
  exact Finset.mem_image.mpr ⟨u, hu, rfl⟩

theorem image_joint_subset (restrict : ∀ i, U → V i) (faces : ∀ i, Finset (V i)) (i : I) :
    (joint restrict faces).image (restrict i) ⊆ faces i := by
  intro v hv
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
  exact (mem_joint _ _ _).mp hu i

theorem exists_filler_iff (restrict : ∀ i, U → V i) (faces : ∀ i, Finset (V i)) :
    (∃ X, Fills restrict faces X) ↔ Fills restrict faces (joint restrict faces) := by
  constructor
  · rintro ⟨X, h⟩ i
    apply Finset.Subset.antisymm (image_joint_subset _ _ _)
    rw [← h i]
    exact Finset.image_subset_image (fills_subset_joint h)
  · exact fun h => ⟨joint restrict faces, h⟩

theorem fills_joint_iff (restrict : ∀ i, U → V i) (faces : ∀ i, Finset (V i)) :
    Fills restrict faces (joint restrict faces) ↔
      ∀ i, ∀ v ∈ faces i, ∃ u ∈ joint restrict faces, restrict i u = v := by
  constructor
  · intro h i v hv
    exact Finset.mem_image.mp ((h i).symm ▸ hv)
  · intro h i
    exact Finset.Subset.antisymm (image_joint_subset _ _ _)
      (fun v hv => Finset.mem_image.mpr (h i v hv))

def maximalFilling (restrict : ∀ i, U → V i) (faces : ∀ i, Finset (V i))
    (h : Fills restrict faces (joint restrict faces)) : Filling restrict faces :=
  ⟨joint restrict faces, h⟩

/-- Commuting global and local observations transport the entire filler certificate. -/
theorem Fills.map {I U U' : Type*} {V V' : I → Type*}
    [∀ i, DecidableEq (V i)] [DecidableEq U'] [∀ i, DecidableEq (V' i)]
    {r : ∀ i, U → V i} {s : ∀ i, Finset (V i)} {X : Finset U}
    (h : Fills r s X) (g : U → U') (k : ∀ i, V i → V' i) (r' : ∀ i, U' → V' i)
    (commutes : ∀ i u, r' i (g u) = k i (r i u)) :
    Fills r' (fun i => (s i).image (k i)) (X.image g) := by
  intro i
  change (X.image g).image (r' i) = (s i).image (k i)
  rw [Finset.image_image, ← h i, Finset.image_image]
  congr 1
  funext u
  exact commutes i u

/-- A joint witness can exist while one prescribed observation has no extension. -/
theorem nonempty_joint_not_sufficient :
    ∃ (r : Bool → Bool → Bool) (s : Bool → Finset Bool),
      (joint r s).Nonempty ∧ ¬ ∃ X, Fills r s X := by
  refine ⟨fun _ u => u, fun b => if b then {false} else Finset.univ, ?_, ?_⟩
  · decide
  · rw [exists_filler_iff]
    unfold Fills
    decide

end Minerva.Affect.Geometry.FiniteBoundary

/-- info: 'Minerva.Affect.Geometry.FiniteBoundary.Fills' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.FiniteBoundary.Fills

/-- info: 'Minerva.Affect.Geometry.FiniteBoundary.Filling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.FiniteBoundary.Filling

/-- info: 'Minerva.Affect.Geometry.FiniteBoundary.joint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.FiniteBoundary.joint

/-- info: 'Minerva.Affect.Geometry.FiniteBoundary.mem_joint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.FiniteBoundary.mem_joint

/-- info: 'Minerva.Affect.Geometry.FiniteBoundary.fills_subset_joint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.FiniteBoundary.fills_subset_joint

/-- info: 'Minerva.Affect.Geometry.FiniteBoundary.image_joint_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.FiniteBoundary.image_joint_subset

/-- info: 'Minerva.Affect.Geometry.FiniteBoundary.exists_filler_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.FiniteBoundary.exists_filler_iff

/-- info: 'Minerva.Affect.Geometry.FiniteBoundary.fills_joint_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.FiniteBoundary.fills_joint_iff

/-- info: 'Minerva.Affect.Geometry.FiniteBoundary.maximalFilling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.FiniteBoundary.maximalFilling

/-- info: 'Minerva.Affect.Geometry.FiniteBoundary.Fills.map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.FiniteBoundary.Fills.map

/-- info: 'Minerva.Affect.Geometry.FiniteBoundary.nonempty_joint_not_sufficient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.FiniteBoundary.nonempty_joint_not_sufficient
