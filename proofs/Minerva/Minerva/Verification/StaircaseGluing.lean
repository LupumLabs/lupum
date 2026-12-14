import Minerva.Affect.Geometry.StaircaseGluing
import Minerva.Verification.CubeNerve

/-!
Families returned by generated CubeMap.apply form typed simplices, whose glued
interpretation follows any local factorization. Rust CubeSimplex admission and
iteration, and preservation of effectful certificates, remain separate.
-/

namespace Minerva.Verification.StaircaseGluing

open Aeneas Aeneas.Std Result affectus AffectusProof CategoryTheory Simplicial
open Affect.Geometry.Cube
open Minerva.Verification.Cube

universe u

/-- Monotonicity is obtained from the returned-call equations. -/
def returnedSimplex {source target : Usize} {k : ℕ}
    (σ : Map source.val target.val) (s : Simplex source.val k)
    (outputs : Fin (k + 1) → Array Bool target)
    (returned : ∀ i, cube.CubeMap.apply (ofMap σ).val (tabulate source (s i)) = ok (outputs i)) :
    Simplex target.val k :=
  ⟨fun i => read (outputs i), CubeNerve.outputs_monotone σ s outputs returned⟩

theorem returnedSimplex_eq {source target : Usize} {k : ℕ}
    (σ : Map source.val target.val) (s : Simplex source.val k)
    (outputs : Fin (k + 1) → Array Bool target)
    (returned : ∀ i, cube.CubeMap.apply (ofMap σ).val (tabulate source (s i)) = ok (outputs i)) :
    returnedSimplex σ s outputs returned = s.map σ := by
  apply OrderHom.ext _ _
  funext i
  change read (outputs i) = (s.map σ) i
  have arrays := Result.ok.inj ((returned i).symm.trans (CubeNerve.apply_vertex σ s i))
  rw [arrays, CubeNerve.read_tabulate]

theorem returned_glue {source : Usize} {k : ℕ} {X : SSet.{u}}
    (F : Tetrahedra X) (σ : Map source.val 3) (s : Simplex source.val k)
    (outputs : Fin (k + 1) → Array Bool 3#usize)
    (returned : ∀ i, cube.CubeMap.apply (ofMap σ).val (tabulate source (s i)) = ok (outputs i))
    (π : Equiv.Perm (Fin 3)) (α : Fin (k + 1) →o Fin 4)
    (factor : s.map σ = (staircase π).reindex α) :
    simplexHom (returnedSimplex σ s outputs returned) ≫ F.glue =
      SSet.stdSimplex.map (SimplexCategory.Hom.mk α) ≫ F.piece π := by
  rw [returnedSimplex_eq, simplexHom_map, Category.assoc]
  exact F.glue_substitution σ s π α factor

end Minerva.Verification.StaircaseGluing

/-- info: 'Minerva.Verification.StaircaseGluing.returnedSimplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.StaircaseGluing.returnedSimplex

/-- info: 'Minerva.Verification.StaircaseGluing.returnedSimplex_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.StaircaseGluing.returnedSimplex_eq

/-- info: 'Minerva.Verification.StaircaseGluing.returned_glue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.StaircaseGluing.returned_glue
