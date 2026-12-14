import Minerva.Affect.Geometry.CubeNerve
import Minerva.Verification.Cube

/-!
The extracted CubeMap.apply preserves each vertex of the semantic nerve action.
This does not extract CubeSimplex or its Rust iteration and admission routines.
-/

namespace Minerva.Verification.CubeNerve

open Aeneas Aeneas.Std Result affectus AffectusProof
open Affect.Geometry.Cube
open Minerva.Verification.Cube

theorem read_tabulate {α : Type} (size : Usize) (f : Fin size.val → α) :
    read (tabulate size f) = f := by
  funext i
  simp [AffectusProof.read, tabulate]

theorem apply_vertex {source target : Usize} {k : ℕ}
    (σ : Map source.val target.val) (s : Simplex source.val k) (i : Fin (k + 1)) :
    cube.CubeMap.apply (ofMap σ).val (tabulate source (s i)) =
      ok (tabulate target ((s.map σ) i)) := by
  simpa [read_tabulate, Simplex.map] using apply_correspondence σ (tabulate source (s i))

/-- Any family returned by these actual generated calls is the mapped monotone chain. -/
theorem outputs_monotone {source target : Usize} {k : ℕ}
    (σ : Map source.val target.val) (s : Simplex source.val k)
    (outputs : Fin (k + 1) → Array Bool target)
    (returned : ∀ i, cube.CubeMap.apply (ofMap σ).val (tabulate source (s i)) = ok (outputs i)) :
    Monotone (fun i => read (outputs i)) := by
  have agrees (i : Fin (k + 1)) : read (outputs i) = (s.map σ) i := by
    have equal := (returned i).symm.trans (apply_vertex σ s i)
    have arrays := Result.ok.inj equal
    rw [arrays, read_tabulate]
  intro i j below
  change read (outputs i) ≤ read (outputs j)
  rw [agrees i, agrees j]
  exact (s.map σ).monotone below

theorem apply_reindex {source target : Usize} {k l : ℕ}
    (σ : Map source.val target.val) (s : Simplex source.val k)
    (α : Fin (l + 1) →o Fin (k + 1)) (i : Fin (l + 1)) :
    cube.CubeMap.apply (ofMap σ).val (tabulate source ((s.reindex α) i)) =
      ok (tabulate target (((s.map σ).reindex α) i)) :=
  apply_vertex σ s (α i)

end Minerva.Verification.CubeNerve

/-- info: 'Minerva.Verification.CubeNerve.read_tabulate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.CubeNerve.read_tabulate

/-- info: 'Minerva.Verification.CubeNerve.apply_vertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.CubeNerve.apply_vertex

/-- info: 'Minerva.Verification.CubeNerve.outputs_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.CubeNerve.outputs_monotone

/-- info: 'Minerva.Verification.CubeNerve.apply_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.CubeNerve.apply_reindex
