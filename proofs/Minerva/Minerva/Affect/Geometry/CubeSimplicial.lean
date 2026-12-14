import Minerva.Affect.Geometry.CubeNerve
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex

/-! The finite chain interface in Mathlib’s simplicial-set category. -/

namespace Minerva.Affect.Geometry.Cube

open CategoryTheory Simplicial Opposite
universe u

/-- The chain interface as a simplicial set, with explicit universe lifting. -/
def simplicial (n : ℕ) : SSet.{u} where
  obj d := ULift.{u} (Simplex n d.unop.len)
  map α := ↾fun s => ⟨s.down.reindex α.unop.toOrderHom⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def simplicialMap {n m : ℕ} (σ : Map n m) : simplicial.{u} n ⟶ simplicial m where
  app _ := ↾fun s => ⟨s.down.map σ⟩
  naturality _ _ _ := rfl

theorem simplicialMap_id (n : ℕ) : simplicialMap.{u} (Map.id n) = 𝟙 (simplicial n) := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro s
  exact congrArg ULift.up (Simplex.map_id s.down)

theorem simplicialMap_comp {n m p : ℕ} (σ : Map n m) (τ : Map m p) :
    simplicialMap.{u} (σ.comp τ) = simplicialMap σ ≫ simplicialMap τ := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro s
  exact congrArg ULift.up (Simplex.map_comp s.down σ τ).symm

/-- A semantic simplex determines its map from the standard simplex. -/
def simplexHom {n k : ℕ} (s : Simplex n k) : Δ[k] ⟶ simplicial.{u} n where
  app _ := ↾fun α => ⟨s.reindex (SSet.stdSimplex.objEquiv α).toOrderHom⟩
  naturality _ _ _ := rfl

theorem simplexHom_reindex {n k l : ℕ} (s : Simplex n k)
    (α : Fin (l + 1) →o Fin (k + 1)) :
    simplexHom.{u} (s.reindex α) =
      SSet.stdSimplex.map (SimplexCategory.Hom.mk α) ≫ simplexHom s := rfl

theorem simplexHom_map {n m k : ℕ} (s : Simplex n k) (σ : Map n m) :
    simplexHom.{u} (s.map σ) = simplexHom s ≫ simplicialMap σ := rfl

theorem simplexHom_injective {n k : ℕ} (s : Simplex n k) (strict : StrictMono s)
    (d : SimplexCategoryᵒᵖ) : Function.Injective ((simplexHom.{u} s).app d) := by
  intro a b equal
  apply SSet.stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext _ _
  funext i
  exact strict.injective (congrArg (fun z => z.down i) equal)

end Minerva.Affect.Geometry.Cube

/-- info: 'Minerva.Affect.Geometry.Cube.simplicial' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.simplicial

/-- info: 'Minerva.Affect.Geometry.Cube.simplicialMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.simplicialMap

/-- info: 'Minerva.Affect.Geometry.Cube.simplicialMap_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.simplicialMap_id

/-- info: 'Minerva.Affect.Geometry.Cube.simplicialMap_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.simplicialMap_comp

/-- info: 'Minerva.Affect.Geometry.Cube.simplexHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.simplexHom

/-- info: 'Minerva.Affect.Geometry.Cube.simplexHom_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.simplexHom_reindex

/-- info: 'Minerva.Affect.Geometry.Cube.simplexHom_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.simplexHom_map

/-- info: 'Minerva.Affect.Geometry.Cube.simplexHom_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.simplexHom_injective
