import Minerva.Affect.Geometry.Cube
import Affectus.Operations

/-! Correspondence between admitted production CubeMaps and contextual cube syntax. -/

namespace Minerva.Verification.Cube

open Aeneas Aeneas.Std Result affectus AffectusProof
open Affect.Geometry.Cube

/-- Raw translated records require the invariant enforced by Rust construction. -/
def mapEquiv (source target : Usize) :
    AdmittedCube source target ≃ Map source.val target.val :=
  (cubeEquiv source target).trans (Map.shapeEquiv source.val target.val).symm

def ofMap {source target : Usize} (σ : Map source.val target.val) :
    AdmittedCube source target := (mapEquiv source target).symm σ

theorem ofMap_admitted {source target : Usize} (σ : Map source.val target.val) :
    cube.CubeMap.new source (ofMap σ).val.coordinates = ok (.Ok (ofMap σ).val) :=
  encoded_new_accepts _

theorem coordinates_correspondence {source target : Usize} (σ : Map source.val target.val) :
    cube.CubeMap.impl.coordinates (ofMap σ).val = ok (ofMap σ).val.coordinates := rfl

theorem apply_correspondence {source target : Usize} (σ : Map source.val target.val)
    (values : Array Bool source) :
    cube.CubeMap.apply (ofMap σ).val values =
      ok (tabulate target (σ.eval (read values))) := by
  rw [show (ofMap σ).val = (encodeCube ((Map.shapeEquiv _ _) σ)).val from rfl, apply_correct]
  congr 2
  funext axis
  change evalCoordinate ((Coordinate.shapeEquiv _) (σ axis)) values =
    (σ axis).eval (read values)
  cases σ axis <;> rfl

theorem then_correspondence {source target finish : Usize}
    (σ : Map source.val target.val) (τ : Map target.val finish.val) :
    cube.CubeMap.then (ofMap σ).val (ofMap τ).val = ok (ofMap (σ.comp τ)).val := by
  change cube.CubeMap.then (encodeCube ((Map.shapeEquiv _ _) σ)).val
    (encodeCube ((Map.shapeEquiv _ _) τ)).val = _
  rw [then_correct]
  congr 3
  funext axis
  change composeCoordinate ((Map.shapeEquiv _ _) σ) ((Coordinate.shapeEquiv _) (τ axis)) =
    (Coordinate.shapeEquiv _) ((τ axis).substitute σ)
  cases τ axis <;> rfl

theorem identity_correspondence (size : Usize) :
    cube.CubeMap.identity size = ok (ofMap (source := size) (target := size) (Map.id size.val)).val :=
  identity_correct size

/-- Every admitted record is represented, including those produced by composition. -/
theorem recovers_admitted {source target : Usize} (admitted : AdmittedCube source target) :
    ofMap (mapEquiv source target admitted) = admitted :=
  (mapEquiv source target).symm_apply_apply admitted

end Minerva.Verification.Cube

/-- info: 'Minerva.Verification.Cube.mapEquiv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Cube.mapEquiv

/-- info: 'Minerva.Verification.Cube.ofMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Cube.ofMap

/-- info: 'Minerva.Verification.Cube.ofMap_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Cube.ofMap_admitted

/-- info: 'Minerva.Verification.Cube.coordinates_correspondence' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Cube.coordinates_correspondence

/-- info: 'Minerva.Verification.Cube.apply_correspondence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Cube.apply_correspondence

/-- info: 'Minerva.Verification.Cube.then_correspondence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Cube.then_correspondence

/-- info: 'Minerva.Verification.Cube.identity_correspondence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Cube.identity_correspondence

/-- info: 'Minerva.Verification.Cube.recovers_admitted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Cube.recovers_admitted
