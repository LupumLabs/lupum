import Minerva.Affect.Geometry.CubeSimplicial
import Minerva.Affect.Geometry.Staircase
import Mathlib.CategoryTheory.Limits.Shapes.Multiequalizer

/-! Compatible maps on the staircase tetrahedra glue as simplicial maps. -/

namespace Minerva.Affect.Geometry.Cube

open CategoryTheory CategoryTheory.Limits Simplicial Opposite
universe u

theorem staircase_jointly_surjective (d : SimplexCategoryᵒᵖ) (s : (simplicial.{u} 3).obj d) :
    ∃ π : Equiv.Perm (Fin 3), ∃ a : (Δ[3] : SSet.{u}).obj d,
      (simplexHom (staircase π)).app d a = s := by
  obtain ⟨π, α, equal⟩ := three_cover s.down
  exact ⟨π, SSet.stdSimplex.objMk α, congrArg ULift.up equal.symm⟩


def swapFirst (π : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 3) := (Equiv.swap 0 1).trans π
def swapLast (π : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 3) := (Equiv.swap 1 2).trans π

def faceInclusion (i : Fin 4) : (Δ[2] : SSet.{u}) ⟶ Δ[3] :=
  SSet.stdSimplex.map (SimplexCategory.δ i)

private def diagonalIndex : Fin 2 →o Fin 4 := ⟨![0, 3], by decide⟩
private def triangleDiagonalIndex : Fin 2 →o Fin 3 := ⟨![0, 2], by decide⟩

def diagonalInclusion : (Δ[1] : SSet.{u}) ⟶ Δ[3] :=
  SSet.stdSimplex.map (SimplexCategory.Hom.mk diagonalIndex)

private def triangleDiagonalInclusion : (Δ[1] : SSet.{u}) ⟶ Δ[2] :=
  SSet.stdSimplex.map (SimplexCategory.Hom.mk triangleDiagonalIndex)

private theorem diagonal_first : diagonalInclusion.{u} = triangleDiagonalInclusion ≫ faceInclusion 1 := by
  have h : SimplexCategory.Hom.mk diagonalIndex =
      SimplexCategory.Hom.mk triangleDiagonalIndex ≫ SimplexCategory.δ (1 : Fin 4) := by
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext _ _
    funext i
    fin_cases i <;> rfl
  change SSet.stdSimplex.map _ = _
  rw [h, SSet.stdSimplex.map_comp]
  rfl

private theorem diagonal_last : diagonalInclusion.{u} = triangleDiagonalInclusion ≫ faceInclusion 2 := by
  have h : SimplexCategory.Hom.mk diagonalIndex =
      SimplexCategory.Hom.mk triangleDiagonalIndex ≫ SimplexCategory.δ (2 : Fin 4) := by
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext _ _
    funext i
    fin_cases i <;> rfl
  change SSet.stdSimplex.map _ = _
  rw [h, SSet.stdSimplex.map_comp]
  rfl

set_option maxRecDepth 10000 in
private theorem orders_connected : ∀ π τ : Equiv.Perm (Fin 3),
    τ = π ∨ τ = swapFirst π ∨ τ = swapLast π ∨
      τ = swapFirst (swapLast π) ∨ τ = swapLast (swapFirst π) ∨
      τ = swapFirst (swapLast (swapFirst π)) := by decide +kernel

/-- Neighboring triangular restrictions are the complete matching condition. -/
structure Tetrahedra (X : SSet.{u}) where
  piece : Equiv.Perm (Fin 3) → ((Δ[3] : SSet.{u}) ⟶ X)
  first : ∀ π, faceInclusion 1 ≫ piece π = faceInclusion 1 ≫ piece (swapFirst π)
  last : ∀ π, faceInclusion 2 ≫ piece π = faceInclusion 2 ≫ piece (swapLast π)

namespace Tetrahedra
variable {X : SSet.{u}}

private theorem diagonal_step_first (F : Tetrahedra X) (π : Equiv.Perm (Fin 3)) :
    diagonalInclusion ≫ F.piece π = diagonalInclusion ≫ F.piece (swapFirst π) := by
  rw [diagonal_first, Category.assoc, Category.assoc, F.first]

private theorem diagonal_step_last (F : Tetrahedra X) (π : Equiv.Perm (Fin 3)) :
    diagonalInclusion ≫ F.piece π = diagonalInclusion ≫ F.piece (swapLast π) := by
  rw [diagonal_last, Category.assoc, Category.assoc, F.last]

theorem diagonal_agreement (F : Tetrahedra X) (π τ : Equiv.Perm (Fin 3)) :
    diagonalInclusion ≫ F.piece π = diagonalInclusion ≫ F.piece τ := by
  rcases orders_connected π τ with rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact F.diagonal_step_first π
  · exact F.diagonal_step_last π
  · exact (F.diagonal_step_last π).trans (F.diagonal_step_first (swapLast π))
  · exact (F.diagonal_step_first π).trans (F.diagonal_step_last (swapFirst π))
  · exact (F.diagonal_step_first π).trans
      ((F.diagonal_step_last (swapFirst π)).trans (F.diagonal_step_first (swapLast (swapFirst π))))

private theorem agree_via {r : ℕ} (F : Tetrahedra X)
    (π τ : Equiv.Perm (Fin 3)) (d : SimplexCategoryᵒᵖ)
    (a b : (Δ[3] : SSet.{u}).obj d)
    (ι κ : Fin (r + 1) →o Fin 4)
    (common : (staircase π).reindex ι = (staircase τ).reindex κ)
    (matching : SSet.stdSimplex.map (SimplexCategory.Hom.mk ι) ≫ F.piece π =
      SSet.stdSimplex.map (SimplexCategory.Hom.mk κ) ≫ F.piece τ)
    (same : (simplexHom (staircase π)).app d a = (simplexHom (staircase τ)).app d b)
    (factor : ((simplexHom (staircase π)).app d a).down.Factors ((staircase π).reindex ι)) :
    (F.piece π).app d a = (F.piece τ).app d b := by
  obtain ⟨γ, covers⟩ := factor
  let x : (Δ[r] : SSet.{u}).obj d := SSet.stdSimplex.objMk γ
  have ha : (SSet.stdSimplex.map (SimplexCategory.Hom.mk ι)).app d x = a := by
    apply simplexHom_injective _ (staircase_strictMono π) d
    exact congrArg ULift.up covers.symm
  have hb : (SSet.stdSimplex.map (SimplexCategory.Hom.mk κ)).app d x = b := by
    apply simplexHom_injective _ (staircase_strictMono τ) d
    calc
      _ = (simplexHom (staircase π)).app d
          ((SSet.stdSimplex.map (SimplexCategory.Hom.mk ι)).app d x) :=
        congrArg ULift.up (congrArg (fun t : Simplex 3 r => t.reindex γ) common).symm
      _ = (simplexHom (staircase π)).app d a := congrArg _ ha
      _ = _ := same
  have matched := congrArg (fun f : (Δ[r] : SSet.{u}) ⟶ X => f.app d x) matching
  change (F.piece π).app d ((SSet.stdSimplex.map (SimplexCategory.Hom.mk ι)).app d x) =
    (F.piece τ).app d ((SSet.stdSimplex.map (SimplexCategory.Hom.mk κ)).app d x) at matched
  rwa [ha, hb] at matched

set_option maxRecDepth 10000 in
private theorem staircase_diagonal : ∀ π : Equiv.Perm (Fin 3),
    (staircase π).reindex diagonalIndex = bodyDiagonal 3 := by decide +kernel

/-- Neighboring face equations imply agreement on every common simplex. -/
theorem agree (F : Tetrahedra X) (π τ : Equiv.Perm (Fin 3))
    (d : SimplexCategoryᵒᵖ) (a b : (Δ[3] : SSet.{u}).obj d)
    (same : (simplexHom (staircase π)).app d a = (simplexHom (staircase τ)).app d b) :
    (F.piece π).app d a = (F.piece τ).app d b := by
  let s := ((simplexHom (staircase π)).app d a).down
  have both : s.Factors (staircase π) ∧ s.Factors (staircase τ) := by
    refine ⟨⟨(SSet.stdSimplex.objEquiv a).toOrderHom, rfl⟩, ?_⟩
    exact ⟨(SSet.stdSimplex.objEquiv b).toOrderHom, congrArg ULift.down same⟩
  by_cases identical : τ = π
  · subst τ
    exact congrArg ((F.piece π).app d) (simplexHom_injective _ (staircase_strictMono π) d same)
  by_cases first : τ = swapFirst π
  · subst τ
    exact F.agree_via π (swapFirst π) d a b
      (Fin.succAboveOrderEmb (1 : Fin 4)).toOrderHom
      (Fin.succAboveOrderEmb (1 : Fin 4)).toOrderHom
      (shared_first_face π) (F.first π) same ((first_face_overlap π s).mp both)
  by_cases last : τ = swapLast π
  · subst τ
    exact F.agree_via π (swapLast π) d a b
      (Fin.succAboveOrderEmb (2 : Fin 4)).toOrderHom
      (Fin.succAboveOrderEmb (2 : Fin 4)).toOrderHom
      (shared_last_face π) (F.last π) same ((last_face_overlap π s).mp both)
  apply F.agree_via π τ d a b diagonalIndex diagonalIndex
    ((staircase_diagonal π).trans (staircase_diagonal τ).symm) (F.diagonal_agreement π τ) same
  rw [staircase_diagonal]
  exact (nonadjacent_overlap π τ identical first last s).mp both

private noncomputable def glueApp (F : Tetrahedra X) (d : SimplexCategoryᵒᵖ)
    (s : (simplicial.{u} 3).obj d) : X.obj d :=
  let cover := staircase_jointly_surjective d s
  (F.piece (Classical.choose cover)).app d (Classical.choose (Classical.choose_spec cover))

private theorem glueApp_image (F : Tetrahedra X) (d : SimplexCategoryᵒᵖ)
    (π : Equiv.Perm (Fin 3)) (a : (Δ[3] : SSet.{u}).obj d) :
    F.glueApp d ((simplexHom (staircase π)).app d a) = (F.piece π).app d a := by
  unfold glueApp
  apply F.agree
  exact Classical.choose_spec (Classical.choose_spec (staircase_jointly_surjective d _))

/-- Choice of containing tetrahedron disappears by overlap agreement. -/
noncomputable def glue (F : Tetrahedra X) : simplicial.{u} 3 ⟶ X where
  app d := ↾F.glueApp d
  naturality d e α := by
    apply ConcreteCategory.hom_ext
    intro s
    obtain ⟨π, a, rfl⟩ := staircase_jointly_surjective d s
    change F.glueApp e ((simplicial 3).map α ((simplexHom (staircase π)).app d a)) =
      X.map α (F.glueApp d ((simplexHom (staircase π)).app d a))
    rw [← NatTrans.naturality_apply, F.glueApp_image, F.glueApp_image]
    exact (F.piece π).naturality_apply α a

theorem glue_piece (F : Tetrahedra X) (π : Equiv.Perm (Fin 3)) :
    simplexHom (staircase π) ≫ F.glue = F.piece π := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro a
  exact F.glueApp_image d π a

theorem glue_unique (F : Tetrahedra X) (g : simplicial.{u} 3 ⟶ X)
    (pieces : ∀ π, simplexHom (staircase π) ≫ g = F.piece π) : g = F.glue := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro s
  obtain ⟨π, a, rfl⟩ := staircase_jointly_surjective d s
  exact congrArg (fun h : (Δ[3] : SSet.{u}) ⟶ X => h.app d a)
    ((pieces π).trans (F.glue_piece π).symm)

@[ext] theorem ext (F G : Tetrahedra X) (same : F.piece = G.piece) : F = G := by
  cases F
  cases G
  cases same
  rfl

def restrict (g : simplicial.{u} 3 ⟶ X) : Tetrahedra X where
  piece π := simplexHom (staircase π) ≫ g
  first π := by
    simpa only [Simplex.face, simplexHom_reindex, Category.assoc, faceInclusion,
      SimplexCategory.δ, SimplexCategory.mkHom, swapFirst, swapLast] using
      congrArg (fun s : Simplex 3 2 => simplexHom s ≫ g) (shared_first_face π)
  last π := by
    simpa only [Simplex.face, simplexHom_reindex, Category.assoc, faceInclusion,
      SimplexCategory.δ, SimplexCategory.mkHom, swapFirst, swapLast] using
      congrArg (fun s : Simplex 3 2 => simplexHom s ≫ g) (shared_last_face π)

theorem restrict_glue (F : Tetrahedra X) : restrict F.glue = F := by
  apply Tetrahedra.ext
  funext π
  exact F.glue_piece π

theorem glue_restrict (g : simplicial.{u} 3 ⟶ X) : (restrict g).glue = g :=
  ((restrict g).glue_unique g (fun _ => rfl)).symm

noncomputable def gluingEquiv (X : SSet.{u}) :
    (simplicial.{u} 3 ⟶ X) ≃ Tetrahedra X where
  toFun := restrict
  invFun := glue
  left_inv := glue_restrict
  right_inv := restrict_glue

def post {Y : SSet.{u}} (F : Tetrahedra X) (f : X ⟶ Y) : Tetrahedra Y where
  piece π := F.piece π ≫ f
  first π := by rw [← Category.assoc, F.first, Category.assoc]
  last π := by rw [← Category.assoc, F.last, Category.assoc]

theorem glue_post {Y : SSet.{u}} (F : Tetrahedra X) (f : X ⟶ Y) :
    (F.post f).glue = F.glue ≫ f := by
  symm
  apply (F.post f).glue_unique
  intro π
  change simplexHom (staircase π) ≫ F.glue ≫ f = F.piece π ≫ f
  rw [← Category.assoc, F.glue_piece]

theorem restrict_post {Y : SSet.{u}} (g : simplicial.{u} 3 ⟶ X) (f : X ⟶ Y) :
    restrict (g ≫ f) = (restrict g).post f := by
  apply Tetrahedra.ext
  funext π
  exact (Category.assoc _ _ _).symm

/-- Evaluation after any admitted cube substitution follows the chosen local factorization. -/
theorem glue_substitution {n k : ℕ} (F : Tetrahedra X) (σ : Map n 3)
    (s : Simplex n k) (π : Equiv.Perm (Fin 3)) (α : Fin (k + 1) →o Fin 4)
    (factor : s.map σ = (staircase π).reindex α) :
    simplexHom s ≫ simplicialMap σ ≫ F.glue =
      SSet.stdSimplex.map (SimplexCategory.Hom.mk α) ≫ F.piece π := by
  rw [← Category.assoc, ← simplexHom_map, factor, simplexHom_reindex, Category.assoc, F.glue_piece]

end Tetrahedra
/-- Each oriented adjacency identifies the same triangular face in its two tetrahedra. -/
def staircaseShape : MultispanShape where
  L := Equiv.Perm (Fin 3) × Bool
  R := Equiv.Perm (Fin 3)
  fst e := e.1
  snd e := if e.2 then swapLast e.1 else swapFirst e.1

def staircaseDiagram : MultispanIndex staircaseShape SSet.{u} where
  left _ := Δ[2]
  right _ := Δ[3]
  fst e := faceInclusion (if e.2 then 2 else 1)
  snd e := faceInclusion (if e.2 then 2 else 1)

def staircaseCofork : Multicofork staircaseDiagram.{u} :=
  Multicofork.ofπ staircaseDiagram (simplicial 3) (fun π => simplexHom (staircase π)) (by
    rintro ⟨π, side⟩
    cases side
    · simpa [staircaseDiagram, staircaseShape, Tetrahedra.restrict] using
        (Tetrahedra.restrict (𝟙 (simplicial.{u} 3))).first π
    · simpa [staircaseDiagram, staircaseShape, Tetrahedra.restrict] using
        (Tetrahedra.restrict (𝟙 (simplicial.{u} 3))).last π)

private def coforkFamily (E : Multicofork staircaseDiagram.{u}) : Tetrahedra E.pt where
  piece := E.π
  first π := E.condition (π, false)
  last π := E.condition (π, true)

/-- The cube nerve is the colimit of its tetrahedra and neighboring triangular overlaps. -/
noncomputable def staircaseIsColimit : IsColimit staircaseCofork.{u} :=
  Multicofork.IsColimit.mk _
    (fun E => (coforkFamily E).glue)
    (fun E π => (coforkFamily E).glue_piece π)
    (fun E g agrees => (coforkFamily E).glue_unique g agrees)

end Minerva.Affect.Geometry.Cube

/-- info: 'Minerva.Affect.Geometry.Cube.staircase_jointly_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.staircase_jointly_surjective

/-- info: 'Minerva.Affect.Geometry.Cube.swapFirst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.swapFirst

/-- info: 'Minerva.Affect.Geometry.Cube.swapLast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.swapLast

/-- info: 'Minerva.Affect.Geometry.Cube.faceInclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.faceInclusion

/-- info: 'Minerva.Affect.Geometry.Cube.diagonalInclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.diagonalInclusion

/-- info: 'Minerva.Affect.Geometry.Cube.Tetrahedra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.Tetrahedra

/-- info: 'Minerva.Affect.Geometry.Cube.Tetrahedra.diagonal_agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.Tetrahedra.diagonal_agreement

/-- info: 'Minerva.Affect.Geometry.Cube.Tetrahedra.agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.Tetrahedra.agree

/-- info: 'Minerva.Affect.Geometry.Cube.Tetrahedra.glue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.Tetrahedra.glue

/-- info: 'Minerva.Affect.Geometry.Cube.Tetrahedra.glue_piece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.Tetrahedra.glue_piece

/-- info: 'Minerva.Affect.Geometry.Cube.Tetrahedra.glue_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.Tetrahedra.glue_unique

/-- info: 'Minerva.Affect.Geometry.Cube.Tetrahedra.ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.Tetrahedra.ext

/-- info: 'Minerva.Affect.Geometry.Cube.Tetrahedra.restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.Tetrahedra.restrict

/-- info: 'Minerva.Affect.Geometry.Cube.Tetrahedra.restrict_glue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.Tetrahedra.restrict_glue

/-- info: 'Minerva.Affect.Geometry.Cube.Tetrahedra.glue_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.Tetrahedra.glue_restrict

/-- info: 'Minerva.Affect.Geometry.Cube.Tetrahedra.gluingEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.Tetrahedra.gluingEquiv

/-- info: 'Minerva.Affect.Geometry.Cube.Tetrahedra.post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.Tetrahedra.post

/-- info: 'Minerva.Affect.Geometry.Cube.Tetrahedra.glue_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.Tetrahedra.glue_post

/-- info: 'Minerva.Affect.Geometry.Cube.Tetrahedra.restrict_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.Tetrahedra.restrict_post

/-- info: 'Minerva.Affect.Geometry.Cube.Tetrahedra.glue_substitution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.Tetrahedra.glue_substitution

/-- info: 'Minerva.Affect.Geometry.Cube.staircaseShape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.staircaseShape

/-- info: 'Minerva.Affect.Geometry.Cube.staircaseDiagram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.staircaseDiagram

/-- info: 'Minerva.Affect.Geometry.Cube.staircaseCofork' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.staircaseCofork

/-- info: 'Minerva.Affect.Geometry.Cube.staircaseIsColimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.staircaseIsColimit
