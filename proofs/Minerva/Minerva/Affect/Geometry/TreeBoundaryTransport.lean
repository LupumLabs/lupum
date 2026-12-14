import Minerva.Affect.Geometry.TreeBoundary
import Mathlib.CategoryTheory.Types.Basic

/-!
Transport the entire compatible relation. Pointwise existence does not choose
a natural extension, and finite rows at each world need not have finite total support.
-/

namespace Minerva.Affect.Geometry

open CategoryTheory

universe u

variable {I C : Type u} [Category.{u} C] {G : SimpleGraph I}

structure TreeDiagram (G : SimpleGraph I) (W : I → C ⥤ Type u) where
  relations : ∀ c, TreeRelations G (fun i => (W i).obj c)
  stable : ∀ {c d} (f : c ⟶ d) {i j}, G.Adj i j → ∀ {x y},
    (relations c).relates i j x y →
      (relations d).relates i j ((W i).map f x) ((W j).map f y)

namespace TreeDiagram

variable {W : I → C ⥤ Type u} (D : TreeDiagram G W)

def joint : C ⥤ Type u where
  obj c := (D.relations c).Joint
  map f := ↾fun s => ⟨fun i => (W i).map f (s.val i),
    fun i j edge => D.stable f edge (s.property i j edge)⟩
  map_id c := by
    apply ConcreteCategory.hom_ext
    intro s
    apply Subtype.ext
    funext i
    exact (W i).map_id_apply c (s.val i)
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro s
    apply Subtype.ext
    funext i
    exact (W i).map_comp_apply f g (s.val i)

def projection (i : I) : D.joint ⟶ W i where
  app _ := ↾fun s => s.val i
  naturality _ _ _ := rfl

theorem projection_surjective (tree : G.IsTree) (c : C) (i : I) :
    Function.Surjective ((D.projection i).app c) :=
  (D.relations c).evaluation_surjective tree i

variable [Fintype I] [∀ i c, Fintype ((W i).obj c)]
variable {U : C ⥤ Type u} [∀ c, DecidableEq (U.obj c)]

/-- Finite images of complete joint relations, without a selected row per demand. -/
noncomputable def support (assemble : D.joint ⟶ U) (c : C) : Finset (U.obj c) := by
  classical
  letI : Fintype (D.joint.obj c) := inferInstanceAs (Fintype (D.relations c).Joint)
  exact Finset.univ.image (assemble.app c)

theorem mem_support (assemble : D.joint ⟶ U) (c : C) (x : U.obj c) :
    x ∈ D.support assemble c ↔ ∃ s, assemble.app c s = x := by
  classical
  simp [support]

theorem support_transport (assemble : D.joint ⟶ U) {c d : C} (f : c ⟶ d) :
    (D.support assemble c).image (U.map f) ⊆ D.support assemble d := by
  intro x member
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp member
  obtain ⟨s, rfl⟩ := (D.mem_support assemble c y).mp hy
  apply (D.mem_support assemble d _).mpr
  exact ⟨D.joint.map f s, assemble.naturality_apply f s⟩

/-- Exact local coverage survives at every world, including rows born later. -/
theorem support_fills (tree : G.IsTree) {V : I → C ⥤ Type u}
    [∀ i c, DecidableEq ((V i).obj c)] (observe : ∀ i, W i ⟶ V i)
    (restrict : ∀ i, U ⟶ V i) (assemble : D.joint ⟶ U)
    (commutes : ∀ i, assemble ≫ restrict i = D.projection i ≫ observe i) (c : C) :
    FiniteBoundary.Fills (fun i => (restrict i).app c)
      (fun i => Finset.univ.image ((observe i).app c)) (D.support assemble c) := by
  intro i
  ext x
  constructor
  · intro member
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp member
    obtain ⟨s, rfl⟩ := (D.mem_support assemble c y).mp hy
    exact Finset.mem_image.mpr ⟨s.val i, Finset.mem_univ _,
      (ConcreteCategory.congr_hom (NatTrans.congr_app (commutes i) c) s).symm⟩
  · intro member
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp member
    obtain ⟨s, hs⟩ := D.projection_surjective tree c i y
    refine Finset.mem_image.mpr ⟨assemble.app c s,
      (D.mem_support assemble c _).mpr ⟨s, rfl⟩, ?_⟩
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (commutes i) c) s).trans
      (congrArg ((observe i).app c) hs)

end TreeDiagram

end Minerva.Affect.Geometry

/-- info: 'Minerva.Affect.Geometry.TreeDiagram' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.TreeDiagram

/-- info: 'Minerva.Affect.Geometry.TreeDiagram.joint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.TreeDiagram.joint

/-- info: 'Minerva.Affect.Geometry.TreeDiagram.projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.TreeDiagram.projection

/-- info: 'Minerva.Affect.Geometry.TreeDiagram.projection_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.TreeDiagram.projection_surjective

/-- info: 'Minerva.Affect.Geometry.TreeDiagram.support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.TreeDiagram.support

/-- info: 'Minerva.Affect.Geometry.TreeDiagram.mem_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.TreeDiagram.mem_support

/-- info: 'Minerva.Affect.Geometry.TreeDiagram.support_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.TreeDiagram.support_transport

/-- info: 'Minerva.Affect.Geometry.TreeDiagram.support_fills' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.TreeDiagram.support_fills
