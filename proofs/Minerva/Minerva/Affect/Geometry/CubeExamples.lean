import Minerva.Affect.Geometry.Cube

/-! Endpoint, exchange, contraction, and information-loss boundaries for cube substitution. -/

namespace Minerva.Affect.Geometry.Cube.Examples

open CategoryTheory MinervaOrder.FutureEvidence Contextual

/-- Reusing an axis is admitted contraction. -/
def diagonal : Map 1 2 := fun _ => .axis 0

def swap : Map 2 2 := fun i => .axis i.rev

def weakening : Map 2 1 := Map.fst 1 1

def endpoint (b : Bool) : Map 0 1 := fun _ => .endpoint b

theorem swap_involution : swap.comp swap = Map.id 2 := by
  funext i
  simp [swap, Map.comp, Coordinate.substitute, Map.id]

universe u
variable {C : Type u} [Category.{u} C]

theorem contraction_identifies_faces (Γ : C ⥤ Type u) (b : Bool) :
    reindex (substitution Γ diagonal) (face Γ (0 : Fin 2) b) =
      reindex (substitution Γ diagonal) (face Γ (1 : Fin 2) b) := by
  rw [face_substitution, face_substitution]
  rfl

theorem swap_face (Γ : C ⥤ Type u) (i : Fin 2) (b : Bool) :
    reindex (substitution Γ swap) (face Γ i b) = face Γ i.rev b :=
  face_substitution _ _ _ _

theorem endpoint_face (Γ : C ⥤ Type u) (a b : Bool) :
    reindex (substitution Γ (endpoint a)) (face Γ (0 : Fin 1) b) =
      if a = b then Tope.top (Context Γ 0).Elements else Tope.bot (Context Γ 0).Elements := by
  rw [face_substitution]
  exact endpoint_phase Γ a b

theorem weakening_noninjective (Γ : C ⥤ Type u) (c : C) (a : Γ.obj c) :
    ¬ Function.Injective ((substitution Γ weakening).app c) := by
  intro injective
  have same : (substitution Γ weakening).app c (a, fun _ => false) =
      (substitution Γ weakening).app c (a, Fin.cases false (fun _ => true)) := by
    apply Prod.ext
    · rfl
    · funext i
      have zero := Fin.eq_zero i
      subst i
      rfl
  have impossible : false = true := congrArg (fun x => x.2 (1 : Fin 2)) (injective same)
  cases impossible

theorem weakening_preserves_cut (Γ : C ⥤ Type u) (P : Phase (Context Γ 1))
    (X : Algebra (Context Γ 1).Elements) (c : (Context Γ 2).Elements)
    (x : X.A.obj ((CategoryOfElements.map (substitution Γ weakening)).obj c)) :
    ((reindex (substitution Γ weakening) P).cutHom
      ((Algebra.reindex (substitution Γ weakening)).obj X)).f.app c x =
      (P.cutHom X).f.app ((CategoryOfElements.map (substitution Γ weakening)).obj c) x :=
  substitution_cut _ _ _ _ _ _

section OrderedWorlds
variable (n : ℕ)
local instance : Category (Vertex n) := Preorder.smallCategory (Vertex n)

/-- Boolean faces carried as values must not be confused with upward regions of ordered worlds. -/
theorem false_face_not_world_tope (i : Fin n) :
    ¬ ∃ T : Tope (Vertex n), ∀ v, T.holds v ↔ v i = false := by
  rintro ⟨T, same⟩
  have present : T.holds (fun _ => false) := (same _).mpr rfl
  have moved := T.up (homOfLE (show (fun _ : Fin n => false) ≤ (fun _ => true) from
    fun _ => (show (false : Bool) ≤ true by decide))) present
  have impossible : true = false := (same _).mp moved
  cases impossible
end OrderedWorlds

end Minerva.Affect.Geometry.Cube.Examples

/-- info: 'Minerva.Affect.Geometry.Cube.Examples.diagonal' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.Examples.diagonal

/-- info: 'Minerva.Affect.Geometry.Cube.Examples.swap' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.Examples.swap

/-- info: 'Minerva.Affect.Geometry.Cube.Examples.weakening' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.Examples.weakening

/-- info: 'Minerva.Affect.Geometry.Cube.Examples.endpoint' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.Examples.endpoint

/-- info: 'Minerva.Affect.Geometry.Cube.Examples.swap_involution' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.Examples.swap_involution

/-- info: 'Minerva.Affect.Geometry.Cube.Examples.contraction_identifies_faces' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.Examples.contraction_identifies_faces

/-- info: 'Minerva.Affect.Geometry.Cube.Examples.swap_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.Examples.swap_face

/-- info: 'Minerva.Affect.Geometry.Cube.Examples.endpoint_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.Examples.endpoint_face

/-- info: 'Minerva.Affect.Geometry.Cube.Examples.weakening_noninjective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.Examples.weakening_noninjective

/-- info: 'Minerva.Affect.Geometry.Cube.Examples.weakening_preserves_cut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.Examples.weakening_preserves_cut

/-- info: 'Minerva.Affect.Geometry.Cube.Examples.false_face_not_world_tope' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.Examples.false_face_not_world_tope
