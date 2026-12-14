import Minerva.Affect.Geometry.PersistentObservation
import Minerva.Affect.Geometry.Cube

/-! An arbitrary invariant vertex predicate, and the growing-predicate obstruction. -/

namespace Minerva.Affect.Geometry.PersistentObservation.Examples

open CategoryTheory MinervaOrder.FutureEvidence
open Contextual

abbrev World := Bool
local instance : Category World := Preorder.smallCategory World
abbrev UnitContext : World ⥤ Type := (Functor.const World).obj Unit

/-- Any Boolean function of retained coordinates has the required transport law. -/
def vertexObservation {n : ℕ} (predicate : Cube.Vertex n → Bool) :
    Observation (Cube.Context UnitContext n) :=
  ofEvaluation (fun _ x => predicate x.2) (fun _ _ => rfl)

theorem vertex_phase_holds {n : ℕ} (predicate : Cube.Vertex n → Bool)
    (b : Bool) (c : (Cube.Context UnitContext n).Elements) :
    (phase (vertexObservation predicate) b).holds c ↔ predicate c.2.2 = b := Iff.rfl

/-- Coordinate faces are instances of the same readout interface. -/
theorem vertex_axis_phase {n : ℕ} (i : Fin n) (b : Bool) :
    phase (vertexObservation (fun x => x i)) b = Cube.face UnitContext i b :=
  Tope.ext fun _ => Iff.rfl

/-- A compound predicate also reconstructs complete evidence through its two cuts. -/
theorem vertex_reconstruction
    (X : Algebra (Cube.Context UnitContext 2).Elements)
    (c : (Cube.Context UnitContext 2).Elements) (x : X.A.obj c) :
    AlgebraOrder.join X
      (((phase (vertexObservation (fun v => v 0 && v 1)) false).cutHom X).f.app c x)
      (((phase (vertexObservation (fun v => v 0 && v 1)) true).cutHom X).f.app c x) = x :=
  cuts_join _ X c x

/-- The true phase grows along false → true; its pointwise complement cannot persist. -/
def growingPhase : Phase UnitContext where
  holds c := c.1 = true
  up {c d} f member := by
    have below : c.1 ≤ d.1 := leOfHom f.val
    rw [member] at below
    exact le_antisymm (by cases d.1 <;> decide) below

def root : UnitContext.Elements := ⟨false, ()⟩
def future : UnitContext.Elements := ⟨true, ()⟩
def advance : root ⟶ future := CategoryOfElements.homMk _ _ (homOfLE (by decide)) rfl

theorem growing_has_no_persistent_complement :
    ¬ ∃ Q : Phase UnitContext, ∀ c, Q.holds c ↔ ¬ growingPhase.holds c := by
  rintro ⟨Q, complement⟩
  have now : Q.holds root := (complement root).mpr (by change ¬ (false : Bool) = true; decide)
  have later := Q.up advance now
  exact (complement future).mp later rfl

theorem growing_is_not_an_invariant_readout :
    ¬ ∃ o : Observation UnitContext, phase o true = growingPhase := by
  rintro ⟨o, same⟩
  have later : (phase o true).holds future := by rw [same]; rfl
  have now : (phase o true).holds root := (value_map o advance).symm.trans later
  rw [same] at now
  change false = true at now
  cases now

def constantObservation (b : Bool) : Observation UnitContext :=
  ofEvaluation (fun _ _ => b) (fun _ _ => rfl)

theorem constant_readouts_distinct : constantObservation false ≠ constantObservation true := by
  intro same
  have impossible := congrArg (fun o => value o root) same
  change false = true at impossible
  cases impossible

/-- The existing bottom-determined subalgebra loses every distinction between cuts. -/
theorem zero_cuts_equal (X : Algebra UnitContext.Elements) :
    let Z := ((Tope.bot UnitContext.Elements).determined X).algebra
    (phase (constantObservation false) true).cutHom Z =
      (phase (constantObservation true) true).cutHom Z := by
  dsimp only
  apply Monad.Algebra.Hom.ext
  ext c x
  apply Subtype.ext
  have left := (((phase (constantObservation false) true).cutHom
    ((Tope.bot UnitContext.Elements).determined X).algebra).f.app c x).2
  have right := (((phase (constantObservation true) true).cutHom
    ((Tope.bot UnitContext.Elements).determined X).algebra).f.app c x).2
  change cut X (Cosieve.bot c) _ = _ at left right
  rw [Cut.bot] at left right
  exact left.symm.trans right

abbrev UnitValues : UnitContext.Elements ⥤ Type := (Functor.const _).obj Unit

theorem free_cut_faithful : Function.Injective
    (fun o : Observation UnitContext => (phase o true).cutHom (monad.free.obj UnitValues)) :=
  cut_true_injective _ (free_nonbottom UnitValues (fun _ => ⟨()⟩))

end Minerva.Affect.Geometry.PersistentObservation.Examples

/-- info: 'Minerva.Affect.Geometry.PersistentObservation.Examples.World' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.PersistentObservation.Examples.World

/-- info: 'Minerva.Affect.Geometry.PersistentObservation.Examples.UnitContext' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.PersistentObservation.Examples.UnitContext

/-- info: 'Minerva.Affect.Geometry.PersistentObservation.Examples.vertexObservation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.PersistentObservation.Examples.vertexObservation

/-- info: 'Minerva.Affect.Geometry.PersistentObservation.Examples.vertex_phase_holds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.PersistentObservation.Examples.vertex_phase_holds

/-- info: 'Minerva.Affect.Geometry.PersistentObservation.Examples.vertex_axis_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.PersistentObservation.Examples.vertex_axis_phase

/-- info: 'Minerva.Affect.Geometry.PersistentObservation.Examples.vertex_reconstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.PersistentObservation.Examples.vertex_reconstruction

/-- info: 'Minerva.Affect.Geometry.PersistentObservation.Examples.growingPhase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.PersistentObservation.Examples.growingPhase

/-- info: 'Minerva.Affect.Geometry.PersistentObservation.Examples.root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.PersistentObservation.Examples.root

/-- info: 'Minerva.Affect.Geometry.PersistentObservation.Examples.future' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.PersistentObservation.Examples.future

/-- info: 'Minerva.Affect.Geometry.PersistentObservation.Examples.advance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.PersistentObservation.Examples.advance

/-- info: 'Minerva.Affect.Geometry.PersistentObservation.Examples.growing_has_no_persistent_complement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.PersistentObservation.Examples.growing_has_no_persistent_complement

/-- info: 'Minerva.Affect.Geometry.PersistentObservation.Examples.growing_is_not_an_invariant_readout' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.PersistentObservation.Examples.growing_is_not_an_invariant_readout

/-- info: 'Minerva.Affect.Geometry.PersistentObservation.Examples.constantObservation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.PersistentObservation.Examples.constantObservation

/-- info: 'Minerva.Affect.Geometry.PersistentObservation.Examples.constant_readouts_distinct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.PersistentObservation.Examples.constant_readouts_distinct

/-- info: 'Minerva.Affect.Geometry.PersistentObservation.Examples.zero_cuts_equal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.PersistentObservation.Examples.zero_cuts_equal

/-- info: 'Minerva.Affect.Geometry.PersistentObservation.Examples.UnitValues' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.PersistentObservation.Examples.UnitValues

/-- info: 'Minerva.Affect.Geometry.PersistentObservation.Examples.free_cut_faithful' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.PersistentObservation.Examples.free_cut_faithful
