import Minerva.Experiments.CutLogic.BooleanCover

/-!
# Preorders validate what their antisymmetric quotients validate

The question. The checker accepts reflexive transitive tables, that is preorders, while the
Boolean cover of `BooleanCover` maps onto partial orders. Does validity on a preorder reduce to
its quotient by mutual accessibility?

What the module owns:

* `isImage_antisymmetrization`: Mathlib's `toAntisymmetrization` is a surjective p-morphism
  from a preorder onto its antisymmetrization;
* `valid_antisymmetrization_iff`: a preorder and its antisymmetrization validate the same
  formulas. A model on the preorder is pulled from one on the quotient that reads each class
  at a chosen representative, and atomic forcing agrees on mutually accessible worlds;
* `valid_of_mem_boundedLogic`: a formula of `boundedLogic` is valid on every finite preorder
  with a greatest and a least world, since the quotient is then a finite bounded poset.

Remark, not mechanized. The reduction is needed: a preorder whose greatest worlds form a
cluster of two is not a p-morphic image of any finite poset, because a maximal point of the
source must map to a world that lies below no other world.

Reused, not owned: `Antisymmetrization`, `toAntisymmetrization`, `ofAntisymmetrization` and
their order lemmas from Mathlib.
-/

namespace Minerva.Experiments.CutLogic

open MinervaOrder.Intuitionistic MinervaOrder.ResidualReindexing Minerva.Intuit

universe u a

variable {W : Type u} [Preorder W] {Atom : Type a}

/-- The quotient map of a preorder onto its antisymmetrization. -/
def toAntisymmetrizationHom : W →o Antisymmetrization W (· ≤ ·) :=
  ⟨toAntisymmetrization (· ≤ ·), toAntisymmetrization_mono⟩

theorem upLift_toAntisymmetrization : UpLift (toAntisymmetrizationHom (W := W)) := by
  intro w q below
  refine ⟨ofAntisymmetrization (· ≤ ·) q, ?_, toAntisymmetrization_ofAntisymmetrization _ q⟩
  rw [← toAntisymmetrization_le_toAntisymmetrization_iff,
    toAntisymmetrization_ofAntisymmetrization]
  exact below

theorem isImage_antisymmetrization : IsImage W (Antisymmetrization W (· ≤ ·)) :=
  ⟨toAntisymmetrizationHom, upLift_toAntisymmetrization,
    fun q => ⟨ofAntisymmetrization (· ≤ ·) q, toAntisymmetrization_ofAntisymmetrization _ q⟩⟩

/-- A world and the chosen representative of its class are mutually accessible. -/
theorem le_ofAntisymmetrization (w : W) :
    w ≤ ofAntisymmetrization (· ≤ ·) (toAntisymmetrization (· ≤ ·) w) ∧
      ofAntisymmetrization (· ≤ ·) (toAntisymmetrization (· ≤ ·) w) ≤ w := by
  constructor <;>
    rw [← toAntisymmetrization_le_toAntisymmetrization_iff,
      toAntisymmetrization_ofAntisymmetrization]

/-- A preorder and its antisymmetrization validate the same formulas. -/
theorem valid_antisymmetrization_iff {φ : Formula Atom} :
    Valid (Antisymmetrization W (· ≤ ·)) φ ↔ Valid W φ := by
  refine ⟨fun valid M w => ?_, Valid.of_isImage isImage_antisymmetrization⟩
  let N : Model (Antisymmetrization W (· ≤ ·)) Atom :=
    modelOf (fun a => {x | M.Forces (ofAntisymmetrization (· ≤ ·) x) (.atom a)})
      fun a x y below forced =>
        M.forces_mono (.atom a) (ofAntisymmetrization_le_ofAntisymmetrization_iff.mpr below)
          forced
  have agree : AtomicAgreement M N toAntisymmetrizationHom := fun v a =>
    M.forces_iff_of_mutual (.atom a) (le_ofAntisymmetrization v).1 (le_ofAntisymmetrization v).2
  exact (forcingExact_of_atoms_uplift M N toAntisymmetrizationHom agree
    upLift_toAntisymmetrization w φ).mpr (valid N _)

/-- A formula valid on every finite bounded poset is valid on every finite preorder with a
greatest and a least world. -/
theorem valid_of_mem_boundedLogic {Atom : Type a} {φ : Formula Atom}
    (bounded : φ ∈ boundedLogic Atom) (W : Type) [Preorder W] [OrderTop W] [OrderBot W]
    [Finite W] : Valid W φ := by
  letI : BoundedOrder (Antisymmetrization W (· ≤ ·)) :=
    { top := toAntisymmetrization (· ≤ ·) ⊤
      le_top := fun x => by
        rw [← toAntisymmetrization_ofAntisymmetrization (· ≤ ·) x]
        exact toAntisymmetrization_le_toAntisymmetrization_iff.mpr le_top
      bot := toAntisymmetrization (· ≤ ·) ⊥
      bot_le := fun x => by
        rw [← toAntisymmetrization_ofAntisymmetrization (· ≤ ·) x]
        exact toAntisymmetrization_le_toAntisymmetrization_iff.mpr bot_le }
  haveI : Finite (Antisymmetrization W (· ≤ ·)) :=
    Finite.of_surjective _ (fun q => ⟨ofAntisymmetrization (· ≤ ·) q,
      toAntisymmetrization_ofAntisymmetrization _ q⟩ :
        Function.Surjective (toAntisymmetrization (α := W) (· ≤ ·)))
  exact valid_antisymmetrization_iff.mp (bounded _)

end Minerva.Experiments.CutLogic

/-- info: 'Minerva.Experiments.CutLogic.upLift_toAntisymmetrization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.upLift_toAntisymmetrization

/-- info: 'Minerva.Experiments.CutLogic.isImage_antisymmetrization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.isImage_antisymmetrization

/-- info: 'Minerva.Experiments.CutLogic.le_ofAntisymmetrization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.le_ofAntisymmetrization

/-- info: 'Minerva.Experiments.CutLogic.valid_antisymmetrization_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.valid_antisymmetrization_iff

/-- info: 'Minerva.Experiments.CutLogic.valid_of_mem_boundedLogic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.valid_of_mem_boundedLogic
