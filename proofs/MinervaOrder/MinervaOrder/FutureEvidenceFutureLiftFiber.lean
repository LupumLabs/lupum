import MinervaOrder.FutureEvidenceUniqueFutureLift

/-! Unique future lifts as inhabited singleton fibres of the outgoing-arrow map. -/

namespace MinervaOrder.FutureEvidence.WorldLift

open CategoryTheory

universe u

variable {C D : Type u} [Category.{u} C] [Category.{u} D] (J : D ⥤ C)

/-- A lift retains its target and arrow; equality is over the specified base arrow. -/
def LiftFiber (d : D) (a : Σ c : C, J.obj d ⟶ c) : Type u :=
  {b : Σ e : D, d ⟶ e // futureMap J d b = a}

theorem uniqueFutureLift_iff_unique_fibers : UniqueFutureLift J ↔
    ∀ d a, Nonempty (Unique (LiftFiber J d a)) := by
  constructor
  · intro lifts d a
    obtain ⟨b, hb⟩ := (lifts d).surjective a
    exact ⟨{
      default := ⟨b, hb⟩
      uniq := fun x => Subtype.ext ((lifts d).injective (x.property.trans hb.symm)) }⟩
  · intro fibers d
    constructor
    · intro b b' same
      obtain ⟨unique⟩ := fibers d (futureMap J d b)
      let left : LiftFiber J d (futureMap J d b) := ⟨b, rfl⟩
      let right : LiftFiber J d (futureMap J d b) := ⟨b', same.symm⟩
      exact congrArg Subtype.val ((unique.uniq left).trans (unique.uniq right).symm)
    · intro a
      obtain ⟨unique⟩ := fibers d a
      exact ⟨unique.default.val, unique.default.property⟩

end MinervaOrder.FutureEvidence.WorldLift

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.LiftFiber' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.LiftFiber

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.uniqueFutureLift_iff_unique_fibers' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.uniqueFutureLift_iff_unique_fibers
