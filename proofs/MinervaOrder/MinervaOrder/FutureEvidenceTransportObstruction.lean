import MinervaOrder.FutureEvidenceSafetyFinite
import Mathlib.CategoryTheory.Category.Preorder

/-!
# Native algebra transport through an empty intermediate generator

Coherent positive transports are data. A path through the zero free algebra
forces zero transport, which differs from the identity on an inhabited free
algebra. The equations use actual Eilenberg–Moore morphisms and full actions.
-/

namespace MinervaOrder.FutureEvidence.Algebra

open CategoryTheory

universe u

variable {C : Type u} [Category.{u} C]

noncomputable def bottom (P : Algebra C) (c : C) : P.A.obj c :=
  P.a.app c Behavior.empty

theorem hom_bottom {P Q : Algebra C} (f : P ⟶ Q) (c : C) :
    f.f.app c (bottom P c) = bottom Q c := by
  rw [bottom, hom_action]
  rfl

theorem factor_through_subsingleton {P Z Q : Algebra C}
    (f : P ⟶ Z) (g : Z ⟶ Q) (c : C) [Subsingleton (Z.A.obj c)] (x : P.A.obj c) :
    (f ≫ g).f.app c x = bottom Q c := by
  change g.f.app c (f.f.app c x) = bottom Q c
  rw [Subsingleton.elim (f.f.app c x) (bottom Z c), hom_bottom]

theorem free_bottom (D : C ⥤ Type u) (c : C) :
    bottom (monad.free.obj D) c = Behavior.empty := rfl

theorem free_empty_subsingleton (D : C ⥤ Type u) (c : C)
    (empty : ∀ d, (c ⟶ d) → IsEmpty (D.obj d)) :
    Subsingleton ((monad.free.obj D).A.obj c) :=
  ⟨fun R S => (Safety.empty_tail_unique empty R).trans (Safety.empty_tail_unique empty S).symm⟩

theorem zero_path_ne_identity (D E : C ⥤ Type u) (c : C) (d : D.obj c)
    (empty : ∀ e, (c ⟶ e) → IsEmpty (E.obj e))
    (f : monad.free.obj D ⟶ monad.free.obj E)
    (g : monad.free.obj E ⟶ monad.free.obj D) : f ≫ g ≠ 𝟙 (monad.free.obj D) := by
  letI := free_empty_subsingleton E c empty
  intro same
  have forced := factor_through_subsingleton f g c (Behavior.pure d)
  rw [same] at forced
  exact Safety.empty_ne_pure d forced.symm

variable {W : Type u} [Preorder W]

/-- Certificate composition forces the result even when the direct map was supplied separately. -/
theorem transport_eq_bottom (P : W ⥤ Algebra C) {a b d : W} (h : a ≤ b) (k : b ≤ d)
    (c : C) [Subsingleton ((P.obj b).A.obj c)] (x : (P.obj a).A.obj c) :
    (P.map (homOfLE (h.trans k))).f.app c x = bottom (P.obj d) c := by
  have comp := P.map_comp (homOfLE h) (homOfLE k)
  change P.map (homOfLE (h.trans k)) = _ at comp
  rw [comp]
  exact factor_through_subsingleton _ _ c x

end MinervaOrder.FutureEvidence.Algebra

/-- info: 'MinervaOrder.FutureEvidence.Algebra.bottom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.bottom

/-- info: 'MinervaOrder.FutureEvidence.Algebra.hom_bottom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.hom_bottom

/-- info: 'MinervaOrder.FutureEvidence.Algebra.factor_through_subsingleton' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.factor_through_subsingleton

/-- info: 'MinervaOrder.FutureEvidence.Algebra.free_bottom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.free_bottom

/-- info: 'MinervaOrder.FutureEvidence.Algebra.free_empty_subsingleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.free_empty_subsingleton

/-- info: 'MinervaOrder.FutureEvidence.Algebra.zero_path_ne_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.zero_path_ne_identity

/-- info: 'MinervaOrder.FutureEvidence.Algebra.transport_eq_bottom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.transport_eq_bottom
