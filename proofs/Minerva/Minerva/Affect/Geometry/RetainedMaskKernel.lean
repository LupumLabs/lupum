import Minerva.Affect.Geometry.RetainedPartition

/-! Exact mask equality and faithfulness after pure context restriction. -/

namespace Minerva.Affect.Geometry.RetainedPartition

open CategoryTheory MinervaOrder.FutureEvidence
open Contextual

universe u
variable {C : Type u} [Category.{u} C] {Γ Δ : C ⥤ Type u} {n : ℕ}

/-- Operators distinguish exactly the tags realized by actual nonbottom carrier values. -/
theorem mask_cut_eq_iff (o : Readout Γ n) (X : Algebra Γ.Elements)
    (left right : Fin n → Bool) :
    (phase o left).cutHom X = (phase o right).cutHom X ↔
      ∀ label : Fin n,
        (∃ c : Γ.Elements, ∃ x : X.A.obj c,
          tag o c = label ∧ x ≠ Algebra.bottom X c) → left label = right label := by
  constructor
  · intro equal label realized
    obtain ⟨c, x, atLabel, nonbottom⟩ := realized
    have same := congrArg (fun h : X ⟶ X => h.f.app c x) equal
    rw [mask_cut, mask_cut, atLabel] at same
    cases hl : left label <;> cases hr : right label <;> simp_all
  · intro same
    apply Monad.Algebra.Hom.ext
    ext c x
    change ((phase o left).cutHom X).f.app c x = ((phase o right).cutHom X).f.app c x
    rw [mask_cut, mask_cut]
    by_cases bottom : x = Algebra.bottom X c
    · rw [bottom]
      cases left (tag o c) <;> cases right (tag o c) <;> rfl
    · rw [same (tag o c) ⟨c, x, rfl, bottom⟩]

/-- Restricted operators are faithful exactly when the context image realizes every tag nontrivially. -/
theorem mask_operator_injective_substitute_iff (σ : Δ ⟶ Γ) (o : Readout Γ n)
    (X : Algebra Γ.Elements) :
    Function.Injective (fun keep : Fin n → Bool =>
      (phase (substitute σ o) keep).cutHom ((Algebra.reindex σ).obj X)) ↔
    ∀ label : Fin n, ∃ c : Δ.Elements, ∃ x : X.A.obj ((CategoryOfElements.map σ).obj c),
      tag o ((CategoryOfElements.map σ).obj c) = label ∧
        x ≠ Algebra.bottom X ((CategoryOfElements.map σ).obj c) := by
  have bottom_eq (c : Δ.Elements) :
      Algebra.bottom ((Algebra.reindex σ).obj X) c =
        Algebra.bottom X ((CategoryOfElements.map σ).obj c) := by
    have same := reindex_cut σ (Tope.bot Γ.Elements) X c
      (Algebra.bottom X ((CategoryOfElements.map σ).obj c))
    rw [reindex_bot, Tope.cutHom_bot, Tope.cutHom_bot] at same
    exact same
  rw [mask_operator_injective_iff]
  constructor
  · intro realized label
    obtain ⟨c, x, atLabel, nonbottom⟩ := realized label
    refine ⟨c, x, atLabel, ?_⟩
    intro zero
    apply nonbottom
    rw [bottom_eq c]
    exact zero
  · intro realized label
    obtain ⟨c, x, atLabel, nonbottom⟩ := realized label
    refine ⟨c, x, atLabel, ?_⟩
    rw [bottom_eq c]
    exact nonbottom

end Minerva.Affect.Geometry.RetainedPartition

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.mask_cut_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.mask_cut_eq_iff

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.mask_operator_injective_substitute_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.mask_operator_injective_substitute_iff
