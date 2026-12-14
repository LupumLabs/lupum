import MinervaOrder.FutureEvidenceBeckChevalley
import MinervaOrder.FutureEvidenceTable

namespace MinervaOrder.FutureEvidence

open CategoryTheory CategoryTheory.Limits RestrictedEvidence

universe u

variable {C : Type u} [Category.{u} C] {P Q D E : C ⥤ Type u}
  {p : P ⟶ E} {q : Q ⟶ D} {σ : D ⟶ E} {τ : Q ⟶ P}

def CurrentArgument.map (commutes : q ≫ σ = τ ≫ p) {c : D.Elements}
    (x : CurrentArgument q c) : CurrentArgument p ((CategoryOfElements.map σ).obj c) :=
  ⟨τ.app c.1 x.val, by
    have atX := congrArg (fun α => α.app c.1 x.val) commutes
    change σ.app c.1 (q.app c.1 x.val) = p.app c.1 (τ.app c.1 x.val) at atX
    exact atX.symm.trans (congrArg (σ.app c.1) x.property)⟩

theorem CurrentArgument.map_bijective (square : IsPullback q τ σ p) (c : D.Elements) :
    Function.Bijective (CurrentArgument.map (c := c) square.w) := by
  have pointwise := square.map ((evaluation C (Type u)).obj c.1)
  constructor
  · intro x y same
    apply Subtype.ext
    apply Types.ext_of_isPullback pointwise
    · exact x.property.trans y.property.symm
    · exact congrArg Subtype.val same
  · intro y
    obtain ⟨x, atBase, mapped⟩ := Types.exists_of_isPullback pointwise c.2 y.val y.property.symm
    exact ⟨⟨x, atBase⟩, Subtype.ext mapped⟩

noncomputable def CurrentArgument.pullbackEquiv (square : IsPullback q τ σ p) (c : D.Elements) :
    CurrentArgument q c ≃ CurrentArgument p ((CategoryOfElements.map σ).obj c) :=
  Equiv.ofBijective (CurrentArgument.map square.w) (CurrentArgument.map_bijective square c)

/-- Substitution preserves exact finite indexing; this inverse remains semantic proof data. -/
noncomputable def CurrentArgument.pullbackIndices (square : IsPullback q τ σ p)
    (c : D.Elements) {n : Nat}
    (indices : Fin n ≃ CurrentArgument p ((CategoryOfElements.map σ).obj c)) :
    Fin n ≃ CurrentArgument q c :=
  indices.trans (CurrentArgument.pullbackEquiv square c).symm

theorem CurrentArgument.pullbackIndices_map (square : IsPullback q τ σ p)
    (c : D.Elements) {n : Nat}
    (indices : Fin n ≃ CurrentArgument p ((CategoryOfElements.map σ).obj c)) (i : Fin n) :
    (CurrentArgument.pullbackIndices square c indices i).map square.w = indices i :=
  (CurrentArgument.pullbackEquiv square c).apply_symm_apply (indices i)

/-- Ordinary pullback substitution acts on the exact dependent entries. -/
theorem Algebra.dependentTableEquiv_substitution (square : IsPullback q τ σ p)
    (stableP : Cartesian p) (stableQ : Cartesian q) (B : P.Elements ⥤ Type u)
    (c : D.Elements)
    (f : ((valueDependentProduct p).obj B).obj ((CategoryOfElements.map σ).obj c))
    (x : CurrentArgument q c) :
    dependentTableEquiv stableQ (CategoryOfElements.map τ ⋙ B) c
        (valuePullbackEquiv square B c f) x =
      dependentTableEquiv stableP B ((CategoryOfElements.map σ).obj c) f (x.map square.w) := by
  change (dependentFamilyEquiv q _ c (valuePullbackEquiv square B c f)).app x.arrow = _
  rw [valuePullbackEquiv_family]
  congr 1

end MinervaOrder.FutureEvidence

/-- info: 'MinervaOrder.FutureEvidence.CurrentArgument.map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentArgument.map

/-- info: 'MinervaOrder.FutureEvidence.Algebra.dependentTableEquiv_substitution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.dependentTableEquiv_substitution

/-- info: 'MinervaOrder.FutureEvidence.CurrentArgument.map_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentArgument.map_bijective

/-- info: 'MinervaOrder.FutureEvidence.CurrentArgument.pullbackEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentArgument.pullbackEquiv

/-- info: 'MinervaOrder.FutureEvidence.CurrentArgument.pullbackIndices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentArgument.pullbackIndices

/-- info: 'MinervaOrder.FutureEvidence.CurrentArgument.pullbackIndices_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentArgument.pullbackIndices_map
