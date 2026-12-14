import Minerva.Affect.Geometry.RetainedPartition
import MinervaOrder.FutureEvidenceProducts

/-! Canonical retained partitions preserve world transport and the full algebra action. -/

namespace Minerva.Affect.Geometry.RetainedPartition

open CategoryTheory MinervaOrder.FutureEvidence
open Contextual

universe u
variable {C : Type u} [Category.{u} C] {Γ Δ : C ⥤ Type u} {n : ℕ}

/-- The existing product of the existing tag-fixed full subalgebras. -/
noncomputable def partsAlgebra (o : Readout Γ n) (X : Algebra Γ.Elements) :
    Algebra Γ.Elements :=
  Algebra.product (fun label : ULift.{u} (Fin n) => ((cell o label.down).determined X).algebra)

/-- Each full cut factors through its fixed subalgebra, then the canonical product lift. -/
noncomputable def splitHom (o : Readout Γ n) (X : Algebra Γ.Elements) :
    X ⟶ partsAlgebra o X :=
  Algebra.productLift (fun label =>
    ((cell o label.down).determined X).lift ((cell o label.down).cutHom X)
      ((cell o label.down).cutHom_determined X))

/-- The existing pointwise reconstruction with its product index lifted only for universes. -/
noncomputable def partsEquiv (o : Readout Γ n) (X : Algebra Γ.Elements) (c : Γ.Elements) :
    X.A.obj c ≃ (partsAlgebra o X).A.obj c where
  toFun := (splitHom o X).f.app c
  invFun parts := (partitionEquiv o X c).symm (fun label => parts ⟨label⟩)
  left_inv x := by
    change (partitionEquiv o X c).symm ((partitionEquiv o X c) x) = x
    exact (partitionEquiv o X c).symm_apply_apply x
  right_inv parts := by
    funext label
    cases label with
    | up label =>
      exact congrFun ((partitionEquiv o X c).apply_symm_apply (fun k => parts ⟨k⟩)) label

/-- A natural full algebra isomorphism; inverse action preservation follows from the full split map. -/
noncomputable def partitionAlgebraIso (o : Readout Γ n) (X : Algebra Γ.Elements) :
    X ≅ partsAlgebra o X :=
  Monad.Algebra.isoMk
    (NatIso.ofComponents (fun c => Equiv.toIso (partsEquiv o X c))
      (fun f => (splitHom o X).f.naturality f))
    (splitHom o X).h

theorem partitionAlgebraIso_split (o : Readout Γ n) (X : Algebra Γ.Elements) :
    (partitionAlgebraIso o X).hom = splitHom o X := rfl

theorem partitionAlgebraIso_reconstruct (o : Readout Γ n) (X : Algebra Γ.Elements)
    (c : Γ.Elements) (parts : (partsAlgebra o X).A.obj c) :
    (partitionAlgebraIso o X).inv.f.app c parts = (parts ⟨tag o c⟩).1 := rfl

/-- Transporting every fixed part and then reconstructing equals transporting the full value. -/
theorem reconstruct_map (o : Readout Γ n) (X : Algebra Γ.Elements)
    {c d : Γ.Elements} (f : c ⟶ d) (parts : (partsAlgebra o X).A.obj c) :
    (partitionAlgebraIso o X).inv.f.app d ((partsAlgebra o X).A.map f parts) =
      X.A.map f ((partitionAlgebraIso o X).inv.f.app c parts) :=
  (partitionAlgebraIso o X).inv.f.naturality_apply f parts

/-- Reconstruction preserves the full future-profile action, not merely pointwise joins. -/
theorem reconstruct_action (o : Readout Γ n) (X : Algebra Γ.Elements)
    (c : Γ.Elements) (R : Behavior (partsAlgebra o X).A c) :
    (partitionAlgebraIso o X).inv.f.app c ((partsAlgebra o X).a.app c R) =
      X.a.app c (R.map (partitionAlgebraIso o X).inv.f) :=
  Algebra.hom_action (partitionAlgebraIso o X).inv c R

/-- Pure context substitution preserves each entire cell cut. -/
theorem cell_cut_substitute (σ : Δ ⟶ Γ) (o : Readout Γ n) (label : Fin n)
    (X : Algebra Γ.Elements) (c : Δ.Elements)
    (x : X.A.obj ((CategoryOfElements.map σ).obj c)) :
    ((cell (substitute σ o) label).cutHom ((Algebra.reindex σ).obj X)).f.app c x =
      ((cell o label).cutHom X).f.app ((CategoryOfElements.map σ).obj c) x :=
  PersistentObservation.cut_substitute σ (mask o (fun k => decide (k = label))) true X c x

/-- A reindexed fixed subalgebra maps into exactly the substituted cell. -/
noncomputable def cellSubstituteHom (σ : Δ ⟶ Γ) (o : Readout Γ n) (label : Fin n)
    (X : Algebra Γ.Elements) :
    (Algebra.reindex σ).obj ((cell o label).determined X).algebra ⟶
      ((cell (substitute σ o) label).determined ((Algebra.reindex σ).obj X)).algebra :=
  ((cell (substitute σ o) label).determined ((Algebra.reindex σ).obj X)).lift
    ((Algebra.reindex σ).map ((cell o label).determined X).incl) (by
      intro c x
      change ((cell (substitute σ o) label).cutHom ((Algebra.reindex σ).obj X)).f.app c x.1 = x.1
      rw [cell_cut_substitute]
      exact x.2)

/-- Cell transport is an exact carrier equivalence; its maps retain the underlying full value. -/
noncomputable def cellSubstituteEquiv (σ : Δ ⟶ Γ) (o : Readout Γ n) (label : Fin n)
    (X : Algebra Γ.Elements) (c : Δ.Elements) :
    ((Algebra.reindex σ).obj ((cell o label).determined X).algebra).A.obj c ≃
      (((cell (substitute σ o) label).determined ((Algebra.reindex σ).obj X)).algebra).A.obj c where
  toFun := (cellSubstituteHom σ o label X).f.app c
  invFun x := ⟨x.1, by
    change ((cell o label).cutHom X).f.app ((CategoryOfElements.map σ).obj c) x.1 = x.1
    rw [← cell_cut_substitute σ o label X c]
    exact x.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

/-- Pure context substitution commutes with the cell's full subalgebra, including its action. -/
noncomputable def cellSubstituteIso (σ : Δ ⟶ Γ) (o : Readout Γ n) (label : Fin n)
    (X : Algebra Γ.Elements) :
    (Algebra.reindex σ).obj ((cell o label).determined X).algebra ≅
      ((cell (substitute σ o) label).determined ((Algebra.reindex σ).obj X)).algebra :=
  Monad.Algebra.isoMk
    (NatIso.ofComponents (fun c => Equiv.toIso (cellSubstituteEquiv σ o label X c))
      (fun f => (cellSubstituteHom σ o label X).f.naturality f))
    (cellSubstituteHom σ o label X).h

/-- Canonical product maps transport all fixed parts across pure context substitution. -/
noncomputable def partsSubstituteHom (σ : Δ ⟶ Γ) (o : Readout Γ n) (X : Algebra Γ.Elements) :
    (Algebra.reindex σ).obj (partsAlgebra o X) ⟶
      partsAlgebra (substitute σ o) ((Algebra.reindex σ).obj X) :=
  Algebra.productLift (fun label =>
    (Algebra.reindex σ).map
      (Algebra.productProjection
        (fun k : ULift.{u} (Fin n) => ((cell o k.down).determined X).algebra) label) ≫
    (cellSubstituteIso σ o label.down X).hom)

noncomputable def partsSubstituteEquiv (σ : Δ ⟶ Γ) (o : Readout Γ n)
    (X : Algebra Γ.Elements) (c : Δ.Elements) :
    ((Algebra.reindex σ).obj (partsAlgebra o X)).A.obj c ≃
      (partsAlgebra (substitute σ o) ((Algebra.reindex σ).obj X)).A.obj c where
  toFun := (partsSubstituteHom σ o X).f.app c
  invFun parts label := (cellSubstituteEquiv σ o label.down X c).symm (parts label)
  left_inv parts := by
    funext label
    exact (cellSubstituteEquiv σ o label.down X c).symm_apply_apply (parts label)
  right_inv parts := by
    funext label
    exact (cellSubstituteEquiv σ o label.down X c).apply_symm_apply (parts label)

/-- All fixed-part transport is an isomorphism of the existing full algebras. -/
noncomputable def partsSubstituteIso (σ : Δ ⟶ Γ) (o : Readout Γ n) (X : Algebra Γ.Elements) :
    (Algebra.reindex σ).obj (partsAlgebra o X) ≅
      partsAlgebra (substitute σ o) ((Algebra.reindex σ).obj X) :=
  Monad.Algebra.isoMk
    (NatIso.ofComponents (fun c => Equiv.toIso (partsSubstituteEquiv σ o X c))
      (fun f => (partsSubstituteHom σ o X).f.naturality f))
    (partsSubstituteHom σ o X).h

/-- Splitting after substitution is splitting before substitution followed by exact fixed-part transport. -/
theorem split_substitute (σ : Δ ⟶ Γ) (o : Readout Γ n) (X : Algebra Γ.Elements) :
    (Algebra.reindex σ).map (splitHom o X) ≫ (partsSubstituteIso σ o X).hom =
      splitHom (substitute σ o) ((Algebra.reindex σ).obj X) := by
  apply Monad.Algebra.Hom.ext
  ext c x
  funext label
  apply Subtype.ext
  exact (cell_cut_substitute σ o label.down X c x).symm

/-- Reconstruction commutes with pure substitution as an equality of full algebra maps. -/
theorem reconstruct_substitute (σ : Δ ⟶ Γ) (o : Readout Γ n) (X : Algebra Γ.Elements) :
    (partsSubstituteIso σ o X).hom ≫
      (partitionAlgebraIso (substitute σ o) ((Algebra.reindex σ).obj X)).inv =
    (Algebra.reindex σ).map (partitionAlgebraIso o X).inv := by
  apply Monad.Algebra.Hom.ext
  ext c parts
  rfl

end Minerva.Affect.Geometry.RetainedPartition

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.partsAlgebra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.partsAlgebra

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.splitHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.splitHom

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.partsEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.partsEquiv

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.partitionAlgebraIso' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.partitionAlgebraIso

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.partitionAlgebraIso_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.partitionAlgebraIso_split

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.partitionAlgebraIso_reconstruct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.partitionAlgebraIso_reconstruct

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.reconstruct_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.reconstruct_map

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.reconstruct_action' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.reconstruct_action

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.cell_cut_substitute' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.cell_cut_substitute

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.cellSubstituteHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.cellSubstituteHom

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.cellSubstituteEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.cellSubstituteEquiv

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.cellSubstituteIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.cellSubstituteIso

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.partsSubstituteHom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.partsSubstituteHom

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.partsSubstituteEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.partsSubstituteEquiv

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.partsSubstituteIso' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.partsSubstituteIso

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.split_substitute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.split_substitute

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.reconstruct_substitute' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.reconstruct_substitute
