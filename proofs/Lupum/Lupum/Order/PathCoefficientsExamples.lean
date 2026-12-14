import Lupum.Order.PathCoefficients
import Mathlib.LinearAlgebra.Prod

namespace Lupum.Order.PathCoefficients.Controls

open Quiver

private instance : Quiver Unit where
  Hom _ _ := Bool

private def parallelTransport : ∀ {x y : Unit}, (x ⟶ y) → ℤ →ₗ[ℤ] ℤ :=
  fun _ => LinearMap.id

/-- Equal coefficient maps do not identify distinct generator occurrences. -/
theorem parallel_occurrences_control :
    (Hom.toPath (V := Unit) (a := ()) (b := ()) false) ≠ (Hom.toPath (V := Unit) (a := ()) (b := ()) true) ∧
    transport (E := fun _ : Unit => ℤ) parallelTransport (Hom.toPath (V := Unit) (a := ()) (b := ()) false) =
      transport (E := fun _ : Unit => ℤ) parallelTransport (Hom.toPath (V := Unit) (a := ()) (b := ()) true) := by
  constructor
  · intro h
    have impossible : (false : Bool) = true :=
      eq_of_heq (Path.hom_heq_of_cons_eq_cons h)
    cases impossible
  · simp only [transport_generator, parallelTransport]

private inductive Point where
  | point

private instance : Quiver Point where
  Hom _ _ := PEmpty

private def axis : ℤ →ₗ[ℤ] ℤ × ℤ :=
  (LinearMap.id : ℤ →ₗ[ℤ] ℤ).prod 0

private def projection : ℤ × ℤ →ₗ[ℤ] ℤ × ℤ :=
  axis.comp (LinearMap.fst ℤ ℤ ℤ)

private def erasedAssignment : WordAssignment Unit Point where
  obj _ := .point
  generator _ := .nil

private def projectedTransport : ∀ {x y : Unit}, (x ⟶ y) →
    (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) := fun _ => projection

private def emptyTransport : ∀ {x y : Point}, (x ⟶ y) → ℤ →ₗ[ℤ] ℤ :=
  fun e => PEmpty.elim e

private theorem erased_square {x y : Unit} (e : x ⟶ y) :
    (projectedTransport e).comp axis =
      axis.comp (transport (E := fun _ : Point => ℤ) emptyTransport
        (erasedAssignment.generator e)) := by
  apply LinearMap.ext
  intro n
  rfl

/-- Erasure is compatible with a nonzero comparison into a fixed subspace. -/
theorem erasure_control :
    (Hom.toPath (V := Unit) (a := ()) (b := ()) false).length = 1 ∧
    erasedAssignment.generator (x := ()) (y := ()) false = .nil ∧
    projection ((0, 1) : ℤ × ℤ) = projection ((0, 0) : ℤ × ℤ) ∧
    (differential (E := fun _ : Unit => ℤ × ℤ) projectedTransport).comp
      (pullZero (H := fun _ : Point => ℤ) erasedAssignment (fun _ => axis)) =
      (pullOne (H := fun _ : Point => ℤ) erasedAssignment emptyTransport (fun _ => axis)).comp
        (differential emptyTransport) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  exact pull_cochain erasedAssignment projectedTransport emptyTransport (fun _ => axis) erased_square

theorem erased_edge_pullback_zero (b : EdgeCochain (fun _ : Point => ℤ)) :
    pullOne (E := fun _ : Unit => ℤ × ℤ) erasedAssignment emptyTransport
      (fun _ => axis) b () () (false : (() : Unit) ⟶ ()) = 0 :=
  pullOne_erased erasedAssignment emptyTransport (fun _ => axis) _ rfl b

private inductive CollapseArrow : Bool → Bool → Type where
  | collapse : CollapseArrow false true

private instance : Quiver Bool where
  Hom := CollapseArrow

private abbrev varyingFiber : Bool → Type
  | false => ℤ × ℤ
  | true => ℤ

@[reducible] private instance : ∀ x, AddCommGroup (varyingFiber x)
  | false => inferInstanceAs (AddCommGroup (ℤ × ℤ))
  | true => inferInstanceAs (AddCommGroup ℤ)

@[reducible] private instance : ∀ x, Module ℤ (varyingFiber x)
  | false => inferInstanceAs (Module ℤ (ℤ × ℤ))
  | true => inferInstanceAs (Module ℤ ℤ)

private def varyingTransport : ∀ {x y : Bool}, (x ⟶ y) →
    varyingFiber x →ₗ[ℤ] varyingFiber y
  | _, _, .collapse => LinearMap.fst ℤ ℤ ℤ

private def collapseAssignment : WordAssignment Bool Unit where
  obj _ := ()
  generator _ := (Hom.toPath (V := Unit) (a := ()) (b := ()) false)

private def constantPairTransport : ∀ {x y : Unit}, (x ⟶ y) →
    (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) := fun _ => LinearMap.id

private def collapseComparison : ∀ x, (ℤ × ℤ) →ₗ[ℤ] varyingFiber x
  | false => LinearMap.id
  | true => LinearMap.fst ℤ ℤ ℤ

private theorem collapse_square {x y : Bool} (e : x ⟶ y) :
    (varyingTransport e).comp (collapseComparison x) =
      (collapseComparison y).comp
        (transport (E := fun _ : Unit => ℤ × ℤ) constantPairTransport
          (collapseAssignment.generator e)) := by
  cases e
  apply LinearMap.ext
  intro v
  rfl

/-- The fibers change type and the admitted comparison forgets a coordinate. -/
theorem varying_fibre_singular_comparison_control :
    transport varyingTransport (Hom.toPath (V := Bool) CollapseArrow.collapse) ((3, 7) : ℤ × ℤ) = 3 ∧
    ¬ Function.Injective (collapseComparison true) ∧
    (differential varyingTransport).comp
      (pullZero (H := fun _ : Unit => ℤ × ℤ) collapseAssignment collapseComparison) =
      (pullOne (H := fun _ : Unit => ℤ × ℤ) collapseAssignment constantPairTransport
        collapseComparison).comp (differential constantPairTransport) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro injective
    have equal : ((0, 1) : ℤ × ℤ) = (0, 0) := injective rfl
    have impossible : (1 : ℤ) = 0 := congrArg Prod.snd equal
    cases impossible
  · exact pull_cochain collapseAssignment varyingTransport constantPairTransport
      collapseComparison collapse_square

/-- A structural identity with a failed square fails the cochain equation. -/
theorem failed_square_control :
    (differential (E := fun _ : Unit => ℤ) (fun _ => (0 : ℤ →ₗ[ℤ] ℤ))).comp
      (pullZero (WordAssignment.identity Unit) (fun _ => (LinearMap.id : ℤ →ₗ[ℤ] ℤ))) ≠
      (pullOne (WordAssignment.identity Unit) parallelTransport
        (fun _ => (LinearMap.id : ℤ →ₗ[ℤ] ℤ))).comp (differential parallelTransport) := by
  intro h
  have atSection := LinearMap.congr_fun h (fun _ => (1 : ℤ))
  have atEdge := congrArg (fun b => b () () (false : (() : Unit) ⟶ ())) atSection
  have impossible : (1 : ℤ) = 0 := atEdge
  cases impossible

end Lupum.Order.PathCoefficients.Controls

/-- info: 'Lupum.Order.PathCoefficients.Controls.parallel_occurrences_control' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.PathCoefficients.Controls.parallel_occurrences_control

/-- info: 'Lupum.Order.PathCoefficients.Controls.erasure_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.PathCoefficients.Controls.erasure_control

/-- info: 'Lupum.Order.PathCoefficients.Controls.erased_edge_pullback_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.PathCoefficients.Controls.erased_edge_pullback_zero

/-- info: 'Lupum.Order.PathCoefficients.Controls.varying_fibre_singular_comparison_control' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.PathCoefficients.Controls.varying_fibre_singular_comparison_control

/-- info: 'Lupum.Order.PathCoefficients.Controls.failed_square_control' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.PathCoefficients.Controls.failed_square_control
