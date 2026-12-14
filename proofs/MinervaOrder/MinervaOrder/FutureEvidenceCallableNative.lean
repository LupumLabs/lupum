import MinervaOrder.FutureEvidenceCallablePairs
import MinervaOrder.FutureEvidenceRefinement

/-!
# Native unary coefficients and their finite representations

The semantic index contains arbitrary native coefficient regions. Finite
callable records select indices without restricting the native input carrier.
-/

namespace MinervaOrder.FutureEvidence.Polynomial.Coefficients

open CategoryTheory Seeds Unrestricted.Callable

universe u

variable {Atom : Type u} {root target : Finset Atom}

abbrev NativeCallable (Atom : Type u) (root : Finset Atom) :=
  Refinement (unitDisplay Atom) root

namespace NativeCallable

noncomputable def apply (callable : NativeCallable Atom root)
    (input : Behavior (unitDisplay Atom) root) : Behavior (unitDisplay Atom) root :=
  callable.lower.union (nativeMeet callable.upper input)

theorem mem_apply (callable : NativeCallable Atom root)
    (input : Behavior (unitDisplay Atom) root) (f : root ⟶ target) :
    PUnit.unit ∈ (callable.apply input).app f ↔
      PUnit.unit ∈ callable.lower.app f ∨
        PUnit.unit ∈ callable.upper.app f ∧ PUnit.unit ∈ input.app f := by
  classical
  simp only [apply, Behavior.union, nativeMeet, Finset.mem_union, Finset.mem_inter]

theorem apply_empty (callable : NativeCallable Atom root) :
    callable.apply Behavior.empty = callable.lower := by
  classical
  apply Behavior.ext
  intro endpoint f
  simp [apply, Behavior.union, nativeMeet, Behavior.empty]

theorem apply_full (callable : NativeCallable Atom root) :
    callable.apply (Behavior.pure PUnit.unit) = callable.upper := by
  classical
  apply Behavior.ext
  intro endpoint f
  ext b
  have unique : b = PUnit.unit := Subsingleton.elim _ _
  subst b
  rw [mem_apply]
  simp only [Behavior.pure, unitDisplay, Finset.mem_singleton, and_true]
  exact or_iff_right_of_imp (fun member => callable.included endpoint f member)

theorem apply_injective : Function.Injective (apply (Atom := Atom) (root := root)) := by
  intro left right same
  apply Refinement.ext
  · simpa only [apply_empty] using congrFun same Behavior.empty
  · simpa only [apply_full] using congrFun same (Behavior.pure PUnit.unit)

theorem apply_restrict (callable : NativeCallable Atom root)
    (input : Behavior (unitDisplay Atom) root) (f : root ⟶ target) :
    (callable.apply input).restrict f = apply (callable.restrict f) (input.restrict f) := rfl

abbrev diagram (Atom : Type u) : Finset Atom ⥤ Type u :=
  Refinement.diagram (unitDisplay Atom)

theorem restrict_id (callable : NativeCallable Atom root) : callable.restrict (𝟙 root) = callable :=
  ConcreteCategory.congr_hom ((diagram Atom).map_id root) callable

theorem restrict_comp (callable : NativeCallable Atom root) (f : root ⟶ target)
    {endpoint : Finset Atom} (g : target ⟶ endpoint) :
    (callable.restrict f).restrict g = callable.restrict (f ≫ g) :=
  (ConcreteCategory.congr_hom ((diagram Atom).map_comp f g) callable).symm

end NativeCallable

variable [DecidableEq Atom] {static fresh : Nat}

namespace CallablePair

noncomputable def native (pair : CallablePair static fresh)
    (layout : Layout Atom static fresh root) : NativeCallable Atom root where
  lower := pair.lower.native layout
  upper := pair.upper.native layout
  included := by
    intro endpoint f b member
    have unique : b = PUnit.unit := Subsingleton.elim _ _
    subst b
    rw [show f = homOfLE (leOfHom f) from Subsingleton.elim _ _,
      Formula.mem_native] at member ⊢
    exact Bool.le_iff_imp.mp (pair.normalized _ _) member

theorem native_eq_iff (left right : CallablePair static fresh)
    (layout : Layout Atom static fresh root) :
    left.native layout = right.native layout ↔
      left.lower.Equivalent right.lower ∧ left.upper.Equivalent right.upper := by
  constructor
  · intro same
    exact ⟨(Formula.native_eq_iff _ _ layout).mp (congrArg Refinement.lower same),
      (Formula.native_eq_iff _ _ layout).mp (congrArg Refinement.upper same)⟩
  · rintro ⟨lower, upper⟩
    exact Refinement.ext ((Formula.native_eq_iff _ _ layout).mpr lower)
      ((Formula.native_eq_iff _ _ layout).mpr upper)

theorem native_apply (pair : CallablePair static fresh)
    (layout : Layout Atom static fresh root) (f : root ⟶ target)
    (input : Behavior (unitDisplay Atom) target) :
    NativeCallable.apply ((pair.native layout).restrict f) input =
      ((pair.value layout).restrict f).apply (fun _ => input) := by
  classical
  apply Behavior.ext
  intro endpoint g
  ext b
  have unique : b = PUnit.unit := Subsingleton.elim _ _
  subst b
  rw [NativeCallable.mem_apply]
  change (PUnit.unit ∈ (pair.lower.native layout).app (f ≫ g) ∨
    PUnit.unit ∈ (pair.upper.native layout).app (f ≫ g) ∧ PUnit.unit ∈ input.app g) ↔
      PUnit.unit ∈ ((pair.value layout).val target f (fun _ => input)).app g
  rw [pair.mem_value layout f (fun _ => input) g]
  rw [show f ≫ g = homOfLE (leOfHom (f ≫ g)) from Subsingleton.elim _ _,
    Formula.mem_native, Formula.mem_native]
  simp only [observe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]

theorem native_restrict_eq_iff (left right : CallablePair static fresh)
    (layout : Layout Atom static fresh root) (f : root ⟶ target) :
    (left.native layout).restrict f = (right.native layout).restrict f ↔
      (left.value layout).restrict f = (right.value layout).restrict f := by
  constructor
  · intro same
    apply Subtype.ext
    funext endpoint g input
    have coefficients := congrArg (fun pair : NativeCallable Atom target => pair.restrict g) same
    have values := congrArg (fun pair : NativeCallable Atom endpoint => pair.apply (input 0)) coefficients
    change NativeCallable.apply ((left.native layout).restrict (f ≫ g)) (input 0) =
      NativeCallable.apply ((right.native layout).restrict (f ≫ g)) (input 0) at values
    rw [native_apply left layout (f ≫ g), native_apply right layout (f ≫ g)] at values
    have inputs : (fun _ : Fin 1 => input 0) = input := by
      funext i
      rw [Subsingleton.elim i 0]
    simpa only [Value.apply, Value.restrict, Meaning.restrict, inputs, Category.comp_id] using values
  · intro same
    apply NativeCallable.apply_injective (Atom := Atom)
    funext input
    rw [native_apply left layout f input, native_apply right layout f input, same]

end CallablePair
end MinervaOrder.FutureEvidence.Polynomial.Coefficients

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.apply

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.mem_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.mem_apply

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.apply_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.apply_empty

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.apply_full' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.apply_full

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.apply_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.apply_injective

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.apply_restrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.apply_restrict

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.diagram' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.diagram

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.restrict_id' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.restrict_id

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.restrict_comp' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.restrict_comp

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.native

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.native_eq_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.native_eq_iff

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.native_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.native_apply

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.native_restrict_eq_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.native_restrict_eq_iff
