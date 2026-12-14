import Minerva.Experiments.FutureEvidence.ProfileCofinalExtension
import Minerva.Experiments.FutureEvidence.FiniteProfileExtension

/-!
The finite-outgoing theorem is a downstream instance of selected cofinality.
The general criterion does not import this adapter or acquire its finiteness
premise. Existing finite principal and criterion definitions are unchanged.
-/

namespace Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionFinite

open CategoryTheory
open MinervaOrder.FutureEvidence
open ProfileExtension ProfileAdmissible ProfileCofinalExtension

universe u

variable {C : Type u} [Category.{u} C] [FiniteFutures C]

noncomputable def selection : Selection C where
  arrows c := (Set.toFinite (Set.univ : Set (Σ d : C, c ⟶ d))).toFinset

theorem mem_selection {c d : C} (f : c ⟶ d) :
    (⟨d, f⟩ : Σ d, c ⟶ d) ∈ (selection (C := C)).arrows c := by
  simp [selection]

/-- Selecting all actual outgoing arrows uses only identity continuations. -/
theorem cofinal {X : C ⥤ Type u} (J : Joins X) : Cofinal J (selection (C := C)) := by
  intro c d f
  refine ⟨⟨⟨⟨d, f⟩, mem_selection f⟩, 𝟙 d, Category.comp_id _, ?_⟩⟩
  intro a b below
  simpa only [X.map_id_apply] using below

theorem admissible {X : C ⥤ Type u} {c d : C} (f : c ⟶ d) (a : X.obj d) :
    Admissible f a :=
  occurrence_admissible (Behavior.principal f a) f
    ((Behavior.mem_principal f a f a).mpr ⟨𝟙 d, Category.comp_id _, X.map_id_apply d a⟩)

theorem principal_eq {X : C ⥤ Type u} {c d : C} (f : c ⟶ d) (a : X.obj d)
    (ha : Admissible f a) : principal f a ha = Behavior.principal f a := by
  apply Behavior.ext_mem
  intro e h y
  rw [mem_principal, Behavior.mem_principal]

noncomputable def ofFinite {τ : ThinAlgebra C} {J : Joins τ.A}
    (K : FiniteProfileExtension.Criterion τ J) :
    CofinalCriterion τ J (selection (C := C)) :=
  ofExtension K.extension J K.extension_joins selection (cofinal J)

theorem ofFinite_delta {τ : ThinAlgebra C} {J : Joins τ.A}
    (K : FiniteProfileExtension.Criterion τ J) {c : C}
    (e : Selected (selection (C := C)) c) (a : Atom τ.A e.1.2) :
    (ofFinite K).lifts.adjoints.delta e a = K.lifts.delta e.1.2 a.1 := by
  change K.lifts.evaluate (principal e.1.2 a.1 a.2) = _
  rw [principal_eq]
  exact K.lifts.evaluate_principal _ _

/-- Fixed-J uniqueness identifies the reconstructed actions, rather than merely
proving that each certificate happens to have some extension. -/
theorem extension_eq {τ : ThinAlgebra C} {J : Joins τ.A}
    (K : FiniteProfileExtension.Criterion τ J) : (ofFinite K).extension = K.extension :=
  reconstruct_ofExtension K.extension J K.extension_joins selection (cofinal J)

theorem fixedExtension_eq {τ : ThinAlgebra C} {J : Joins τ.A}
    (K : FiniteProfileExtension.Criterion τ J) :
    (ofFinite K).fixedExtension = K.fixedExtension :=
  Subtype.ext (extension_eq K)

noncomputable def toFinite {τ : ThinAlgebra C} {J : Joins τ.A}
    (K : CofinalCriterion τ J (selection (C := C))) :
    FiniteProfileExtension.Criterion τ J :=
  FiniteProfileExtension.ofExtension K.extension J K.extension_joins

noncomputable def finiteCriterionEquiv (τ : ThinAlgebra C) (J : Joins τ.A) :
    FiniteProfileExtension.Criterion τ J ≃ CofinalCriterion τ J (selection (C := C)) where
  toFun := ofFinite
  invFun := toFinite
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _

end Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionFinite

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionFinite.selection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionFinite.selection

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionFinite.mem_selection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionFinite.mem_selection

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionFinite.cofinal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionFinite.cofinal

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionFinite.admissible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionFinite.admissible

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionFinite.principal_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionFinite.principal_eq

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionFinite.ofFinite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionFinite.ofFinite

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionFinite.ofFinite_delta' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionFinite.ofFinite_delta

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionFinite.extension_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionFinite.extension_eq

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionFinite.fixedExtension_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionFinite.fixedExtension_eq

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionFinite.toFinite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionFinite.toFinite

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionFinite.finiteCriterionEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionFinite.finiteCriterionEquiv
