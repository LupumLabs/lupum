import MinervaOrder.FunctorToTypesIso
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

namespace MinervaOrder.FunctorToTypesUnit

open CategoryTheory CategoryTheory.Limits FunctorToTypesSlice RestrictedEvidence

universe u

variable {C : Type u} [Category.{u} C]

def unit : C ⥤ Type u := (Functor.const C).obj PUnit

@[implicit_reducible]
def unitHomUnique (A : C ⥤ Type u) : Unique (A ⟶ unit) where
  default := { app := fun _ => ↾fun _ => PUnit.unit, naturality := by intros; rfl }
  uniq _ := by ext; rfl

def unitIsTerminal : IsTerminal (unit : C ⥤ Type u) :=
  IsTerminal.ofUniqueHom (fun A => (unitHomUnique A).default) (fun A => (unitHomUnique A).uniq)

theorem unit_precomp {D : Type u} [Category.{u} D] (J : D ⥤ C) :
    J ⋙ unit = (unit : D ⥤ Type u) := rfl

variable (Γ : C ⥤ Type u)

/-- Inserting the unique unit value preserves the complete context. -/
def displayIso : Γ ≅ totalFunctor (unit : Γ.Elements ⥤ Type u) :=
  NatIso.ofComponents (fun _ => Equiv.toIso {
    toFun := fun γ => ⟨γ, PUnit.unit⟩
    invFun := fun x => x.1
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }) (by intros; rfl)

theorem displayIso_projection :
    (displayIso Γ).hom ≫ totalProjection (unit : Γ.Elements ⥤ Type u) = 𝟙 Γ := rfl

theorem displayIso_substitution {Δ : C ⥤ Type u} (θ : Δ ⟶ Γ) :
    θ ≫ (displayIso Γ).hom =
      (displayIso Δ).hom ≫ extensionMap θ (unit : Γ.Elements ⥤ Type u) := rfl

noncomputable def elimination (P Q : (totalFunctor (unit : Γ.Elements ⥤ Type u)).Elements ⥤ Type u) :
    (P ⟶ Q) ≃
      (reindex (displayIso Γ).hom P ⟶ reindex (displayIso Γ).hom Q) :=
  FunctorToTypesIso.homEquiv (displayIso Γ) P Q

theorem elimination_beta {P Q : (totalFunctor (unit : Γ.Elements ⥤ Type u)).Elements ⥤ Type u}
    (f : reindex (displayIso Γ).hom P ⟶ reindex (displayIso Γ).hom Q) :
    elimination Γ P Q ((elimination Γ P Q).symm f) = f :=
  (elimination Γ P Q).apply_symm_apply f

theorem elimination_eta {P Q : (totalFunctor (unit : Γ.Elements ⥤ Type u)).Elements ⥤ Type u}
    (f : P ⟶ Q) : (elimination Γ P Q).symm (elimination Γ P Q f) = f :=
  (elimination Γ P Q).symm_apply_apply f

theorem eliminate_substitution {Δ : C ⥤ Type u} (θ : Δ ⟶ Γ)
    {P Q : (totalFunctor (unit : Γ.Elements ⥤ Type u)).Elements ⥤ Type u}
    (f : reindex (displayIso Γ).hom P ⟶ reindex (displayIso Γ).hom Q) :
    let τ := extensionMap θ (unit : Γ.Elements ⥤ Type u)
    let comparison := FunctorToTypesIso.reindexSquareIso
      (displayIso Γ) (displayIso Δ) τ θ (displayIso_substitution Γ θ)
    (elementsPrecomp τ).map ((elimination Γ P Q).symm f) =
      (FunctorToTypesIso.homEquiv (displayIso Δ) (reindex τ P) (reindex τ Q)).symm
        (comparison.hom.app P ≫ (elementsPrecomp θ).map f ≫ comparison.inv.app Q) :=
  FunctorToTypesIso.eliminate_reindex (displayIso Γ) (displayIso Δ)
    (extensionMap θ (unit : Γ.Elements ⥤ Type u)) θ (displayIso_substitution Γ θ) f

def contextFamily : (unit : C ⥤ Type u).Elements ⥤ Type u :=
  CategoryOfElements.π unit ⋙ Γ

/-- Every context is a display over the terminal context, without a finite-telescope premise. -/
def democracyIso : totalFunctor (contextFamily Γ) ≅ Γ :=
  NatIso.ofComponents (fun _ => Equiv.toIso {
    toFun := fun x => x.2
    invFun := fun γ => ⟨PUnit.unit, γ⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }) (by intros; rfl)

theorem democracyIso_natural {Δ : C ⥤ Type u} (θ : Γ ⟶ Δ) :
    totalNatTrans (Functor.whiskerLeft (CategoryOfElements.π unit) θ) ≫ (democracyIso Δ).hom =
      (democracyIso Γ).hom ≫ θ := rfl

def democracyEquivalence : ((unit : C ⥤ Type u).Elements ⥤ Type u) ≌ (C ⥤ Type u) :=
  (equivalence unit).symm.trans (Over.equivalenceOfIsTerminal unitIsTerminal)

end MinervaOrder.FunctorToTypesUnit

/-- info: 'MinervaOrder.FunctorToTypesUnit.unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesUnit.unit

/-- info: 'MinervaOrder.FunctorToTypesUnit.unitHomUnique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesUnit.unitHomUnique

/-- info: 'MinervaOrder.FunctorToTypesUnit.unitIsTerminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesUnit.unitIsTerminal

/-- info: 'MinervaOrder.FunctorToTypesUnit.unit_precomp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesUnit.unit_precomp

/-- info: 'MinervaOrder.FunctorToTypesUnit.displayIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesUnit.displayIso

/-- info: 'MinervaOrder.FunctorToTypesUnit.displayIso_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesUnit.displayIso_projection

/-- info: 'MinervaOrder.FunctorToTypesUnit.displayIso_substitution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesUnit.displayIso_substitution

/-- info: 'MinervaOrder.FunctorToTypesUnit.elimination' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesUnit.elimination

/-- info: 'MinervaOrder.FunctorToTypesUnit.elimination_beta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesUnit.elimination_beta

/-- info: 'MinervaOrder.FunctorToTypesUnit.elimination_eta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesUnit.elimination_eta

/-- info: 'MinervaOrder.FunctorToTypesUnit.eliminate_substitution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesUnit.eliminate_substitution

/-- info: 'MinervaOrder.FunctorToTypesUnit.contextFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesUnit.contextFamily

/-- info: 'MinervaOrder.FunctorToTypesUnit.democracyIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesUnit.democracyIso

/-- info: 'MinervaOrder.FunctorToTypesUnit.democracyIso_natural' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesUnit.democracyIso_natural

/-- info: 'MinervaOrder.FunctorToTypesUnit.democracyEquivalence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesUnit.democracyEquivalence
