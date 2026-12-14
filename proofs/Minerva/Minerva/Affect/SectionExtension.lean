import MinervaOrder.FunctorToTypesSlice
import MinervaOrder.FunctorToTypesTelescope
import MinervaOrder.RestrictedEvidence

/-!
# Sections and substitution of extension contracts

A substitution square transports existing pure bodies and sections together.
The laws compare chosen extension operations; they do not infer admissibility
or require arbitrary bodies on a new base to descend.
-/

namespace Minerva.Affect.SectionExtension

open CategoryTheory MinervaOrder.FunctorToTypesSlice MinervaOrder.RestrictedEvidence

universe u

abbrev Section {D : Type u} [Category.{u} D] (P : D ⥤ Type u) :=
  (Functor.const D).obj PUnit ⟶ P

variable {C : Type u} [Category.{u} C] {X Y : C ⥤ Type u}

def restrict (i : X ⟶ Y) (P : Y.Elements ⥤ Type u) (s : Section P) :
    Section (reindex i P) :=
  Functor.whiskerLeft (CategoryOfElements.map i) s

/-- A specified extension, with recovery on pure inputs. -/
def ExtensionAt (i : X ⟶ Y) (P : Y.Elements ⥤ Type u) :=
  { extend : Section (reindex i P) → Section P //
    Function.RightInverse extend (restrict i P) }

theorem extension_exists_iff (i : X ⟶ Y) (P : Y.Elements ⥤ Type u) :
    Nonempty (ExtensionAt i P) ↔ Function.Surjective (restrict i P) := by
  constructor
  · rintro ⟨e⟩ b
    exact ⟨e.1 b, e.2 b⟩
  · intro h
    classical
    exact ⟨⟨fun b => Classical.choose (h b), fun b => Classical.choose_spec (h b)⟩⟩

/-- Compatibility with a specified map of underlying computation families. -/
def MotiveMapLaw (i : X ⟶ Y) {P Q : Y.Elements ⥤ Type u}
    (e : ExtensionAt i P) (f : ExtensionAt i Q) (k : P ⟶ Q) : Prop :=
  ∀ b, e.1 b ≫ k = f.1 (b ≫ Functor.whiskerLeft (CategoryOfElements.map i) k)

/-- The body pulled around a commuting substitution square, including its comparison. -/
def pullBody {X' Y' : C ⥤ Type u} (i : X ⟶ Y) (j : X' ⟶ Y')
    (a : X' ⟶ X) (b : Y' ⟶ Y) (square : j ≫ b = a ≫ i)
    (P : Y.Elements ⥤ Type u) (s : Section (reindex i P)) :
    Section (reindex j (reindex b P)) :=
  Functor.whiskerLeft (CategoryOfElements.map a) s ≫
    eqToHom (congrArg (fun k => reindex k P) square.symm)

def SubstitutionLaw {X' Y' : C ⥤ Type u} (i : X ⟶ Y) (j : X' ⟶ Y')
    (a : X' ⟶ X) (b : Y' ⟶ Y) (square : j ≫ b = a ≫ i)
    (P : Y.Elements ⥤ Type u) (e : ExtensionAt i P)
    (f : ExtensionAt j (reindex b P)) : Prop :=
  ∀ s, Functor.whiskerLeft (CategoryOfElements.map b) (e.1 s) =
    f.1 (pullBody i j a b square P s)

/-- Base change pulls existing bodies; it need not lift arbitrary new bodies back. -/
def pullBodyOver {C' : Type u} [Category.{u} C'] (J : C' ⥤ C)
    {X' Y' : C' ⥤ Type u} (i : X ⟶ Y) (j : X' ⟶ Y')
    (a : X' ⟶ J ⋙ X) (b : Y' ⟶ J ⋙ Y)
    (square : j ≫ b = a ≫ Functor.whiskerLeft J i)
    (P : Y.Elements ⥤ Type u) (s : Section (reindex i P)) :
    Section (reindex j (elementsLift J b ⋙ P)) :=
  Functor.whiskerLeft (elementsLift J a) s ≫
    eqToHom (congrArg (fun k => elementsLift J k ⋙ P) square.symm)

def SubstitutionLawOver {C' : Type u} [Category.{u} C'] (J : C' ⥤ C)
    {X' Y' : C' ⥤ Type u} (i : X ⟶ Y) (j : X' ⟶ Y')
    (a : X' ⟶ J ⋙ X) (b : Y' ⟶ J ⋙ Y)
    (square : j ≫ b = a ≫ Functor.whiskerLeft J i)
    (P : Y.Elements ⥤ Type u) (e : ExtensionAt i P)
    (f : ExtensionAt j (elementsLift J b ⋙ P)) : Prop :=
  ∀ s, Functor.whiskerLeft (elementsLift J b) (e.1 s) =
    f.1 (pullBodyOver J i j a b square P s)

theorem pullBodyOver_identity {X' Y' : C ⥤ Type u} (i : X ⟶ Y) (j : X' ⟶ Y')
    (a : X' ⟶ X) (b : Y' ⟶ Y) (square : j ≫ b = a ≫ i)
    (P : Y.Elements ⥤ Type u) (s : Section (reindex i P)) :
    pullBodyOver (𝟭 C) i j a b square P s = pullBody i j a b square P s := rfl

theorem substitutionLawOver_identity {X' Y' : C ⥤ Type u} (i : X ⟶ Y) (j : X' ⟶ Y')
    (a : X' ⟶ X) (b : Y' ⟶ Y) (square : j ≫ b = a ≫ i)
    (P : Y.Elements ⥤ Type u) (e : ExtensionAt i P)
    (f : ExtensionAt j (reindex b P)) :
    SubstitutionLawOver (𝟭 C) i j a b square P e f ↔
      SubstitutionLaw i j a b square P e f := Iff.rfl

theorem pullBodyOver_refl (i : X ⟶ Y) (P : Y.Elements ⥤ Type u)
    (s : Section (reindex i P)) :
    pullBodyOver (𝟭 C) i i (𝟙 X) (𝟙 Y) (by ext; rfl) P s = s := by
  rfl

theorem substitutionLawOver_refl (i : X ⟶ Y) (P : Y.Elements ⥤ Type u)
    (e : ExtensionAt i P) :
    SubstitutionLawOver (𝟭 C) i i (𝟙 X) (𝟙 Y) (by ext; rfl) P e e := by
  intro s
  rw [pullBodyOver_refl]
  rfl

private theorem family_cast_heq {D : Type u} [Category.{u} D] {P Q : D ⥤ Type u}
    (same : P = Q) (x : D) (v : P.obj x) : (eqToHom same).app x v ≍ v := by
  subst same
  rfl

private theorem pullBodyOver_apply_heq {C' : Type u} [Category.{u} C'] (J : C' ⥤ C)
    {X' Y' : C' ⥤ Type u} (i : X ⟶ Y) (j : X' ⟶ Y')
    (a : X' ⟶ J ⋙ X) (b : Y' ⟶ J ⋙ Y)
    (square : j ≫ b = a ≫ Functor.whiskerLeft J i)
    (P : Y.Elements ⥤ Type u) (s : Section (reindex i P)) (x : X'.Elements) (t : PUnit) :
    (pullBodyOver J i j a b square P s).app x t ≍
      s.app ((elementsLift J a).obj x) t :=
  family_cast_heq (congrArg (fun k => elementsLift J k ⋙ P) square.symm) x _

section Composition

variable {C' C'' : Type u} [Category.{u} C'] [Category.{u} C'']
  (J : C' ⥤ C) (K : C'' ⥤ C') {X' Y' : C' ⥤ Type u} {X'' Y'' : C'' ⥤ Type u}
  (i : X ⟶ Y) (j : X' ⟶ Y') (k : X'' ⟶ Y'')
  (a : X' ⟶ J ⋙ X) (b : Y' ⟶ J ⋙ Y)
  (c : X'' ⟶ K ⋙ X') (d : Y'' ⟶ K ⋙ Y')
  (first : j ≫ b = a ≫ Functor.whiskerLeft J i)
  (second : k ≫ d = c ≫ Functor.whiskerLeft K j)

include first second

theorem substitution_square_comp :
    k ≫ (d ≫ Functor.whiskerLeft K b) =
      (c ≫ Functor.whiskerLeft K a) ≫ Functor.whiskerLeft (K ⋙ J) i := by
  rw [← Category.assoc, second, Category.assoc, ← Functor.whiskerLeft_comp, first,
    Functor.whiskerLeft_comp, ← Category.assoc]
  rfl

theorem pullBodyOver_comp (P : Y.Elements ⥤ Type u) (s : Section (reindex i P)) :
    pullBodyOver (K ⋙ J) i k (c ≫ Functor.whiskerLeft K a)
        (d ≫ Functor.whiskerLeft K b)
        (substitution_square_comp J K i j k a b c d first second) P s =
      pullBodyOver K j k c d second (elementsLift J b ⋙ P)
        (pullBodyOver J i j a b first P s) := by
  ext x t
  apply eq_of_heq
  have direct := pullBodyOver_apply_heq (K ⋙ J) i k
    (c ≫ Functor.whiskerLeft K a) (d ≫ Functor.whiskerLeft K b)
    (substitution_square_comp J K i j k a b c d first second) P s x t
  have outer := pullBodyOver_apply_heq K j k c d second (elementsLift J b ⋙ P)
    (pullBodyOver J i j a b first P s) x t
  have inner := pullBodyOver_apply_heq J i j a b first P s
    ((elementsLift K c).obj x) t
  exact direct.trans (outer.trans inner).symm

/-- Sequential substitution compares only bodies pulled from the original base. -/
theorem substitutionLawOver_comp (P : Y.Elements ⥤ Type u)
    (e : ExtensionAt i P) (f : ExtensionAt j (elementsLift J b ⋙ P))
    (g : ExtensionAt k (elementsLift K d ⋙ elementsLift J b ⋙ P))
    (ef : SubstitutionLawOver J i j a b first P e f)
    (fg : SubstitutionLawOver K j k c d second (elementsLift J b ⋙ P) f g) :
    SubstitutionLawOver (K ⋙ J) i k (c ≫ Functor.whiskerLeft K a)
      (d ≫ Functor.whiskerLeft K b)
      (substitution_square_comp J K i j k a b c d first second) P e g := by
  intro s
  rw [pullBodyOver_comp J K i j k a b c d first second]
  rw [← fg, ← ef]
  rfl

end Composition

/-- Compare extensions on specified bodies; this law does not construct their transport. -/
def ExtensionComparisonLaw {C' : Type u} [Category.{u} C']
    {X' Y' : C' ⥤ Type u} (i : X ⟶ Y) (j : X' ⟶ Y')
    (P : Y.Elements ⥤ Type u) (Q : Y'.Elements ⥤ Type u)
    (J : Y'.Elements ⥤ Y.Elements) (comparison : Q ⟶ J ⋙ P)
    (e : ExtensionAt i P) (f : ExtensionAt j Q) {B : Type u}
    (source : B → Section (reindex i P)) (target : B → Section (reindex j Q)) : Prop :=
  ∀ b, f.1 (target b) ≫ comparison = Functor.whiskerLeft J (e.1 (source b))

/-- Pullback preserves the selected extensions, without admitting every section. -/
def ExtensionPullbackLaw {C' : Type u} [Category.{u} C']
    {X' Y' : C' ⥤ Type u} (i : X ⟶ Y) (j : X' ⟶ Y')
    (P : Y.Elements ⥤ Type u) (J : Y'.Elements ⥤ Y.Elements)
    (e : ExtensionAt i P) (f : ExtensionAt j (J ⋙ P)) : Prop :=
  ∀ b, f.1 (restrict j (J ⋙ P) (Functor.whiskerLeft J (e.1 b))) =
    Functor.whiskerLeft J (e.1 b)

theorem extensionPullbackLaw_refl (i : X ⟶ Y) (P : Y.Elements ⥤ Type u)
    (e : ExtensionAt i P) : ExtensionPullbackLaw i i P (𝟭 Y.Elements) e e := by
  intro b
  exact congrArg e.1 (e.2 b)

theorem extensionPullbackLaw_comp {C' C'' : Type u} [Category.{u} C'] [Category.{u} C'']
    {X' Y' : C' ⥤ Type u} {X'' Y'' : C'' ⥤ Type u}
    (i : X ⟶ Y) (j : X' ⟶ Y') (k : X'' ⟶ Y'') (P : Y.Elements ⥤ Type u)
    (J : Y'.Elements ⥤ Y.Elements) (K : Y''.Elements ⥤ Y'.Elements)
    (e : ExtensionAt i P) (f : ExtensionAt j (J ⋙ P))
    (g : ExtensionAt k (K ⋙ J ⋙ P))
    (ef : ExtensionPullbackLaw i j P J e f)
    (fg : ExtensionPullbackLaw j k (J ⋙ P) K f g) :
    ExtensionPullbackLaw i k P (K ⋙ J) e g := by
  intro b
  have h := fg (restrict j (J ⋙ P) (Functor.whiskerLeft J (e.1 b)))
  rw [ef] at h
  exact h

end Minerva.Affect.SectionExtension

/-- info: 'Minerva.Affect.SectionExtension.extension_exists_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.SectionExtension.extension_exists_iff

/-- info: 'Minerva.Affect.SectionExtension.pullBodyOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.SectionExtension.pullBodyOver

/-- info: 'Minerva.Affect.SectionExtension.SubstitutionLawOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.SectionExtension.SubstitutionLawOver

/-- info: 'Minerva.Affect.SectionExtension.pullBodyOver_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.SectionExtension.pullBodyOver_identity

/-- info: 'Minerva.Affect.SectionExtension.substitutionLawOver_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.SectionExtension.substitutionLawOver_identity

/-- info: 'Minerva.Affect.SectionExtension.pullBodyOver_refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.SectionExtension.pullBodyOver_refl

/-- info: 'Minerva.Affect.SectionExtension.substitutionLawOver_refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.SectionExtension.substitutionLawOver_refl

/-- info: 'Minerva.Affect.SectionExtension.substitution_square_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.SectionExtension.substitution_square_comp

/-- info: 'Minerva.Affect.SectionExtension.pullBodyOver_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.SectionExtension.pullBodyOver_comp

/-- info: 'Minerva.Affect.SectionExtension.substitutionLawOver_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.SectionExtension.substitutionLawOver_comp

/-- info: 'Minerva.Affect.SectionExtension.ExtensionComparisonLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.SectionExtension.ExtensionComparisonLaw

/-- info: 'Minerva.Affect.SectionExtension.ExtensionPullbackLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.SectionExtension.ExtensionPullbackLaw

/-- info: 'Minerva.Affect.SectionExtension.extensionPullbackLaw_refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.SectionExtension.extensionPullbackLaw_refl

/-- info: 'Minerva.Affect.SectionExtension.extensionPullbackLaw_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.SectionExtension.extensionPullbackLaw_comp
