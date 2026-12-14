import MinervaOrder.FutureEvidenceDependentExtension
import MinervaOrder.FutureEvidenceSafety
import MinervaOrder.FutureEvidenceAlgebraOrder
import MinervaOrder.FutureEvidencePositiveNatural
import MinervaOrder.FutureEvidenceDiscardChart

/-!
# Subsingleton support

A profile has subsingleton support when each future arrow holds at most one value
(`Behavior.Sub`). This is the predicate `Thin` of `FutureEvidenceDiscardChart` under a
`Behavior` name, so that the closure lemmas use dot notation (`Behavior.sub_iff_thin`). It is
also the safety predicate `card ≤ 1` of `FutureEvidenceSafety` (`Behavior.sub_iff_holds`).
Persistence makes every inhabited restriction a unit profile (`restrict_eq_pure_of_sub`).
Conversely, if every inhabited restriction is a unit profile, the support is subsingleton
(`sub_iff_restrict_pure`, the identity display of `safe_id_iff_thin`).

This is the static admission boundary for the unit law. The unit law of
`FutureEvidenceDependentExtension` holds at the image of `unitLift` only. A point transport
into the singleton context (`unitPoint`, `unitPoint_lift`) makes it apply at every inhabited
endpoint of a subsingleton profile (`unit_law_of_sub`).

The unit profile and the empty profile have subsingleton support. Restriction and direct
image keep it. The multiplication keeps it when every inner profile has it (`Sub.join`). On a
currently inhabited subsingleton profile the current value is unique. It gives a natural
selector (`subSelect`), and every choice of a current value is this selector
(`subSelect_unique`). The diagram of these profiles is isomorphic to the value diagram
(`subIso`). A selector on all currently inhabited profiles (`Selector`) agrees with it there
(`Selector.select_sub`). Such a selector need not exist.

Boundary: this is a denotational statement. An executable reading needs an observation
relation; this module states none.

Placement. This module extends the existing FutureEvidence family and adds no new family to
the flat `MinervaOrder` tree. It is a leaf after `FutureEvidenceDependentExtension`,
`FutureEvidenceDiscardChart`, `FutureEvidenceSafety`, `FutureEvidenceAlgebraOrder`, and
`FutureEvidencePositiveNatural`. Its profile declarations extend the shared namespace
`MinervaOrder.FutureEvidence`, as `FutureEvidenceLateAggregate` does. Its point transport
extends `DependentExtension`.
-/

namespace MinervaOrder.FutureEvidence

open CategoryTheory FunctorToTypesSlice RestrictedEvidence

universe u

variable {C : Type u} [Category.{u} C] {B D : C ⥤ Type u}

/-- Every future arrow holds at most one value: the predicate `Thin` of
`FutureEvidenceDiscardChart`, under a `Behavior` name. -/
def Behavior.Sub {c : C} (R : Behavior B c) : Prop :=
  DiscardChart.Thin R

/-- Subsingleton support is `Thin`. -/
theorem Behavior.sub_iff_thin {c : C} (R : Behavior B c) : R.Sub ↔ DiscardChart.Thin R :=
  Iff.rfl

/-- Subsingleton support is the safety predicate `card ≤ 1`. -/
theorem Behavior.sub_iff_holds {c : C} (R : Behavior B c) :
    R.Sub ↔ Safety.Holds (fun _ S => S.card ≤ 1) R := Iff.rfl

/-- Persistence fills each later arrow, so an inhabited arrow restricts to the unit profile of
its value. -/
theorem Behavior.restrict_eq_pure_of_sub {c d : C} {R : Behavior B c} (sub : R.Sub)
    (f : c ⟶ d) {a : B.obj d} (member : a ∈ R.app f) : R.restrict f = Behavior.pure a :=
  DiscardChart.safe_of_thin R sub d f a member

/-- A current value makes the whole profile its unit profile. -/
theorem Behavior.eq_pure_of_sub {c : C} {R : Behavior B c} (sub : R.Sub) {a : B.obj c}
    (member : a ∈ R.app (𝟙 c)) : R = Behavior.pure a :=
  DiscardChart.thin_current_eq_pure R sub a member

/-- The static law: subsingleton support holds exactly when every inhabited restriction is a
unit profile. This is `safe_id_iff_thin` with the identity display unfolded. -/
theorem Behavior.sub_iff_restrict_pure {c : C} (R : Behavior B c) :
    R.Sub ↔ ∀ d (f : c ⟶ d) (a : B.obj d), a ∈ R.app f → R.restrict f = Behavior.pure a :=
  (DiscardChart.safe_id_iff_thin R).symm

/-- The unit profile has subsingleton support. -/
theorem Behavior.pure_sub {c : C} (b : B.obj c) : (Behavior.pure b).Sub :=
  DiscardChart.thin_pure b

/-- The empty profile has subsingleton support. -/
theorem Behavior.empty_sub {c : C} : (Behavior.empty : Behavior B c).Sub := by
  intro d f
  change (∅ : Finset (B.obj d)).card ≤ 1
  rw [Finset.card_empty]
  exact Nat.zero_le 1

/-- Restriction keeps subsingleton support. -/
theorem Behavior.Sub.restrict {c d : C} {R : Behavior B c} (sub : R.Sub) (f : c ⟶ d) :
    (R.restrict f).Sub :=
  fun e g => sub e (f ≫ g)

/-- Direct image keeps subsingleton support. -/
theorem Behavior.Sub.map (θ : B ⟶ D) {c : C} {R : Behavior B c} (sub : R.Sub) :
    (R.map θ).Sub := by
  classical
  intro d f
  change ((R.app f).image (θ.app d)).card ≤ 1
  exact Finset.card_image_le.trans (sub d f)

/-- The multiplication keeps subsingleton support when every inner profile has it. -/
theorem Behavior.Sub.join {c : C} {R : Behavior (diagram B) c} (sub : R.Sub)
    (inner : ∀ d (f : c ⟶ d) (r : Behavior B d), r ∈ R.app f → r.Sub) : R.join.Sub := by
  classical
  intro d f
  change ((R.app f).biUnion (fun r => r.app (𝟙 d))).card ≤ 1
  apply Finset.card_le_one.mpr
  intro a ha b hb
  obtain ⟨r, hr, ha⟩ := Finset.mem_biUnion.mp ha
  obtain ⟨s, hs, hb⟩ := Finset.mem_biUnion.mp hb
  have same : r = s := Finset.card_le_one.mp (sub d f) r hr s hs
  subst s
  exact Finset.card_le_one.mp (inner d f r hr d (𝟙 d)) a ha b hb

/-- A profile with a current value. -/
def Behavior.Inhabited {c : C} (R : Behavior B c) : Prop :=
  (R.app (𝟙 c)).Nonempty

/-- Restriction keeps a current value: the transported value is current at the endpoint. -/
theorem Behavior.Inhabited.restrict {c d : C} {R : Behavior B c} (inhabited : R.Inhabited)
    (f : c ⟶ d) : (R.restrict f).Inhabited := by
  obtain ⟨a, member⟩ := inhabited
  refine ⟨B.map f a, ?_⟩
  have moved := R.transport (𝟙 c) f member
  rw [Category.id_comp] at moved
  change B.map f a ∈ R.app (f ≫ 𝟙 d)
  rw [Category.comp_id]
  exact moved

/-- The currently inhabited profiles, with restriction. -/
def inhabitedDiagram (B : C ⥤ Type u) : C ⥤ Type u where
  obj c := { R : Behavior B c // R.Inhabited }
  map f := ↾fun R => ⟨R.1.restrict f, R.2.restrict f⟩
  map_id c := by
    apply ConcreteCategory.hom_ext
    intro R
    apply Subtype.ext
    exact R.1.restrict_id
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro R
    apply Subtype.ext
    exact (R.1.restrict_comp f g).symm

/-- A natural choice of one current value on every currently inhabited profile. -/
structure Selector (B : C ⥤ Type u) where
  select : inhabitedDiagram B ⟶ B
  mem : ∀ c (R : (inhabitedDiagram B).obj c), select.app c R ∈ R.1.app (𝟙 c)

/-- The currently inhabited profiles with subsingleton support, with restriction. -/
def subDiagram (B : C ⥤ Type u) : C ⥤ Type u where
  obj c := { R : Behavior B c // R.Sub ∧ R.Inhabited }
  map f := ↾fun R => ⟨R.1.restrict f, R.2.1.restrict f, R.2.2.restrict f⟩
  map_id c := by
    apply ConcreteCategory.hom_ext
    intro R
    apply Subtype.ext
    exact R.1.restrict_id
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro R
    apply Subtype.ext
    exact (R.1.restrict_comp f g).symm

/-- On a currently inhabited subsingleton profile the current value is unique. -/
theorem subDiagram_current_unique {c : C} (R : (subDiagram B).obj c) {a b : B.obj c}
    (ha : a ∈ R.1.app (𝟙 c)) (hb : b ∈ R.1.app (𝟙 c)) : a = b :=
  Finset.card_le_one.mp (R.2.1 c (𝟙 c)) a ha b hb

/-- The selector on subsingleton profiles: the current value. -/
noncomputable def subSelect (B : C ⥤ Type u) : subDiagram B ⟶ B where
  app c := ↾fun R => R.2.2.choose
  naturality c d f := by
    apply ConcreteCategory.hom_ext
    intro R
    change (R.2.2.restrict f).choose = B.map f R.2.2.choose
    apply subDiagram_current_unique ((subDiagram B).map f R) (R.2.2.restrict f).choose_spec
    have moved := R.1.transport (𝟙 c) f R.2.2.choose_spec
    rw [Category.id_comp] at moved
    change B.map f R.2.2.choose ∈ R.1.app (f ≫ 𝟙 d)
    rw [Category.comp_id]
    exact moved

/-- The selector returns a current value. -/
theorem subSelect_mem {c : C} (R : (subDiagram B).obj c) :
    (subSelect B).app c R ∈ R.1.app (𝟙 c) :=
  R.2.2.choose_spec

/-- Every choice of a current value is the selector. -/
theorem subSelect_unique (s : ∀ c, (subDiagram B).obj c → B.obj c)
    (mem : ∀ c R, s c R ∈ R.1.app (𝟙 c)) {c : C} (R : (subDiagram B).obj c) :
    s c R = (subSelect B).app c R :=
  subDiagram_current_unique R (mem c R) (subSelect_mem R)

/-- A selector on all currently inhabited profiles agrees with the selector on subsingleton
profiles. -/
theorem Selector.select_sub (S : Selector B) {c : C} (R : (subDiagram B).obj c) :
    S.select.app c ⟨R.1, R.2.2⟩ = (subSelect B).app c R :=
  subDiagram_current_unique R (S.mem c ⟨R.1, R.2.2⟩) (subSelect_mem R)

/-- A currently inhabited subsingleton profile is the unit profile of its selected value. -/
theorem subSelect_pure {c : C} (R : (subDiagram B).obj c) :
    R.1 = Behavior.pure ((subSelect B).app c R) :=
  Behavior.eq_pure_of_sub R.2.1 (subSelect_mem R)

/-- The value of a unit profile is current. -/
theorem Behavior.mem_pure_current {c : C} (b : B.obj c) : b ∈ (Behavior.pure b).app (𝟙 c) := by
  rw [Behavior.pure_current]
  exact Finset.mem_singleton_self b

/-- Currently inhabited subsingleton profiles are the unit profiles. -/
noncomputable def subIso (B : C ⥤ Type u) : B ≅ subDiagram B where
  hom := {
    app c := ↾fun b => ⟨Behavior.pure b, Behavior.pure_sub b, ⟨b, Behavior.mem_pure_current b⟩⟩
    naturality c d f := by
      apply ConcreteCategory.hom_ext
      intro b
      apply Subtype.ext
      change Behavior.pure (B.map f b) = (Behavior.pure b).restrict f
      exact (Behavior.restrict_pure b f).symm }
  inv := subSelect B
  hom_inv_id := by
    ext c : 2
    apply ConcreteCategory.hom_ext
    intro b
    let R : (subDiagram B).obj c :=
      ⟨Behavior.pure b, Behavior.pure_sub b, ⟨b, Behavior.mem_pure_current b⟩⟩
    exact subDiagram_current_unique R (subSelect_mem R) (Behavior.mem_pure_current b)
  inv_hom_id := by
    ext c : 2
    apply ConcreteCategory.hom_ext
    intro R
    exact Subtype.ext (subSelect_pure R).symm

namespace DependentExtension

variable {A : C ⥤ Type u} {Θ : (FutureEvidence.diagram A).Elements ⥤ Type u}
  {N : Refinement.NegativeTail Θ} {P : Algebra (totalFunctor Θ).Elements}

private theorem map_eqToHom_self {E : Type u} [Category.{u} E] (G : E ⥤ Type u) (X : E)
    (same : X = X) (v : G.obj X) : G.map (eqToHom same) v = v := by
  rw [eqToHom_refl, G.map_id_apply]

/-- A point whose profile is a unit profile, as a point of the singleton context. -/
def unitPoint (x : (totalFunctor Θ).Elements) (a : A.obj x.1)
    (same : x.2.1 = Behavior.pure a) : (singletonContext Θ).Elements :=
  ⟨x.1, ⟨a, cast (congrArg (fun R => Θ.obj ⟨x.1, R⟩) same) x.2.2⟩⟩

/-- The unit lift sends the transported point back to the point. -/
theorem unitPoint_lift (x : (totalFunctor Θ).Elements) (a : A.obj x.1)
    (same : x.2.1 = Behavior.pure a) :
    (CategoryOfElements.map (unitLift Θ)).obj (unitPoint x a same) = x := by
  revert a same
  obtain ⟨c, R, t⟩ := x
  dsimp only
  intro a same
  subst same
  rfl

/-- At a point whose profile is a unit profile, the evidence profile is the unit profile of
the extension. -/
theorem classify_evidence_of_pure (F : Refinement.PositiveFamily N P) (b : Body P)
    (x : (totalFunctor Θ).Elements) (a : A.obj x.1) (same : x.2.1 = Behavior.pure a) :
    (classify (evidence F b)).app x PUnit.unit =
      Behavior.pure ((extend F b).app x PUnit.unit) := by
  revert a same
  obtain ⟨c, R, t⟩ := x
  dsimp only
  intro a same
  subst same
  have atUnit := evidence_unit_behavior F b ⟨c, ⟨a, t⟩⟩
  have value := congrArg (fun s => s.app ⟨c, ⟨a, t⟩⟩ PUnit.unit) (unit_law F b)
  change (extend F b).app ⟨c, ⟨Behavior.pure a, t⟩⟩ PUnit.unit = b.app ⟨c, ⟨a, t⟩⟩ PUnit.unit
    at value
  change (classify (evidence F b)).app ⟨c, ⟨Behavior.pure a, t⟩⟩ PUnit.unit =
    Behavior.pure (B := P.A) (b.app ⟨c, ⟨a, t⟩⟩ PUnit.unit) at atUnit
  rw [value]
  exact atUnit

/-- The unit law at any point whose profile is a unit profile: the extension is the body value
at the transported point. -/
theorem extend_of_pure (F : Refinement.PositiveFamily N P) (b : Body P)
    (x : (totalFunctor Θ).Elements) (a : A.obj x.1) (same : x.2.1 = Behavior.pure a) :
    (extend F b).app x PUnit.unit =
      P.A.map (eqToHom (unitPoint_lift x a same)) (b.app (unitPoint x a same) PUnit.unit) := by
  revert a same
  obtain ⟨c, R, t⟩ := x
  dsimp only
  intro a same
  subst same
  have value := congrArg (fun s => s.app ⟨c, ⟨a, t⟩⟩ PUnit.unit) (unit_law F b)
  change (extend F b).app ⟨c, ⟨Behavior.pure a, t⟩⟩ PUnit.unit = b.app ⟨c, ⟨a, t⟩⟩ PUnit.unit
    at value
  rw [value]
  exact (map_eqToHom_self P.A _ _ _).symm

/-- The profile at the target of an arrow of points is the restriction of the source profile. -/
theorem profile_endpoint {x y : (totalFunctor Θ).Elements} (g : x ⟶ y) :
    y.2.1 = x.2.1.restrict g.1 :=
  (congrArg Sigma.fst g.2).symm

/-- At every inhabited endpoint of a subsingleton profile, the endpoint profile is the unit
profile of the endpoint value. -/
theorem endpoint_eq_pure {x y : (totalFunctor Θ).Elements} (g : x ⟶ y) (sub : x.2.1.Sub)
    {a : A.obj y.1} (member : a ∈ x.2.1.app g.1) : y.2.1 = Behavior.pure a :=
  (profile_endpoint g).trans (Behavior.restrict_eq_pure_of_sub sub g.1 member)

/-- The unit law at every inhabited endpoint of a subsingleton profile. -/
theorem unit_law_of_sub (F : Refinement.PositiveFamily N P) (b : Body P)
    {x y : (totalFunctor Θ).Elements} (g : x ⟶ y) (sub : x.2.1.Sub) {a : A.obj y.1}
    (member : a ∈ x.2.1.app g.1) :
    (extend F b).app y PUnit.unit =
      P.A.map (eqToHom (unitPoint_lift y a (endpoint_eq_pure g sub member)))
        (b.app (unitPoint y a (endpoint_eq_pure g sub member)) PUnit.unit) :=
  extend_of_pure F b y a (endpoint_eq_pure g sub member)

end DependentExtension

end MinervaOrder.FutureEvidence

/-- info: 'MinervaOrder.FutureEvidence.Behavior.Sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.Sub

/-- info: 'MinervaOrder.FutureEvidence.Behavior.sub_iff_thin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.sub_iff_thin

/-- info: 'MinervaOrder.FutureEvidence.Behavior.sub_iff_holds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.sub_iff_holds

/-- info: 'MinervaOrder.FutureEvidence.Behavior.restrict_eq_pure_of_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.restrict_eq_pure_of_sub

/-- info: 'MinervaOrder.FutureEvidence.Behavior.eq_pure_of_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.eq_pure_of_sub

/-- info: 'MinervaOrder.FutureEvidence.Behavior.sub_iff_restrict_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.sub_iff_restrict_pure

/-- info: 'MinervaOrder.FutureEvidence.Behavior.pure_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.pure_sub

/-- info: 'MinervaOrder.FutureEvidence.Behavior.empty_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.empty_sub

/-- info: 'MinervaOrder.FutureEvidence.Behavior.Sub.restrict' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.Sub.restrict

/-- info: 'MinervaOrder.FutureEvidence.Behavior.Sub.map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.Sub.map

/-- info: 'MinervaOrder.FutureEvidence.Behavior.Sub.join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.Sub.join

/-- info: 'MinervaOrder.FutureEvidence.Behavior.Inhabited' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.Inhabited

/-- info: 'MinervaOrder.FutureEvidence.Behavior.Inhabited.restrict' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.Inhabited.restrict

/-- info: 'MinervaOrder.FutureEvidence.inhabitedDiagram' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.inhabitedDiagram

/-- info: 'MinervaOrder.FutureEvidence.Selector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Selector

/-- info: 'MinervaOrder.FutureEvidence.subDiagram' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.subDiagram

/-- info: 'MinervaOrder.FutureEvidence.subDiagram_current_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.subDiagram_current_unique

/-- info: 'MinervaOrder.FutureEvidence.subSelect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.subSelect

/-- info: 'MinervaOrder.FutureEvidence.subSelect_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.subSelect_mem

/-- info: 'MinervaOrder.FutureEvidence.subSelect_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.subSelect_unique

/-- info: 'MinervaOrder.FutureEvidence.Selector.select_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Selector.select_sub

/-- info: 'MinervaOrder.FutureEvidence.subSelect_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.subSelect_pure

/-- info: 'MinervaOrder.FutureEvidence.Behavior.mem_pure_current' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.mem_pure_current

/-- info: 'MinervaOrder.FutureEvidence.subIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.subIso

/-- info: 'MinervaOrder.FutureEvidence.DependentExtension.unitPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentExtension.unitPoint

/-- info: 'MinervaOrder.FutureEvidence.DependentExtension.unitPoint_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentExtension.unitPoint_lift

/-- info: 'MinervaOrder.FutureEvidence.DependentExtension.classify_evidence_of_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentExtension.classify_evidence_of_pure

/-- info: 'MinervaOrder.FutureEvidence.DependentExtension.extend_of_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentExtension.extend_of_pure

/-- info: 'MinervaOrder.FutureEvidence.DependentExtension.profile_endpoint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentExtension.profile_endpoint

/-- info: 'MinervaOrder.FutureEvidence.DependentExtension.endpoint_eq_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentExtension.endpoint_eq_pure

/-- info: 'MinervaOrder.FutureEvidence.DependentExtension.unit_law_of_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentExtension.unit_law_of_sub
