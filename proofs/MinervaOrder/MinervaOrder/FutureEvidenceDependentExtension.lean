import MinervaOrder.FutureEvidenceMembershipTransport
import MinervaOrder.FutureEvidenceBeckChevalley

/-!
# Native endpoint evidence for signed dependent extension

Each current witness selects its actual singleton tail before positive
transport. Only the outer endpoint set is finite; selected values are native.
-/

namespace MinervaOrder.FutureEvidence.DependentExtension

open CategoryTheory FunctorToTypesSlice RestrictedEvidence Refinement

universe u

variable {C : Type u} [Category.{u} C] {A : C ⥤ Type u}

theorem singleton_included {c : C} (R : Behavior A c) (a : A.obj c)
    (member : a ∈ R.app (𝟙 c)) : (Behavior.pure a).Included R := by
  intro d f b hb
  have h := Finset.mem_singleton.mp hb
  subst b
  simpa only [Category.id_comp] using R.transport (𝟙 c) f member

variable (Θ : (FutureEvidence.diagram A).Elements ⥤ Type u)

def witnesses : C ⥤ Type u := totalFunctor (MembershipTransport.generators Θ)

def projection : witnesses Θ ⟶ totalFunctor Θ := totalProjection (MembershipTransport.generators Θ)

def argument : witnesses Θ ⟶ A where
  app _ := ↾fun x => x.2.val
  naturality _ _ _ := rfl

def choose : witnesses Θ ⟶ tailContext Θ where
  app _ := ↾fun x =>
    ⟨⟨Behavior.pure x.2.val, x.1.1, singleton_included x.1.1 x.2.val x.2.property⟩, x.1.2⟩
  naturality c d f := by
    apply ConcreteCategory.hom_ext
    intro x
    refine Sigma.ext ?_ ?_
    · apply Refinement.ext
      · exact (unit A).naturality_apply f x.2.val
      · rfl
    · rfl

theorem choose_larger : choose Θ ≫ largerTail Θ = projection Θ := rfl

theorem choose_lower (N : NegativeTail Θ) :
    argument Θ ≫ unit A = (choose Θ ≫ smallerTail Θ N) ≫ totalProjection Θ := rfl

def singletonContext : C ⥤ Type u := totalFunctor (reindex (unit A) Θ)

def unitLift : singletonContext Θ ⟶ totalFunctor Θ := extensionMap (unit A) Θ

/-- Ordinary comprehension supplies a natural map into the body's exact dependent context. -/
noncomputable def bodyIndex (N : NegativeTail Θ) : witnesses Θ ⟶ singletonContext Θ :=
  (Algebra.comprehension_isPullback (unit A) Θ).lift
    (argument Θ) (choose Θ ≫ smallerTail Θ N) (choose_lower Θ N)

theorem bodyIndex_argument (N : NegativeTail Θ) :
    bodyIndex Θ N ≫ totalProjection (reindex (unit A) Θ) = argument Θ :=
  (Algebra.comprehension_isPullback (unit A) Θ).lift_fst _ _ _

theorem bodyIndex_lift (N : NegativeTail Θ) :
    bodyIndex Θ N ≫ unitLift Θ = choose Θ ≫ smallerTail Θ N :=
  (Algebra.comprehension_isPullback (unit A) Θ).lift_snd _ _ _

def singletonWitness : singletonContext Θ ⟶ witnesses Θ where
  app c := ↾fun x => ⟨(unitLift Θ).app c x, ⟨x.1, by
    change x.1 ∈ {A.map (𝟙 c) x.1}
    rw [A.map_id_apply]
    exact Finset.mem_singleton_self _⟩⟩
  naturality c d f := by
    apply ConcreteCategory.hom_ext
    intro x
    have h := (unitLift Θ).naturality_apply f x
    refine Sigma.ext h ?_
    have components := congrArg (fun y : (totalFunctor Θ).obj d => y.1.app (𝟙 d)) h
    refine (Subtype.heq_iff_coe_eq ?_).mpr ?_
    · intro a
      exact iff_of_eq (congrArg (fun s : Finset (A.obj d) => a ∈ s) components)
    · rfl

theorem singletonWitness_choose :
    singletonWitness Θ ≫ choose Θ = unitLift Θ ≫ diagonalTail Θ := rfl

theorem singletonWitness_body (N : NegativeTail Θ) :
    singletonWitness Θ ≫ bodyIndex Θ N = 𝟙 (singletonContext Θ) := by
  apply (Algebra.comprehension_isPullback (unit A) Θ).hom_ext
  · erw [Category.assoc, bodyIndex_argument]
    rfl
  · change (singletonWitness Θ ≫ bodyIndex Θ N) ≫ unitLift Θ = 𝟙 _ ≫ unitLift Θ
    rw [Category.assoc, bodyIndex_lift, ← Category.assoc, singletonWitness_choose,
      Category.assoc, diagonalTail_smaller, Category.comp_id, Category.id_comp]

variable {Θ} {N : NegativeTail Θ} {P : Algebra (totalFunctor Θ).Elements}

abbrev Body (P : Algebra (totalFunctor Θ).Elements) := Section (reindex (unitLift Θ) P.A)

noncomputable def chosenSection (F : PositiveFamily N P) (b : Body P) :
    Section (reindex (projection Θ) P.A) :=
  b.precompose (CategoryOfElements.map (bodyIndex Θ N)) ≫
    eqToHom (congrArg (fun f => reindex f P.A) (bodyIndex_lift Θ N)) ≫
      (F.transport.pull (choose Θ)).f

noncomputable def chosenMap (F : PositiveFamily N P) (b : Body P) :
    MembershipTransport.generators Θ ⟶ P.A where
  app x := ↾fun a => (chosenSection F b).app ⟨x.1, ⟨x.2, a⟩⟩ PUnit.unit
  naturality x y f := by
    apply ConcreteCategory.hom_ext
    intro a
    let source : (MembershipTransport.generators Θ).Elements := ⟨x, a⟩
    let target : (MembershipTransport.generators Θ).Elements :=
      ⟨y, (MembershipTransport.generators Θ).map f a⟩
    let k : source ⟶ target := CategoryOfElements.homMk _ _ f rfl
    exact (chosenSection F b).naturality_apply ((flattenElements _).map k) PUnit.unit

def bound : Computation
    (reindex (totalProjection Θ) (CategoryOfElements.π (FutureEvidence.diagram A) ⋙ A)) :=
  (Membership.nativeEvidence A).reindex (totalProjection Θ)

noncomputable def evidence (F : PositiveFamily N P) (b : Body P) : Computation P.A :=
  bound.selected.map (chosenMap F b)

open scoped Classical in
theorem evidence_app (F : PositiveFamily N P) (b : Body P) (x : (totalFunctor Θ).Elements) :
    (evidence F b).app x = (x.2.1.app (𝟙 x.1)).attach.image ((chosenMap F b).app x) := rfl

theorem evidence_card (F : PositiveFamily N P) (b : Body P) (x : (totalFunctor Θ).Elements) :
    ((evidence F b).app x).card ≤ (x.2.1.app (𝟙 x.1)).card := by
  classical
  rw [evidence_app]
  exact (Finset.card_image_le).trans_eq Finset.card_attach

theorem mem_evidence_iff (F : PositiveFamily N P) (b : Body P)
    (x : (totalFunctor Θ).Elements) (v : P.A.obj x) :
    v ∈ (evidence F b).app x ↔
      ∃ a : (MembershipTransport.generators Θ).obj x, (chosenMap F b).app x a = v := by
  classical
  rw [evidence_app]
  constructor
  · intro member
    obtain ⟨a, _, same⟩ := Finset.mem_image.mp member
    exact ⟨a, same⟩
  · rintro ⟨a, same⟩
    exact Finset.mem_image.mpr ⟨a, Finset.mem_attach _ _, same⟩

/-- Apply the actual native action to the persistent endpoint evidence. -/
noncomputable def extend (F : PositiveFamily N P) (b : Body P) : Section P.A :=
  classify (evidence F b) ≫ P.a

theorem extend_apply (F : PositiveFamily N P) (b : Body P) (x : (totalFunctor Θ).Elements) :
    (extend F b).app x PUnit.unit =
      P.a.app x ((classify (evidence F b)).app x PUnit.unit) := rfl

open scoped Classical in
theorem evidence_future (F : PositiveFamily N P) (b : Body P)
    {x y : (totalFunctor Θ).Elements} (f : x ⟶ y) :
    ((classify (evidence F b)).app x PUnit.unit).app f =
      (y.2.1.app (𝟙 y.1)).attach.image ((chosenMap F b).app y) := rfl

private theorem algebra_eqToHom_app_heq {X Y : Algebra C} (same : X = Y)
    (c : C) (v : X.A.obj c) : (eqToHom same : X ⟶ Y).f.app c v ≍ v := by
  subst same
  rfl

private theorem eqToHom_app_heq {X Y : C ⥤ Type u} (same : X = Y)
    (c : C) (v : X.obj c) : (eqToHom same : X ⟶ Y).app c v ≍ v := by
  subst same
  rfl

private theorem section_value_heq {X : C ⥤ Type u} (s : Section X) {c d : C} (same : c = d) :
    s.app c PUnit.unit ≍ s.app d PUnit.unit := by
  subst same
  rfl

private theorem transport_identity_heq (F : PositiveFamily N P) (x : (totalFunctor Θ).Elements)
    (v : P.A.obj ((CategoryOfElements.map (diagonalTail Θ ≫ smallerTail Θ N)).obj x)) :
    F.transport.f.app ((CategoryOfElements.map (diagonalTail Θ)).obj x) v ≍ v := by
  have law := congrArg (fun f => f.f.app x v) F.identity
  exact (heq_of_eq law).trans (algebra_eqToHom_app_heq
    (congrArg (fun f => (Algebra.reindex f).obj P)
      ((diagonalTail_smaller Θ N).trans (diagonalTail_larger Θ).symm)) x v)

theorem chosenSection_unit (F : PositiveFamily N P) (b : Body P) :
    (chosenSection F b).precompose (CategoryOfElements.map (singletonWitness Θ)) = b := by
  ext x t
  cases t
  let w := (CategoryOfElements.map (singletonWitness Θ)).obj x
  let v := (eqToHom (congrArg (fun f => reindex f P.A) (bodyIndex_lift Θ N))).app w
    (b.app ((CategoryOfElements.map (bodyIndex Θ N)).obj w) PUnit.unit)
  have first := transport_identity_heq F ((CategoryOfElements.map (unitLift Θ)).obj x) v
  have second := eqToHom_app_heq
    (congrArg (fun f => reindex f P.A) (bodyIndex_lift Θ N)) w
    (b.app ((CategoryOfElements.map (bodyIndex Θ N)).obj w) PUnit.unit)
  have index := congrArg (fun f => (CategoryOfElements.map f).obj x) (singletonWitness_body Θ N)
  exact eq_of_heq (first.trans (second.trans (section_value_heq b index)))

theorem chosenMap_unit (F : PositiveFamily N P) (b : Body P) (x : (singletonContext Θ).Elements)
    (a : (MembershipTransport.generators Θ).obj ((CategoryOfElements.map (unitLift Θ)).obj x)) :
    (chosenMap F b).app ((CategoryOfElements.map (unitLift Θ)).obj x) a = b.app x PUnit.unit := by
  have member := a.property
  change a.val ∈ {A.map (𝟙 x.1) x.2.1} at member
  rw [A.map_id_apply] at member
  have same : a = ((singletonWitness Θ).app x.1 x.2).2 :=
    Subtype.ext (Finset.mem_singleton.mp member)
  subst a
  exact congrArg (fun s => s.app x PUnit.unit) (chosenSection_unit F b)

theorem evidence_unit (F : PositiveFamily N P) (b : Body P) (x : (singletonContext Θ).Elements) :
    (evidence F b).app ((CategoryOfElements.map (unitLift Θ)).obj x) = {b.app x PUnit.unit} := by
  classical
  rw [evidence_app]
  ext v
  constructor
  · intro member
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp member
    exact Finset.mem_singleton.mpr (chosenMap_unit F b x a)
  · intro member
    have same := Finset.mem_singleton.mp member
    subst v
    exact Finset.mem_image.mpr ⟨((singletonWitness Θ).app x.1 x.2).2,
      Finset.mem_attach _ _, chosenMap_unit F b x _⟩

theorem evidence_unit_behavior (F : PositiveFamily N P) (b : Body P)
    (x : (singletonContext Θ).Elements) :
    (classify (evidence F b)).app ((CategoryOfElements.map (unitLift Θ)).obj x) PUnit.unit =
      Behavior.pure (B := P.A) (b.app x PUnit.unit) := by
  apply (contextEquiv (unitLift Θ) (B := P.A) x).injective
  apply Behavior.ext
  intro y f
  change (evidence F b).app ((CategoryOfElements.map (unitLift Θ)).obj y) =
    {P.A.map ((CategoryOfElements.map (unitLift Θ)).map f) (b.app x PUnit.unit)}
  rw [evidence_unit]
  exact congrArg (fun v => ({v} : Finset
    (P.A.obj ((CategoryOfElements.map (unitLift Θ)).obj y))))
    (b.naturality_apply f PUnit.unit)

theorem unit_law (F : PositiveFamily N P) (b : Body P) :
    (extend F b).precompose (CategoryOfElements.map (unitLift Θ)) = b := by
  ext x t
  cases t
  change P.a.app ((CategoryOfElements.map (unitLift Θ)).obj x)
    ((classify (evidence F b)).app ((CategoryOfElements.map (unitLift Θ)).obj x) PUnit.unit) = _
  rw [evidence_unit_behavior, Algebra.action_pure]
  rfl

end MinervaOrder.FutureEvidence.DependentExtension

/-- info: 'MinervaOrder.FutureEvidence.DependentExtension.singleton_included' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentExtension.singleton_included

/-- info: 'MinervaOrder.FutureEvidence.DependentExtension.witnesses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentExtension.witnesses

/-- info: 'MinervaOrder.FutureEvidence.DependentExtension.projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentExtension.projection

/-- info: 'MinervaOrder.FutureEvidence.DependentExtension.argument' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentExtension.argument

/-- info: 'MinervaOrder.FutureEvidence.DependentExtension.choose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentExtension.choose

/-- info: 'MinervaOrder.FutureEvidence.DependentExtension.choose_larger' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentExtension.choose_larger

/-- info: 'MinervaOrder.FutureEvidence.DependentExtension.choose_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentExtension.choose_lower

/-- info: 'MinervaOrder.FutureEvidence.DependentExtension.singletonContext' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentExtension.singletonContext

/-- info: 'MinervaOrder.FutureEvidence.DependentExtension.unitLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentExtension.unitLift

/-- info: 'MinervaOrder.FutureEvidence.DependentExtension.bodyIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentExtension.bodyIndex

/-- info: 'MinervaOrder.FutureEvidence.DependentExtension.bodyIndex_argument' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentExtension.bodyIndex_argument

/-- info: 'MinervaOrder.FutureEvidence.DependentExtension.bodyIndex_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentExtension.bodyIndex_lift

/-- info: 'MinervaOrder.FutureEvidence.DependentExtension.singletonWitness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentExtension.singletonWitness

/-- info: 'MinervaOrder.FutureEvidence.DependentExtension.singletonWitness_choose' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentExtension.singletonWitness_choose

/-- info: 'MinervaOrder.FutureEvidence.DependentExtension.singletonWitness_body' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentExtension.singletonWitness_body

/-- info: 'MinervaOrder.FutureEvidence.DependentExtension.Body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentExtension.Body

/-- info: 'MinervaOrder.FutureEvidence.DependentExtension.chosenSection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentExtension.chosenSection

/-- info: 'MinervaOrder.FutureEvidence.DependentExtension.chosenMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentExtension.chosenMap

/-- info: 'MinervaOrder.FutureEvidence.DependentExtension.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentExtension.bound

/-- info: 'MinervaOrder.FutureEvidence.DependentExtension.evidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentExtension.evidence

/-- info: 'MinervaOrder.FutureEvidence.DependentExtension.evidence_app' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentExtension.evidence_app

/-- info: 'MinervaOrder.FutureEvidence.DependentExtension.evidence_card' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentExtension.evidence_card

/-- info: 'MinervaOrder.FutureEvidence.DependentExtension.mem_evidence_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentExtension.mem_evidence_iff

/-- info: 'MinervaOrder.FutureEvidence.DependentExtension.extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentExtension.extend

/-- info: 'MinervaOrder.FutureEvidence.DependentExtension.extend_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentExtension.extend_apply

/-- info: 'MinervaOrder.FutureEvidence.DependentExtension.evidence_future' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentExtension.evidence_future

/-- info: 'MinervaOrder.FutureEvidence.DependentExtension.chosenSection_unit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentExtension.chosenSection_unit

/-- info: 'MinervaOrder.FutureEvidence.DependentExtension.chosenMap_unit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentExtension.chosenMap_unit

/-- info: 'MinervaOrder.FutureEvidence.DependentExtension.evidence_unit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentExtension.evidence_unit

/-- info: 'MinervaOrder.FutureEvidence.DependentExtension.evidence_unit_behavior' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentExtension.evidence_unit_behavior

/-- info: 'MinervaOrder.FutureEvidence.DependentExtension.unit_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentExtension.unit_law
