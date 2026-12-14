import MinervaOrder.FutureEvidenceDependentExtension

/-!
# Canonical constant families agree with the ordinary free adjunction

The singleton context uses an empty active tail. The ordinary base retains
the canonical unit context used by the constant-family constructor.
-/

namespace MinervaOrder.FutureEvidence.OrdinaryAgreement

open CategoryTheory FunctorToTypesSlice RestrictedEvidence Refinement DependentExtension

universe u

variable {C : Type u} [Category.{u} C] (A : C ⥤ Type u)

abbrev base : C ⥤ Type u := (Functor.const C).obj PUnit

def values : (base (C := C)).Elements ⥤ Type u := CategoryOfElements.π base ⋙ A

def emptyTail : (FutureEvidence.diagram A).Elements ⥤ Type u :=
  CategoryOfElements.π (FutureEvidence.diagram A) ⋙ base

def emptyNegativeTail : NegativeTail (emptyTail A) := NegativeTail.constant base

variable {A} (Q : Algebra (base (C := C)).Elements)

def body (f : values A ⟶ Q.A) : Body (constantMotive (emptyTail A) Q) where
  app x := ↾fun _ => f.app ⟨x.1, PUnit.unit⟩ x.2.1
  naturality x y k := by
    apply ConcreteCategory.hom_ext
    intro t
    have moved := f.naturality_apply
      (CategoryOfElements.homMk ⟨x.1, PUnit.unit⟩ ⟨y.1, PUnit.unit⟩ k.val rfl) x.2.1
    have argument := congrArg Sigma.fst k.property
    exact (congrArg (f.app ⟨y.1, PUnit.unit⟩) argument.symm).trans moved

def bodyMap (b : Body (constantMotive (emptyTail A) Q)) : values A ⟶ Q.A where
  app x := match x with
    | ⟨c, PUnit.unit⟩ => ↾fun a => b.app ⟨c, ⟨a, PUnit.unit⟩⟩ PUnit.unit
  naturality x y k := by
    rcases x with ⟨c, ⟨⟩⟩
    rcases y with ⟨d, ⟨⟩⟩
    apply ConcreteCategory.hom_ext
    intro a
    let source : (singletonContext (emptyTail A)).Elements := ⟨c, ⟨a, PUnit.unit⟩⟩
    let target : (singletonContext (emptyTail A)).Elements := ⟨d, ⟨A.map k.val a, PUnit.unit⟩⟩
    exact b.naturality_apply (CategoryOfElements.homMk source target k.val rfl) PUnit.unit

def bodyEquiv : (values A ⟶ Q.A) ≃ Body (constantMotive (emptyTail A) Q) where
  toFun := body Q
  invFun := bodyMap Q
  left_inv f := by
    ext x a
    rcases x with ⟨c, ⟨⟩⟩
    rfl
  right_inv b := by
    ext x t
    rcases x with ⟨c, a, ⟨⟩⟩
    cases t
    rfl

private theorem eqToHom_heq {D : Type u} [Category.{u} D] {X Y : D ⥤ Type u}
    (same : X = Y) (x : D) (v : X.obj x) : (eqToHom same).app x v ≍ v := by
  subst same
  rfl

theorem chosen (f : values A ⟶ Q.A) (x : (totalFunctor (emptyTail A)).Elements)
    (a : (MembershipTransport.generators (emptyTail A)).obj x) :
    (chosenMap (PositiveFamily.constant (emptyNegativeTail A) Q) (body Q f)).app x a =
      f.app ⟨x.1, PUnit.unit⟩ a.val := by
  let w : (witnesses (emptyTail A)).Elements := ⟨x.1, ⟨x.2, a⟩⟩
  let y := (CategoryOfElements.map (bodyIndex (emptyTail A) (emptyNegativeTail A))).obj w
  let v := (body Q f).app y PUnit.unit
  have moved := eqToHom_heq
    (congrArg (fun k => reindex k (constantMotive (emptyTail A) Q).A)
      (bodyIndex_lift (emptyTail A) (emptyNegativeTail A))) w v
  have index := congrArg (fun k => k.app x.1 w.2)
    (bodyIndex_argument (emptyTail A) (emptyNegativeTail A))
  exact eq_of_heq (moved.trans (heq_of_eq (congrArg (f.app ⟨x.1, PUnit.unit⟩) index)))

theorem evidence_eq (f : values A ⟶ Q.A) :
    evidence (PositiveFamily.constant (emptyNegativeTail A) Q) (body Q f) =
      (bound (Θ := emptyTail A)).map
        (Functor.whiskerLeft (CategoryOfElements.map (baseProjection (emptyTail A))) f) := by
  classical
  apply Computation.ext
  intro x
  rw [evidence_app]
  ext v
  change v ∈ (x.2.1.app (𝟙 x.1)).attach.image
      ((chosenMap (PositiveFamily.constant (emptyNegativeTail A) Q) (body Q f)).app x) ↔
    v ∈ (x.2.1.app (𝟙 x.1)).image (f.app ⟨x.1, PUnit.unit⟩)
  constructor
  · intro member
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp member
    exact Finset.mem_image.mpr ⟨a.val, a.property, (chosen Q f x a).symm⟩
  · intro member
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp member
    exact Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_attach _ _, chosen Q f x ⟨a, ha⟩⟩

variable (A)

noncomputable def input :
    Section (reindex (baseProjection (emptyTail A)) (FutureEvidence.diagram (values A))) :=
  classify (bound (Θ := emptyTail A)) ≫ (contextIso (baseProjection (emptyTail A)) (values A)).inv

theorem input_apply (x : (totalFunctor (emptyTail A)).Elements) :
    (input A).app x PUnit.unit =
      x.2.1.precompose (c := ⟨x.1, PUnit.unit⟩) (CategoryOfElements.π base) := by
  apply (contextEquiv (baseProjection (emptyTail A)) (B := values A) x).injective
  change (((classify (bound (Θ := emptyTail A))).app x PUnit.unit).extendContext
      (B := values A) (c := x) (baseProjection (emptyTail A))).precompose
        (c := x) (CategoryOfElements.map (baseProjection (emptyTail A))) = _
  rw [Behavior.precompose_extendContext]
  apply Behavior.ext
  intro y k
  exact Membership.native_component
    ((CategoryOfElements.map (totalProjection (emptyTail A))).obj x)
    ((CategoryOfElements.map (totalProjection (emptyTail A))).obj y)
    ((CategoryOfElements.map (totalProjection (emptyTail A))).map k)

variable {A}

noncomputable def ordinary (f : values A ⟶ Q.A) : Section (constantMotive (emptyTail A) Q).A :=
  input A ≫ Functor.whiskerLeft (CategoryOfElements.map (baseProjection (emptyTail A)))
    (((Algebra.homEquiv (values A) Q).symm f).f)

theorem ordinary_apply (f : values A ⟶ Q.A) (x : (totalFunctor (emptyTail A)).Elements) :
    (ordinary Q f).app x PUnit.unit =
      Q.a.app ⟨x.1, PUnit.unit⟩
        ((x.2.1.precompose (c := ⟨x.1, PUnit.unit⟩) (CategoryOfElements.π base)).map f) := by
  change ((Algebra.homEquiv (values A) Q).symm f).f.app ⟨x.1, PUnit.unit⟩
    ((input A).app x PUnit.unit) = _
  rw [Algebra.homEquiv_symm_apply, input_apply]
  rfl

theorem agreement (f : values A ⟶ Q.A) :
    extend (PositiveFamily.constant (emptyNegativeTail A) Q) (body Q f) = ordinary Q f := by
  apply NatTrans.ext
  funext x
  apply ConcreteCategory.hom_ext
  intro t
  cases t
  rw [extend_apply, evidence_eq]
  change Q.a.app _
      ((((classify (bound (Θ := emptyTail A))).app x PUnit.unit).map
        (Functor.whiskerLeft (CategoryOfElements.map (baseProjection (emptyTail A))) f)).extendContext
          (baseProjection (emptyTail A))) = _
  rw [Behavior.extendContext_map]
  unfold ordinary
  rw [Algebra.homEquiv_symm_apply]
  rfl

theorem agreement_apply (f : values A ⟶ Q.A) (x : (totalFunctor (emptyTail A)).Elements) :
    (extend (PositiveFamily.constant (emptyNegativeTail A) Q) (body Q f)).app x PUnit.unit =
      Q.a.app ⟨x.1, PUnit.unit⟩
        ((x.2.1.precompose (c := ⟨x.1, PUnit.unit⟩) (CategoryOfElements.π base)).map f) :=
  (congrArg (fun s => s.app x PUnit.unit) (agreement Q f)).trans (ordinary_apply Q f x)

end MinervaOrder.FutureEvidence.OrdinaryAgreement

/-- info: 'MinervaOrder.FutureEvidence.OrdinaryAgreement.base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.OrdinaryAgreement.base

/-- info: 'MinervaOrder.FutureEvidence.OrdinaryAgreement.values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.OrdinaryAgreement.values

/-- info: 'MinervaOrder.FutureEvidence.OrdinaryAgreement.emptyTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.OrdinaryAgreement.emptyTail

/-- info: 'MinervaOrder.FutureEvidence.OrdinaryAgreement.emptyNegativeTail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.OrdinaryAgreement.emptyNegativeTail

/-- info: 'MinervaOrder.FutureEvidence.OrdinaryAgreement.body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.OrdinaryAgreement.body

/-- info: 'MinervaOrder.FutureEvidence.OrdinaryAgreement.bodyMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.OrdinaryAgreement.bodyMap

/-- info: 'MinervaOrder.FutureEvidence.OrdinaryAgreement.bodyEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.OrdinaryAgreement.bodyEquiv

/-- info: 'MinervaOrder.FutureEvidence.OrdinaryAgreement.chosen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.OrdinaryAgreement.chosen

/-- info: 'MinervaOrder.FutureEvidence.OrdinaryAgreement.evidence_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.OrdinaryAgreement.evidence_eq

/-- info: 'MinervaOrder.FutureEvidence.OrdinaryAgreement.input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.OrdinaryAgreement.input

/-- info: 'MinervaOrder.FutureEvidence.OrdinaryAgreement.input_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.OrdinaryAgreement.input_apply

/-- info: 'MinervaOrder.FutureEvidence.OrdinaryAgreement.ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.OrdinaryAgreement.ordinary

/-- info: 'MinervaOrder.FutureEvidence.OrdinaryAgreement.ordinary_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.OrdinaryAgreement.ordinary_apply

/-- info: 'MinervaOrder.FutureEvidence.OrdinaryAgreement.agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.OrdinaryAgreement.agreement

/-- info: 'MinervaOrder.FutureEvidence.OrdinaryAgreement.agreement_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.OrdinaryAgreement.agreement_apply
