import MinervaOrder.FutureEvidenceAlgebraicBase

/-!
# Ordinary base change of Kleisli programs

The comparison retains complete future profiles before transporting dependent tails.
-/

namespace MinervaOrder.FutureEvidence.BaseSubstitution

open CategoryTheory FunctorToTypesSlice RestrictedEvidence Refinement

universe u

variable {C : Type u} [Category.{u} C] {D E : C ⥤ Type u} (θ : D ⟶ E)
  {A B : E.Elements ⥤ Type u} (g : A ⟶ FutureEvidence.diagram B)

noncomputable def program : reindex θ A ⟶ FutureEvidence.diagram (reindex θ B) :=
  Functor.whiskerLeft (CategoryOfElements.map θ) g ≫ (FutureEvidence.contextIso θ B).hom

theorem program_unit : program θ (unit A) = unit (reindex θ A) := by
  ext c a
  rfl

theorem kleisli_square :
    Safety.kleisli (program θ g) ≫ (FutureEvidence.contextIso θ B).inv =
      (FutureEvidence.contextIso θ A).inv ≫
        Functor.whiskerLeft (CategoryOfElements.map θ) (Safety.kleisli g) := by
  ext c R
  change Behavior (reindex θ A) c at R
  change ((Safety.kleisli (program θ g)).app c R).extendContext θ =
    (Safety.kleisli g).app _ (R.extendContext θ)
  rw [Safety.kleisli_apply, Safety.kleisli_apply]
  erw [Behavior.extendContext_join]
  have same : program θ g ≫ (FutureEvidence.contextIso θ B).inv =
      Functor.whiskerLeft (CategoryOfElements.map θ) g := by
    simp only [program, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have maps := congrArg (fun α => α.app c R)
    (functor.map_comp (program θ g) (FutureEvidence.contextIso θ B).inv)
  change R.map (program θ g ≫ (FutureEvidence.contextIso θ B).inv) =
    (R.map (program θ g)).map (FutureEvidence.contextIso θ B).inv at maps
  rw [← maps, same]
  exact congrArg Behavior.join (Behavior.extendContext_map θ g R)

theorem native_program :
    native θ A ⋙ CategoryOfElements.map (Safety.kleisli g) =
      CategoryOfElements.map (Safety.kleisli (program θ g)) ⋙ native θ B := by
  change elementsLift (CategoryOfElements.map θ)
      ((FutureEvidence.contextIso θ A).inv ≫
        Functor.whiskerLeft (CategoryOfElements.map θ) (Safety.kleisli g)) =
    elementsLift (CategoryOfElements.map θ)
      (Safety.kleisli (program θ g) ≫ (FutureEvidence.contextIso θ B).inv)
  exact congrArg (elementsLift (CategoryOfElements.map θ)) (kleisli_square θ g).symm

theorem program_identity {A B : D.Elements ⥤ Type u} (g : A ⟶ FutureEvidence.diagram B) :
    program (𝟙 D) g = g := by
  ext c a
  apply Behavior.ext
  intro d f
  rfl

theorem program_composition {G : C ⥤ Type u} (ρ : E ⟶ G)
    {A B : G.Elements ⥤ Type u} (g : A ⟶ FutureEvidence.diagram B) :
    program (θ ≫ ρ) g = program θ (program ρ g) := by
  ext c a
  rfl

theorem program_kleisli {X : E.Elements ⥤ Type u} (h : B ⟶ FutureEvidence.diagram X) :
    program θ (g ≫ Safety.kleisli h) = program θ g ≫ Safety.kleisli (program θ h) := by
  have square : (FutureEvidence.contextIso θ B).hom ≫ Safety.kleisli (program θ h) =
      Functor.whiskerLeft (CategoryOfElements.map θ) (Safety.kleisli h) ≫
        (FutureEvidence.contextIso θ X).hom := by
    apply (cancel_mono (FutureEvidence.contextIso θ X).inv).mp
    erw [Category.assoc, kleisli_square]
    simp [Category.assoc]
  simpa only [program, RestrictedEvidence.reindex, Functor.whiskerLeft_comp, Category.assoc] using
    congrArg (fun k => Functor.whiskerLeft (CategoryOfElements.map θ) g ≫ k) square.symm

theorem kleisli_pairs_square :
    KleisliRefinement.pairs (program θ g) ≫ (Refinement.contextIso θ B).inv =
      (Refinement.contextIso θ A).inv ≫
        Functor.whiskerLeft (CategoryOfElements.map θ) (KleisliRefinement.pairs g) := by
  ext c p
  apply Refinement.ext
  · exact congrArg (fun α => α.app c p.lower) (kleisli_square θ g)
  · exact congrArg (fun α => α.app c p.upper) (kleisli_square θ g)

theorem pairs_program :
    pairs θ A ⋙ CategoryOfElements.map (KleisliRefinement.pairs g) =
      CategoryOfElements.map (KleisliRefinement.pairs (program θ g)) ⋙ pairs θ B := by
  change elementsLift (CategoryOfElements.map θ)
      ((Refinement.contextIso θ A).inv ≫
        Functor.whiskerLeft (CategoryOfElements.map θ) (KleisliRefinement.pairs g)) =
    elementsLift (CategoryOfElements.map θ)
      (KleisliRefinement.pairs (program θ g) ≫ (Refinement.contextIso θ B).inv)
  exact congrArg (elementsLift (CategoryOfElements.map θ)) (kleisli_pairs_square θ g).symm

noncomputable def tailProgram (Θ : (FutureEvidence.diagram B).Elements ⥤ Type u) :
    native θ A ⋙ reindex (Safety.kleisli g) Θ ≅
      reindex (Safety.kleisli (program θ g)) (native θ B ⋙ Θ) :=
  eqToIso (congrArg (fun K => K ⋙ Θ) (native_program θ g))

private theorem family_cast_heq {K : Type u} [Category.{u} K] {X Y : K ⥤ Type u}
    (same : X = Y) (x : K) (v : X.obj x) : (eqToHom same).app x v ≍ v := by
  subst same
  rfl

private theorem transformation_value_heq {K : Type u} [Category.{u} K] {X Y : K ⥤ Type u}
    (α : X ⟶ Y) {x y : K} (same : x = y) {v : X.obj x} {w : X.obj y}
    (value : v ≍ w) : α.app x v ≍ α.app y w := by
  subst same
  cases value
  rfl

noncomputable def negativeProgram {Θ : (FutureEvidence.diagram B).Elements ⥤ Type u}
    (N : NegativeTail Θ) :
    NegativeMap (negativeTail θ (KleisliRefinement.negativeTail g N))
      (KleisliRefinement.negativeTail (program θ g) (negativeTail θ N)) where
  map := (tailProgram θ g Θ).hom
  preserves := by
    ext x δ
    apply eq_of_heq
    exact (transformation_value_heq N.restriction
      (congrArg (fun K => K.obj x) (pairs_program θ g)).symm
      (family_cast_heq (congrArg (fun K => K ⋙ Θ) (native_program θ g)) _ δ)).trans
        (family_cast_heq (congrArg (fun K => K ⋙ Θ) (native_program θ g))
          ((CategoryOfElements.map (lowerProjection (reindex θ A))).obj x)
          (N.restriction.app ((pairs θ A ⋙
            CategoryOfElements.map (KleisliRefinement.pairs g)).obj x) δ)).symm

theorem lift_program (Θ : (FutureEvidence.diagram B).Elements ⥤ Type u) :
    lift θ (reindex (Safety.kleisli g) Θ) ≫
        Functor.whiskerLeft (CategoryOfElements.map θ) (KleisliRefinement.lift g Θ) =
      totalNatTrans (tailProgram θ g Θ).hom ≫
        KleisliRefinement.lift (program θ g) (native θ B ⋙ Θ) ≫ lift θ Θ := by
  apply NatTrans.ext
  funext c
  apply ConcreteCategory.hom_ext
  intro x
  refine Sigma.ext (congrArg (fun α => α.app c x.1) (kleisli_square θ g)).symm ?_
  exact (family_cast_heq (congrArg (fun K => K ⋙ Θ) (native_program θ g)) ⟨c, x.1⟩ x.2).symm

theorem liftPair_program {Θ : (FutureEvidence.diagram B).Elements ⥤ Type u}
    (N : NegativeTail Θ) :
    liftPair θ (reindex (Safety.kleisli g) Θ) ≫
        Functor.whiskerLeft (CategoryOfElements.map θ) (KleisliRefinement.liftPair g Θ) =
      (negativeProgram θ g N).onTail ≫
        KleisliRefinement.liftPair (program θ g) (native θ B ⋙ Θ) ≫ liftPair θ Θ := by
  apply NatTrans.ext
  funext c
  apply ConcreteCategory.hom_ext
  intro x
  refine Sigma.ext (congrArg (fun α => α.app c x.1) (kleisli_pairs_square θ g)).symm ?_
  exact (family_cast_heq
    (congrArg (fun K => K ⋙ Θ) (native_program θ g)) ⟨c, x.1.upper⟩ x.2).symm

noncomputable def motiveProgram (Θ : (FutureEvidence.diagram B).Elements ⥤ Type u) :
    Algebra.reindex (KleisliRefinement.lift g Θ) ⋙ motive θ (reindex (Safety.kleisli g) Θ) ≅
      motive θ Θ ⋙ Algebra.reindex (KleisliRefinement.lift (program θ g) (native θ B ⋙ Θ)) ⋙
        Algebra.reindex (totalNatTrans (tailProgram θ g Θ).hom) :=
  Algebra.liftReindexInterchange θ (lift θ Θ) (lift θ (reindex (Safety.kleisli g) Θ))
    (totalNatTrans (tailProgram θ g Θ).hom)
    (KleisliRefinement.lift (program θ g) (native θ B ⋙ Θ))
    (KleisliRefinement.lift g Θ) (lift_program θ g Θ)

theorem motiveProgram_hom (Θ : (FutureEvidence.diagram B).Elements ⥤ Type u)
    (P : Algebra (totalFunctor Θ).Elements) :
    ((motiveProgram θ g Θ).hom.app P).f =
      eqToHom (congrArg (fun f => elementsLift (CategoryOfElements.map θ) f ⋙ P.A)
        (lift_program θ g Θ)) :=
  Algebra.liftReindexInterchange_hom θ (lift θ Θ) (lift θ (reindex (Safety.kleisli g) Θ))
    (totalNatTrans (tailProgram θ g Θ).hom)
    (KleisliRefinement.lift (program θ g) (native θ B ⋙ Θ))
    (KleisliRefinement.lift g Θ) (lift_program θ g Θ) P

private theorem transport_value_heq {K : Type u} [Category.{u} K] {T : K ⥤ Type u}
    {Ω : (FutureEvidence.diagram T).Elements ⥤ Type u} {M : NegativeTail Ω}
    {P : Algebra (totalFunctor Ω).Elements} (α : PositiveTransport Ω M P)
    {x y : (tailContext Ω).Elements} (same : x = y)
    {v : P.A.obj ((CategoryOfElements.map (smallerTail Ω M)).obj x)}
    {w : P.A.obj ((CategoryOfElements.map (smallerTail Ω M)).obj y)}
    (value : v ≍ w) : α.f.app x v ≍ α.f.app y w := by
  subst same
  cases value
  rfl

private theorem carrier_cast_heq {K : Type u} [Category.{u} K] {X Y : K ⥤ Type u}
    (h : X ⟶ Y) (same : X = Y) (carrier : h = eqToHom same) (x : K) (v : X.obj x) :
    h.app x v ≍ v := by
  rw [carrier]
  exact family_cast_heq same x v

private def positiveMapOfHom {K : Type u} [Category.{u} K] {T : K ⥤ Type u}
    {Ω : (FutureEvidence.diagram T).Elements ⥤ Type u} {M : NegativeTail Ω}
    {P Q : Algebra (totalFunctor Ω).Elements} {F : PositiveFamily M P} {G : PositiveFamily M Q}
    (h : P ⟶ Q)
    (preserves : ∀ (x : (tailContext Ω).Elements)
      (v : P.A.obj ((CategoryOfElements.map (smallerTail Ω M)).obj x)),
      G.transport.f.app x (h.f.app ((CategoryOfElements.map (smallerTail Ω M)).obj x) v) ≍
        h.f.app ((CategoryOfElements.map (largerTail Ω)).obj x) (F.transport.f.app x v)) :
    PositiveMap F G where
  map := h
  preserves := by
    apply Monad.Algebra.Hom.ext
    ext x v
    exact eq_of_heq (preserves x v)

private theorem tail_transport_heq {K : Type u} [Category.{u} K] {T : K ⥤ Type u}
    {Ω Ψ : (FutureEvidence.diagram T).Elements ⥤ Type u}
    {M : NegativeTail Ω} {N : NegativeTail Ψ} (h : NegativeMap M N)
    {P : Algebra (totalFunctor Ψ).Elements} (α : PositiveTransport Ψ N P)
    (x : (tailContext Ω).Elements) (y : (tailContext Ψ).Elements)
    (same : (CategoryOfElements.map h.onTail).obj x = y)
    (v : P.A.obj ((CategoryOfElements.map
      (smallerTail Ω M ≫ totalNatTrans h.map)).obj x))
    (w : P.A.obj ((CategoryOfElements.map (smallerTail Ψ N)).obj y)) (values : v ≍ w) :
    (h.positiveTransport α).f.app x v ≍ α.f.app y w := by
  rw [NegativeMap.positiveTransport_apply]
  exact transport_value_heq α same ((family_cast_heq
    (congrArg (fun f => reindex f P.A) h.smaller_square.symm) x v).trans values)

set_option maxHeartbeats 600000 in
private theorem program_preserves {Θ : (FutureEvidence.diagram B).Elements ⥤ Type u}
    {N : NegativeTail Θ} {P : Algebra (totalFunctor Θ).Elements} (α : PositiveTransport Θ N P)
    (k : elementsLift (CategoryOfElements.map θ) (lift θ (reindex (Safety.kleisli g) Θ)) ⋙
        CategoryOfElements.map (KleisliRefinement.lift g Θ) ⋙ P.A ⟶
      CategoryOfElements.map (totalNatTrans (tailProgram θ g Θ).hom) ⋙
        CategoryOfElements.map (KleisliRefinement.lift (program θ g) (native θ B ⋙ Θ)) ⋙
        elementsLift (CategoryOfElements.map θ) (lift θ Θ) ⋙ P.A)
    (carrier : k = eqToHom (congrArg
      (fun f => elementsLift (CategoryOfElements.map θ) f ⋙ P.A) (lift_program θ g Θ)))
    (x : (tailContext (native θ A ⋙ reindex (Safety.kleisli g) Θ)).Elements)
    (v : (elementsLift (CategoryOfElements.map θ) (lift θ (reindex (Safety.kleisli g) Θ)) ⋙
      CategoryOfElements.map (KleisliRefinement.lift g Θ) ⋙ P.A).obj
        ((CategoryOfElements.map (smallerTail _
          (negativeTail θ (KleisliRefinement.negativeTail g N)))).obj x)) :
    ((negativeProgram θ g N).positiveTransport
      (KleisliRefinement.positiveTransport (program θ g) (positiveTransport θ α))).f.app x
        (k.app ((CategoryOfElements.map (smallerTail _
          (negativeTail θ (KleisliRefinement.negativeTail g N)))).obj x) v) ≍
      k.app ((CategoryOfElements.map (largerTail _)).obj x)
        ((positiveTransport θ (KleisliRefinement.positiveTransport g α)).f.app x v) := by
  let M := negativeProgram θ g N
  let S := (Algebra.reindex (KleisliRefinement.lift (program θ g) (native θ B ⋙ Θ))).obj
    ((motive θ Θ).obj P)
  let z := (CategoryOfElements.map
    (smallerTail _ (negativeTail θ (KleisliRefinement.negativeTail g N)))).obj x
  let z' := (CategoryOfElements.map (largerTail _)).obj x
  let p := (CategoryOfElements.map M.onTail ⋙
    CategoryOfElements.map (KleisliRefinement.liftPair (program θ g) (native θ B ⋙ Θ)) ⋙
    elementsLift (CategoryOfElements.map θ) (liftPair θ Θ)).obj x
  let q := (elementsLift (CategoryOfElements.map θ) (liftPair θ (reindex (Safety.kleisli g) Θ)) ⋙
    CategoryOfElements.map (KleisliRefinement.liftPair g Θ)).obj x
  let v' := (eqToHom (congrArg (fun f => reindex f S.A) M.smaller_square.symm)).app x
    (k.app z v)
  have input : v' ≍ v :=
    (family_cast_heq (congrArg (fun f => reindex f S.A) M.smaller_square.symm) x _).trans
      (carrier_cast_heq k _ carrier z v)
  have same : p = q := (congrArg
    (fun f => (elementsLift (CategoryOfElements.map θ) f).obj x) (liftPair_program θ g N)).symm
  let p₀ := (CategoryOfElements.map M.onTail).obj x
  let p₁ := (CategoryOfElements.map
    (KleisliRefinement.liftPair (program θ g) (native θ B ⋙ Θ))).obj p₀
  let q₀ := (elementsLift (CategoryOfElements.map θ)
    (liftPair θ (reindex (Safety.kleisli g) Θ))).obj x
  have left := tail_transport_heq M
    (KleisliRefinement.positiveTransport (program θ g) (positiveTransport θ α)) x p₀ rfl
    (k.app z v) v' (family_cast_heq
      (congrArg (fun f => reindex f S.A) M.smaller_square.symm) x _).symm
  have left₁ := heq_of_eq
    (KleisliRefinement.positiveTransport_apply (program θ g) (positiveTransport θ α) p₀ v')
  have left₂ := heq_of_eq (positiveTransport_apply θ α p₁ v')
  have middle := transport_value_heq α same input
  have right := carrier_cast_heq k _ carrier z'
    ((positiveTransport θ (KleisliRefinement.positiveTransport g α)).f.app x v)
  have right₁ := heq_of_eq (positiveTransport_apply θ (KleisliRefinement.positiveTransport g α) x v)
  have right₂ := heq_of_eq (KleisliRefinement.positiveTransport_apply g α q₀ v)
  have left' := left.trans left₁
  have left'' := left'.trans left₂
  have left''' := left''.trans middle
  have right' := right.trans right₁
  have right'' := right'.trans right₂
  have agreement := left'''.trans right''.symm
  dsimp only [M, z, z'] at agreement
  exact agreement

noncomputable def positiveProgram {Θ : (FutureEvidence.diagram B).Elements ⥤ Type u}
    {N : NegativeTail Θ} {P : Algebra (totalFunctor Θ).Elements} (F : PositiveFamily N P) :
    PositiveMap (positiveFamily θ (KleisliRefinement.positiveFamily g F))
      ((negativeProgram θ g N).positiveFamily
        (KleisliRefinement.positiveFamily (program θ g) (positiveFamily θ F))) :=
  positiveMapOfHom ((motiveProgram θ g Θ).hom.app P)
    (program_preserves θ g F.transport _ (motiveProgram_hom θ g Θ P))

private theorem section_value_heq {K : Type u} [Category.{u} K] {X : K ⥤ Type u}
    (s : Section X) {x y : K} (same : x = y) : s.app x PUnit.unit ≍ s.app y PUnit.unit := by
  subst same
  rfl

private theorem program_section {Θ : (FutureEvidence.diagram B).Elements ⥤ Type u}
    (N : NegativeTail Θ) {P : Algebra (totalFunctor Θ).Elements} (t : Section P.A)
    (k : elementsLift (CategoryOfElements.map θ) (lift θ (reindex (Safety.kleisli g) Θ)) ⋙
        CategoryOfElements.map (KleisliRefinement.lift g Θ) ⋙ P.A ⟶
      CategoryOfElements.map (totalNatTrans (tailProgram θ g Θ).hom) ⋙
        CategoryOfElements.map (KleisliRefinement.lift (program θ g) (native θ B ⋙ Θ)) ⋙
        elementsLift (CategoryOfElements.map θ) (lift θ Θ) ⋙ P.A)
    (carrier : k = eqToHom (congrArg
      (fun f => elementsLift (CategoryOfElements.map θ) f ⋙ P.A) (lift_program θ g Θ))) :
    AlgebraicSection.pullBase θ (NestedExtension.pulledSection g t) ≫ k =
      AlgebraicSection.pullTail (negativeProgram θ g N)
        (NestedExtension.pulledSection (program θ g) (AlgebraicSection.pullBase θ t)) := by
  ext x v
  cases v
  apply eq_of_heq
  exact (carrier_cast_heq k _ carrier x _).trans
    (section_value_heq t (congrArg (fun f => (elementsLift (CategoryOfElements.map θ) f).obj x)
      (lift_program θ g Θ)))

theorem pullBase_program {Θ : (FutureEvidence.diagram B).Elements ⥤ Type u}
    (N : NegativeTail Θ) {P : Algebra (totalFunctor Θ).Elements} (t : Section P.A) :
    AlgebraicSection.pullBase θ (NestedExtension.pulledSection g t) ≫
        ((motiveProgram θ g Θ).hom.app P).f =
      AlgebraicSection.pullTail (negativeProgram θ g N)
        (NestedExtension.pulledSection (program θ g) (AlgebraicSection.pullBase θ t)) :=
  program_section θ g N t _ (motiveProgram_hom θ g Θ P)

end MinervaOrder.FutureEvidence.BaseSubstitution

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.program' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.program

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.program_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.program_unit

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.kleisli_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.kleisli_square

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.native_program' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.native_program

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.program_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.program_identity

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.program_composition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.program_composition

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.program_kleisli' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.program_kleisli

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.kleisli_pairs_square' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.kleisli_pairs_square

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.pairs_program' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.pairs_program

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.tailProgram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.tailProgram

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.negativeProgram' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.negativeProgram

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.lift_program' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.lift_program

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.liftPair_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.liftPair_program

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.motiveProgram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.motiveProgram

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.motiveProgram_hom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.motiveProgram_hom

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.positiveProgram' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.positiveProgram

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.pullBase_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.pullBase_program
