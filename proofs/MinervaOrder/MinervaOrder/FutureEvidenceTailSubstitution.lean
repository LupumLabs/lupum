import MinervaOrder.FutureEvidenceTailPositive
import MinervaOrder.FutureEvidenceDependentExtension

/-!
# Dependent extension commutes with admitted tail substitution

The negative-map square identifies the singleton call's tail. The induced
positive transport then selects the same native endpoint evidence.
-/

namespace MinervaOrder.FutureEvidence.TailSubstitution

open CategoryTheory FunctorToTypesSlice RestrictedEvidence Refinement DependentExtension

universe u

variable {C : Type u} [Category.{u} C] {A : C ⥤ Type u}
  {Θ Ψ : (FutureEvidence.diagram A).Elements ⥤ Type u}
  {N : NegativeTail Θ} {M : NegativeTail Ψ} (h : NegativeMap N M)

def onSingleton : singletonContext Θ ⟶ singletonContext Ψ :=
  totalNatTrans (Functor.whiskerLeft (CategoryOfElements.map (unit A)) h.map)

theorem singleton_projection :
    onSingleton h ≫ totalProjection (reindex (unit A) Ψ) =
      totalProjection (reindex (unit A) Θ) := rfl

theorem singleton_lift :
    onSingleton h ≫ unitLift Ψ = unitLift Θ ≫ totalNatTrans h.map := rfl

theorem singleton_isPullback : CategoryTheory.IsPullback
    (onSingleton h) (unitLift Θ) (unitLift Ψ) (totalNatTrans h.map) := by
  apply FunctorToTypesFuturePullback.of_pointwise (singleton_lift h)
  intro c
  apply (CategoryTheory.Limits.Types.isPullback_iff _ _ _ _).mpr
  refine ⟨rfl, ?_, ?_⟩
  · rintro ⟨a, δ⟩ ⟨a', δ'⟩ ⟨same, lifted⟩
    have first : a = a' := congrArg Sigma.fst same
    exact Sigma.ext first (Sigma.mk.inj lifted).2
  · rintro ⟨a, ψ⟩ ⟨R, δ⟩ same
    have base : (unit A).app c a = R := congrArg Sigma.fst same
    subst R
    exact ⟨⟨a, δ⟩, Sigma.ext rfl (Sigma.mk.inj same).2.symm, rfl⟩

def onWitnesses : witnesses Θ ⟶ witnesses Ψ :=
  extensionMap (totalNatTrans h.map) (MembershipTransport.generators Ψ)

theorem witnesses_projection :
    onWitnesses h ≫ projection Ψ = projection Θ ≫ totalNatTrans h.map := rfl

theorem witnesses_argument : onWitnesses h ≫ argument Ψ = argument Θ := rfl

theorem witnesses_choose : onWitnesses h ≫ choose Ψ = choose Θ ≫ h.onTail := rfl

theorem bodyIndex_square :
    bodyIndex Θ N ≫ onSingleton h = onWitnesses h ≫ bodyIndex Ψ M := by
  apply (Algebra.comprehension_isPullback (unit A) Ψ).hom_ext
  · erw [Category.assoc, singleton_projection, bodyIndex_argument,
      Category.assoc, bodyIndex_argument]
    rfl
  · change (bodyIndex Θ N ≫ onSingleton h) ≫ unitLift Ψ =
      (onWitnesses h ≫ bodyIndex Ψ M) ≫ unitLift Ψ
    calc
      (bodyIndex Θ N ≫ onSingleton h) ≫ unitLift Ψ =
          (choose Θ ≫ smallerTail Θ N) ≫ totalNatTrans h.map := by
        rw [Category.assoc, singleton_lift, ← Category.assoc, bodyIndex_lift]
      _ = (choose Θ ≫ h.onTail) ≫ smallerTail Ψ M := by
        rw [Category.assoc, ← h.smaller_square, ← Category.assoc]
      _ = onWitnesses h ≫ (choose Ψ ≫ smallerTail Ψ M) := by
        rw [← Category.assoc, witnesses_choose]
      _ = onWitnesses h ≫ (bodyIndex Ψ M ≫ unitLift Ψ) :=
        congrArg (fun f => onWitnesses h ≫ f) (bodyIndex_lift Ψ M).symm
      _ = (onWitnesses h ≫ bodyIndex Ψ M) ≫ unitLift Ψ := (Category.assoc _ _ _).symm

variable {P : Algebra (totalFunctor Ψ).Elements}

def body (b : Body (Θ := Ψ) P) : Body (Θ := Θ) ((Algebra.reindex (totalNatTrans h.map)).obj P) :=
  b.precompose (CategoryOfElements.map (onSingleton.{u} h))

theorem body_id (b : Body P) : body (NegativeMap.id M) b = b := rfl

theorem body_comp {Ω : (FutureEvidence.diagram A).Elements ⥤ Type u}
    {L : NegativeTail Ω} (k : NegativeMap M L)
    {Q : Algebra (totalFunctor Ω).Elements} (b : Body Q) :
    body h (body k b) = body (h.comp k) b := rfl

private theorem family_cast_heq {D : Type u} [Category.{u} D] {X Y : D ⥤ Type u}
    (same : X = Y) (x : D) (v : X.obj x) : (eqToHom same).app x v ≍ v := by
  subst same
  rfl

private theorem section_value_heq {D : Type u} [Category.{u} D] {X : D ⥤ Type u}
    (s : Section X) {x y : D} (same : x = y) : s.app x PUnit.unit ≍ s.app y PUnit.unit := by
  subst same
  rfl

theorem chosenMap_pull (F : PositiveFamily M P) (b : Body P) :
    chosenMap (h.positiveFamily F) (body h b) =
      Functor.whiskerLeft (CategoryOfElements.map (totalNatTrans h.map)) (chosenMap F b) := by
  apply NatTrans.ext
  funext x
  apply ConcreteCategory.hom_ext
  intro a
  let w : (witnesses Θ).Elements := ⟨x.1, ⟨x.2, a⟩⟩
  let w' := (CategoryOfElements.map (onWitnesses h)).obj w
  let p := (CategoryOfElements.map (choose Θ)).obj w
  let v := (eqToHom (congrArg
    (fun f => reindex f ((Algebra.reindex (totalNatTrans h.map)).obj P).A)
    (bodyIndex_lift Θ N))).app w
      ((body h b).app ((CategoryOfElements.map (bodyIndex Θ N)).obj w) PUnit.unit)
  let v' := (eqToHom (congrArg (fun f => reindex f P.A) (bodyIndex_lift Ψ M))).app w'
    (b.app ((CategoryOfElements.map (bodyIndex Ψ M)).obj w') PUnit.unit)
  have moved :
      (eqToHom (congrArg (fun f => reindex f P.A) h.smaller_square.symm)).app p v = v' := by
    apply eq_of_heq
    exact (family_cast_heq
      (congrArg (fun f => reindex f P.A) h.smaller_square.symm) p v).trans
      ((family_cast_heq
        (congrArg (fun f => reindex f ((Algebra.reindex (totalNatTrans h.map)).obj P).A)
          (bodyIndex_lift Θ N)) w _).trans
        ((section_value_heq b
          (congrArg (fun f => (CategoryOfElements.map f).obj w) (bodyIndex_square h))).trans
          (family_cast_heq
            (congrArg (fun f => reindex f P.A) (bodyIndex_lift Ψ M)) w' _).symm))
  change (h.positiveTransport F.transport).f.app p v = F.transport.f.app
    ((CategoryOfElements.map h.onTail).obj p) v'
  rw [NegativeMap.positiveTransport_apply, moved]

theorem evidence_pull (F : PositiveFamily M P) (b : Body P) :
    evidence (h.positiveFamily F) (body h b) = (evidence F b).reindex (totalNatTrans h.map) := by
  unfold evidence
  rw [chosenMap_pull]
  rfl

theorem extend_pull (F : PositiveFamily M P) (b : Body P) :
    extend (h.positiveFamily F) (body h b) =
      (extend F b).precompose (CategoryOfElements.map (totalNatTrans h.map)) := by
  apply NatTrans.ext
  funext x
  apply ConcreteCategory.hom_ext
  intro t
  cases t
  rw [extend_apply, evidence_pull, Algebra.reindex_action]
  change P.a.app ((CategoryOfElements.map (totalNatTrans h.map)).obj x)
    ((((classify (evidence F b)).app ((CategoryOfElements.map (totalNatTrans h.map)).obj x)
      PUnit.unit).precompose (CategoryOfElements.map (totalNatTrans h.map))).extendContext
        (totalNatTrans h.map)) = _
  rw [Behavior.extendContext_precompose]
  rfl

theorem identity (F : PositiveFamily M P) (b : Body P) :
    extend ((NegativeMap.id M).positiveFamily F) (body (NegativeMap.id M) b) ≫
        (Algebra.reindexIdentity.hom.app P).f =
      extend F b := by
  rw [extend_pull]
  rfl

theorem composition {Ω : (FutureEvidence.diagram A).Elements ⥤ Type u}
    {L : NegativeTail Ω} (k : NegativeMap M L)
    {Q : Algebra (totalFunctor Ω).Elements} (F : PositiveFamily L Q) (b : Body Q) :
    extend (h.positiveFamily (k.positiveFamily F)) (body h (body k b)) ≫
        ((Algebra.reindexComposition (totalNatTrans h.map) (totalNatTrans k.map)).inv.app Q).f =
      extend ((h.comp k).positiveFamily F) (body (h.comp k) b) := by
  simp only [extend_pull]
  rfl

end MinervaOrder.FutureEvidence.TailSubstitution

/-- info: 'MinervaOrder.FutureEvidence.TailSubstitution.onSingleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.TailSubstitution.onSingleton
/-- info: 'MinervaOrder.FutureEvidence.TailSubstitution.singleton_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.TailSubstitution.singleton_projection
/-- info: 'MinervaOrder.FutureEvidence.TailSubstitution.singleton_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.TailSubstitution.singleton_lift
/-- info: 'MinervaOrder.FutureEvidence.TailSubstitution.onWitnesses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.TailSubstitution.onWitnesses
/-- info: 'MinervaOrder.FutureEvidence.TailSubstitution.witnesses_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.TailSubstitution.witnesses_projection
/-- info: 'MinervaOrder.FutureEvidence.TailSubstitution.witnesses_argument' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.TailSubstitution.witnesses_argument
/-- info: 'MinervaOrder.FutureEvidence.TailSubstitution.witnesses_choose' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.TailSubstitution.witnesses_choose
/-- info: 'MinervaOrder.FutureEvidence.TailSubstitution.bodyIndex_square' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.TailSubstitution.bodyIndex_square
/-- info: 'MinervaOrder.FutureEvidence.TailSubstitution.body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.TailSubstitution.body
/-- info: 'MinervaOrder.FutureEvidence.TailSubstitution.body_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.TailSubstitution.body_id
/-- info: 'MinervaOrder.FutureEvidence.TailSubstitution.body_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.TailSubstitution.body_comp
/-- info: 'MinervaOrder.FutureEvidence.TailSubstitution.chosenMap_pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.TailSubstitution.chosenMap_pull
/-- info: 'MinervaOrder.FutureEvidence.TailSubstitution.evidence_pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.TailSubstitution.evidence_pull
/-- info: 'MinervaOrder.FutureEvidence.TailSubstitution.extend_pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.TailSubstitution.extend_pull
/-- info: 'MinervaOrder.FutureEvidence.TailSubstitution.identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.TailSubstitution.identity
/-- info: 'MinervaOrder.FutureEvidence.TailSubstitution.composition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.TailSubstitution.composition

/-- info: 'MinervaOrder.FutureEvidence.TailSubstitution.singleton_isPullback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.TailSubstitution.singleton_isPullback
