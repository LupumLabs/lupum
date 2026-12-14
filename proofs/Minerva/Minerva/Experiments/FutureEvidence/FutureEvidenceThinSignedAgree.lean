import Minerva.Experiments.FutureEvidence.FutureEvidenceThinSigned
import MinervaOrder.FutureEvidenceOrdinaryAgreement

/-!
# Signed agreement and the bridge of the reindexings

THEOREM. For the canonical positive family `PositiveFamily.constant`, signed E3 holds at every
point and for every negative tail: the signed extension of the constant body is the ordinary
Kleisli extension (`signed_agree_canonical`). For an arbitrary positive family on the constant
family it holds at thin points (`signed_agree`); the thin chart is needed only for a
non-canonical positive family, which can fail off the chart
(`RightUnitPin.bottom_extension_ne_ordinary`).

Setting. A full algebra `X` gives a thin algebra through the inclusion of the thin monad
(`thinOf`). The signed constant family of a world algebra `Q` is the shipped
`constantMotive Θ Q`, the pullback of `Q` along the projection to the worlds. Its positive
family is any `F : PositiveFamily N (constantMotive Θ Q)`; the shipped canonical one,
`PositiveFamily.constant`, has the identity transport. An ordinary value map
`f : values A ⟶ Q.A` gives the signed constant body (`constBody`): at a value with its tail,
`f` at that value. At the empty tail it is the shipped `OrdinaryAgreement.body`
(`constBody_eq`).

Laws.
- `thinOf_reindex` (bridge): the thin algebra of a signed reindexing `Algebra.reindex θ` is
  the thin reindexing `ThinExtension.reindex θ` of the thin algebra. It holds by definition.
  `thinFamily_eq`: `thinFamily P` is `thinOf` of the signed reindexing along `thinPoint`.
- `restrict_constant`: the signed constant family restricts to `ThinExtension.constFamily`
  under `thinPoint`. The two actions agree by `Behavior.extendContext_composition`
  (`restrict_action`). `constHom` is the identity family map between them.
- `chosenMap_canonical`, `signed_agree_canonical`: under the canonical family the chosen
  value of the constant body is `f` at the witness, at every point, so the evidence profile,
  read over the worlds, is the profile mapped by `f`.
- `signed_agree`: `ThinSigned.extend_transport_free`, then `signed_agree_canonical`.
- `signed_agree_const`: the special case of `signed_agree` at the constant tail. Its content
  is the cross-check through the thin `extend`: `signed_extend_eq_thin`, then E6 along
  `constHom`, then `ThinExtension.extend_agree`.

Non-claims.
- Signed E3 is stated for the shipped constant family and the constant body only, as in the
  thin template. For a non-canonical positive family it is pointwise at thin points, not an
  equation of sections on a thin sub-presheaf.
- No source syntax and no Rust twin.

Placement. A research leaf of `Minerva.Experiments.FutureEvidence` after
`FutureEvidenceThinSigned` and the legacy module `MinervaOrder.FutureEvidenceOrdinaryAgreement`;
its namespace is `Minerva.Experiments.FutureEvidence.ThinSignedAgree`.
-/

namespace Minerva.Experiments.FutureEvidence.ThinSignedAgree

open MinervaOrder.FutureEvidence
open CategoryTheory MinervaOrder.FunctorToTypesSlice MinervaOrder.RestrictedEvidence Refinement DependentExtension
  DiscardChart ThinMonad ThinSigned

universe u

variable {C : Type u} [Category.{u} C] {A : C ⥤ Type u}

/-! ## The bridge between the thin and the signed reindexings -/

/-- The thin algebra of a full algebra, through the inclusion of the thin monad. -/
noncomputable abbrev thinOf {K : Type u} [Category.{u} K] (X : Algebra K) :
    ThinExtension.ThinAlgebra K :=
  (Monad.algebraFunctorOfMonadHom (toProfileMonad (C := K))).obj X

/-- The thin family of a signed algebra is its thin algebra, restricted along `thinPoint`. -/
theorem thinFamily_eq (P : Algebra (totalFunctor (unitTail A)).Elements) :
    thinFamily P = thinOf ((Algebra.reindex (thinPoint A)).obj P) := rfl

/-- THEOREM (bridge): the thin algebra of a signed reindexing is the thin reindexing of the
thin algebra. -/
theorem thinOf_reindex {D E : C ⥤ Type u} (θ : D ⟶ E) (X : Algebra E.Elements) :
    thinOf ((Algebra.reindex θ).obj X) = ThinExtension.reindex θ (thinOf X) := rfl

/-- Two algebras with the same carrier and the same action are equal. -/
theorem algebra_eq {K : Type (u + 1)} [Category.{u} K] {T : Monad K} {X Y : Monad.Algebra T}
    (carrier : X.A = Y.A) (action : X.a ≍ Y.a) : X = Y := by
  cases X
  cases Y
  cases carrier
  cases action
  rfl

/-! ## The signed constant family -/

/-- The signed constant body of an ordinary value map: the value map at the argument. -/
def constBody (Θ : (MinervaOrder.FutureEvidence.diagram A).Elements ⥤ Type u)
    (Q : Algebra (ThinExtension.base (C := C)).Elements) (f : ThinExtension.values A ⟶ Q.A) :
    DependentExtension.Body (constantMotive Θ Q) where
  app x := ↾fun _ => f.app (ThinExtension.pt x.1) x.2.1
  naturality x y k := by
    apply ConcreteCategory.hom_ext
    intro t
    let k' := CategoryOfElements.homMk (F := ThinExtension.base (C := C))
      (ThinExtension.pt x.1) (ThinExtension.pt y.1) k.1 rfl
    have natural := f.naturality_apply k' x.2.1
    have value : A.map k.1 x.2.1 = y.2.1 := congrArg Sigma.fst k.property
    change f.app (ThinExtension.pt y.1) (A.map k.1 x.2.1) =
      Q.A.map k' (f.app (ThinExtension.pt x.1) x.2.1) at natural
    rw [value] at natural
    change f.app (ThinExtension.pt y.1) y.2.1 = Q.A.map _ (f.app (ThinExtension.pt x.1) x.2.1)
    rw [natural]
    exact ThinExtension.map_congr_val Q.A _ _ rfl _

/-- At the empty tail, the signed constant body is the shipped `OrdinaryAgreement.body`. -/
theorem constBody_eq (Q : Algebra (ThinExtension.base (C := C)).Elements)
    (f : ThinExtension.values A ⟶ Q.A) :
    constBody (OrdinaryAgreement.emptyTail A) Q f = OrdinaryAgreement.body Q f := rfl

/-- The action of the restricted constant family is the action of the constant thin family. -/
theorem restrict_action (Q : Algebra (ThinExtension.base (C := C)).Elements)
    (z : (thinDiagram A).Elements)
    (R : (thinDiagram (thinFamily (constantMotive (unitTail A) Q)).A).obj z) :
    (thinFamily (constantMotive (unitTail A) Q)).a.app z R =
      (ThinExtension.constFamily A (thinOf Q)).a.app z R := by
  change Q.a.app _ ((R.1.extendContext (thinPoint A)).extendContext
      (baseProjection (unitTail A))) =
    Q.a.app _ (R.1.extendContext (ThinExtension.toBase A))
  exact congrArg (Q.a.app _) (Behavior.extendContext_composition (thinPoint A)
    (baseProjection (unitTail A)) Q.A z R.1)

/-- THEOREM: the signed constant family restricts to the constant thin family. -/
theorem restrict_constant (Q : Algebra (ThinExtension.base (C := C)).Elements) :
    thinFamily (constantMotive (unitTail A) Q) = ThinExtension.constFamily A (thinOf Q) := by
  refine algebra_eq rfl (heq_of_eq ?_)
  ext z R
  exact restrict_action Q z R

/-- The identity family map from the restricted constant family to the constant thin
family. -/
noncomputable def constHom (Q : Algebra (ThinExtension.base (C := C)).Elements) :
    thinFamily (constantMotive (unitTail A) Q) ⟶ ThinExtension.constFamily A (thinOf Q) where
  f := 𝟙 _
  h := by
    ext z R
    change (ThinExtension.constFamily A (thinOf Q)).a.app z ((thinMap (𝟙 _)).app z R) =
      (thinFamily (constantMotive (unitTail A) Q)).a.app z R
    have same : (thinMap (𝟙 (ThinExtension.constFamily A (thinOf Q)).A)).app z R = R :=
      congrArg (fun α => α.app z R) ((thinMonad (C := (thinDiagram A).Elements)).map_id _)
    exact (congrArg _ same).trans (restrict_action Q z R).symm

/-! ## Signed agreement at the constant tail -/

/-- THEOREM (signed E3 at the constant tail): at a thin point, the signed extension of the
constant body is the ordinary Kleisli extension, for every positive family. -/
theorem signed_agree_const (Q : Algebra (ThinExtension.base (C := C)).Elements)
    (F : PositiveFamily (NegativeTail.constant _) (constantMotive (unitTail A) Q))
    (f : ThinExtension.values A ⟶ Q.A) (c : C) (R : (thinDiagram A).obj c) :
    (DependentExtension.extend F (constBody (unitTail A) Q f)).app
        ((CategoryOfElements.map (thinPoint A)).obj ⟨c, R⟩) PUnit.unit =
      (thinOf Q).a.app (ThinExtension.pt c)
        ((thinMap f).app (ThinExtension.pt c) (ThinExtension.lower R)) := by
  have identify := congrArg (fun s => s.app ⟨c, R⟩ PUnit.unit)
    (signed_extend_eq_thin F (constBody (unitTail A) Q f))
  have maps := congrArg (fun s => s.app ⟨c, R⟩ PUnit.unit)
    (ThinExtension.extend_maps A _ _ (constHom Q) (thinBody (constBody (unitTail A) Q f)))
  exact identify.trans (maps.trans (ThinExtension.extend_agree A (thinOf Q) f c R))

/-! ## Signed agreement with a negative tail -/

section Tail

variable {Θ : (MinervaOrder.FutureEvidence.diagram A).Elements ⥤ Type u} {N : NegativeTail Θ}
  {Q : Algebra (ThinExtension.base (C := C)).Elements}

/-- The chosen value of the constant body under the canonical positive family is the value map
at the witness, at every point. -/
theorem chosenMap_canonical (f : ThinExtension.values A ⟶ Q.A) (y : (totalFunctor Θ).Elements)
    (a : (MembershipTransport.generators Θ).obj y) :
    (chosenMap (PositiveFamily.constant N Q) (constBody Θ Q f)).app y a =
      f.app (ThinExtension.pt y.1) a.val := by
  let w : (witnesses Θ).Elements := ⟨y.1, ⟨y.2, a⟩⟩
  have moved := cast_heq (congrArg (fun k => reindex k (constantMotive Θ Q).A)
    (bodyIndex_lift Θ N)) w
      ((constBody Θ Q f).app ((CategoryOfElements.map (bodyIndex Θ N)).obj w) PUnit.unit)
  have index := congrArg (fun k => k.app y.1 w.2) (bodyIndex_argument Θ N)
  exact eq_of_heq (moved.trans (heq_of_eq (congrArg (f.app (ThinExtension.pt y.1)) index)))

/-- THEOREM (signed E3, canonical family): at every point, for every negative tail, the signed
extension of the constant body under the canonical positive family `PositiveFamily.constant`
is the ordinary Kleisli extension. No thinness is used. -/
theorem signed_agree_canonical (f : ThinExtension.values A ⟶ Q.A)
    (x : (totalFunctor Θ).Elements) :
    (DependentExtension.extend (PositiveFamily.constant N Q) (constBody Θ Q f)).app x
        PUnit.unit =
      Q.a.app (ThinExtension.pt x.1)
        ((x.2.1.precompose (c := ThinExtension.pt x.1)
          (CategoryOfElements.π (ThinExtension.base (C := C)))).map f) := by
  rw [extend_apply]
  change Q.a.app _ (((classify (evidence (PositiveFamily.constant N Q)
      (constBody Θ Q f))).app x PUnit.unit).extendContext (baseProjection Θ)) = _
  congr 1
  apply Behavior.ext_mem
  intro y g v
  rw [ThinExtension.mem_extendContext, CurrentGenerated.mem_map_iff]
  let target := ContextLift.target (baseProjection Θ) g
  have endpoint : ∀ w : Q.A.obj ((CategoryOfElements.map (baseProjection Θ)).obj target),
      Q.A.map (ContextLift.endpointIso (baseProjection Θ) g).hom w = w :=
    fun w => eq_of_heq (map_heq Q.A _ HEq.rfl rfl w)
  have current : target.2.1.app (𝟙 target.1) = x.2.1.app g.1 := by
    change x.2.1.app (g.1 ≫ 𝟙 _) = _
    rw [Category.comp_id]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨a, rfl⟩ := (mem_evidence_iff (PositiveFamily.constant N Q) (constBody Θ Q f)
      target w).mp hw
    refine ⟨a.val, current ▸ a.property, ?_⟩
    rw [endpoint, chosenMap_canonical f target a]
    rfl
  · rintro ⟨a, ha, rfl⟩
    have member : a ∈ target.2.1.app (𝟙 target.1) := current.symm ▸ ha
    let a' : (MembershipTransport.generators Θ).obj target := ⟨a, member⟩
    refine ⟨_, (mem_evidence_iff (PositiveFamily.constant N Q) (constBody Θ Q f)
      target _).mpr ⟨a', rfl⟩, ?_⟩
    rw [endpoint, chosenMap_canonical f target a']
    rfl

/-- THEOREM (signed E3 on the thin chart): at a thin point, the signed extension of the
constant body is the ordinary Kleisli extension, for every negative tail and every positive
family. The positive transport has no effect at thin points (`extend_transport_free`), so this
follows from `signed_agree_canonical`. -/
theorem signed_agree (F : PositiveFamily N (constantMotive Θ Q))
    (f : ThinExtension.values A ⟶ Q.A) (x : (totalFunctor Θ).Elements) (thin : Thin x.2.1) :
    (DependentExtension.extend F (constBody Θ Q f)).app x PUnit.unit =
      (thinOf Q).a.app (ThinExtension.pt x.1)
        ((thinMap f).app (ThinExtension.pt x.1) (ThinExtension.lower ⟨x.2.1, thin⟩)) :=
  (extend_transport_free F (PositiveFamily.constant N Q) _ x thin).trans
    (signed_agree_canonical f x)

end Tail

end Minerva.Experiments.FutureEvidence.ThinSignedAgree

/-- info: 'Minerva.Experiments.FutureEvidence.ThinSignedAgree.thinOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinSignedAgree.thinOf

/-- info: 'Minerva.Experiments.FutureEvidence.ThinSignedAgree.thinFamily_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinSignedAgree.thinFamily_eq

/-- info: 'Minerva.Experiments.FutureEvidence.ThinSignedAgree.thinOf_reindex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinSignedAgree.thinOf_reindex

/-- info: 'Minerva.Experiments.FutureEvidence.ThinSignedAgree.algebra_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinSignedAgree.algebra_eq

/-- info: 'Minerva.Experiments.FutureEvidence.ThinSignedAgree.constBody' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinSignedAgree.constBody

/-- info: 'Minerva.Experiments.FutureEvidence.ThinSignedAgree.constBody_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinSignedAgree.constBody_eq

/-- info: 'Minerva.Experiments.FutureEvidence.ThinSignedAgree.restrict_action' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinSignedAgree.restrict_action

/-- info: 'Minerva.Experiments.FutureEvidence.ThinSignedAgree.restrict_constant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinSignedAgree.restrict_constant

/-- info: 'Minerva.Experiments.FutureEvidence.ThinSignedAgree.constHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinSignedAgree.constHom

/-- info: 'Minerva.Experiments.FutureEvidence.ThinSignedAgree.signed_agree_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinSignedAgree.signed_agree_const

/-- info: 'Minerva.Experiments.FutureEvidence.ThinSignedAgree.chosenMap_canonical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinSignedAgree.chosenMap_canonical

/-- info: 'Minerva.Experiments.FutureEvidence.ThinSignedAgree.signed_agree_canonical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinSignedAgree.signed_agree_canonical

/-- info: 'Minerva.Experiments.FutureEvidence.ThinSignedAgree.signed_agree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinSignedAgree.signed_agree
