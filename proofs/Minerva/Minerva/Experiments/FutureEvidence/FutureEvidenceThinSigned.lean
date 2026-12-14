import Minerva.Experiments.FutureEvidence.FutureEvidenceThinUnique
import MinervaOrder.FutureEvidenceDependentExtension
import MinervaOrder.FutureEvidenceDependentExtensionMaps
import MinervaOrder.FutureEvidenceBaseExtension
import MinervaOrder.FutureEvidenceTailSubstitution

/-!
# The thin chart of the signed dependent extension

THEOREM. At the constant tail over the terminal context, the shipped signed extension
`DependentExtension.extend`, restricted to the thin points, is the thin extension of the
restricted family and body (`signed_extend_eq_thin`). For every negative tail, at a thin point
the positive transport has no effect on the signed extension (`extend_transport_free`). Off the
thin chart the transport has an effect: `RightUnitPin.bottom_extension_ne_ordinary` gives two
positive families with different extensions at the nonthin pair profile.

Setting. A point of the signed context is a profile with a tail value. It is thin when its
profile is thin. At the constant one-point tail (`unitTail`), the thin profiles map into the
context (`thinPoint`) and the values map into the singleton context (`valuePoint`). A full
algebra `P` over the context restricts to a thin family (`thinFamily`), and a signed body
restricts to a thin body (`thinBody`).

Laws.
- `tail_diagonal`, `transport_diagonal`: a negative-tail restriction and a positive transport
  along a pair with equal sides act as the identity, up to the cast of the fibre. The proof
  substitutes the equation and then uses `NegativeTail.identity` and `PositiveFamily.identity`.
- `chosenMap_thin`: at a point whose profile is the return of the witness, the chosen value is
  the body value at the body index. The positive transport has no effect on it, in contrast to
  the nonthin pair profile of `RightUnitPin`. `bodyIndex_point`: the body index then lifts to
  the point itself.
- `pure_of_thin`: every future of a thin point with a witness is the return of that witness.
- `extend_transport_free`: from the two items above, for every negative tail.
- `extend_map_thin`: at a thin point the signed extension commutes with every algebra map, not
  only with the positive maps of `extend_map`. This is the all-map E6 at thin points, with a
  negative tail.
- `chosenMap_const`, `signed_extend_eq_thin`: at the constant tail, the chosen value is the
  thin evidence value, so the two extensions agree on the thin points.
- `thin_extend_pull_tail`, `thin_extend_pull_base`: tail substitution along a negative map
  (`TailSubstitution.extend_pull`) and base substitution (`BaseSubstitution.extend_pull`) at
  thin points, for every positive family of the substituted algebra. Tail substitution keeps
  the profile (`pull_tail_profile`).
- `thin_extend_pull_base_const` (Q365 for the thin operator): at the constant tail, the thin
  extension commutes with base substitution. The base substitution of the constant tail and of
  its negative tail is constant (`native_unitTail`, `negativeTail_constant`), and `thinPoint`
  commutes with the base map (`thinPoint_lift`). The proof is `signed_extend_eq_thin` on both
  sides of `BaseSubstitution.extend_pull`.
- `scheme_eq_signed`: with `ThinUnique.eq_extend`, every thin scheme with E1 and E6 gives the
  restricted signed extension on restricted families.

Non-claims.
- The identification with the thin `extend` is at the constant tail over the terminal context
  only. There is no identification over a nontrivial context in the base-substitution setting;
  `thin_extend_pull_base_const` relates two thin extensions, each at the constant tail. With a
  negative tail the thin template has no counterpart; `chosenMap_thin` gives the
  transport-free formula.
- `extend_lawful` applies to `thinFamily P`. The constant family of E3 is the restriction of
  the signed constant family (`ThinSignedAgree.restrict_constant`). The thin Kleisli family of
  E2 is not shown to be a restriction of a signed algebra; its carrier agrees with that of the
  signed Kleisli family only up to `ThinSignedAssoc.kleisli_square`.
- Signed E1 is the shipped global `unit_law` and signed E2 is the shipped global
  `NestedExtension.composition`; this module does not state them again. Signed E3 is
  `ThinSignedAgree.signed_agree_canonical` on all profiles for the canonical family and
  `ThinSignedAgree.signed_agree` at thin points for every positive family.
- The pull laws `thin_extend_pull_tail` and `thin_extend_pull_base` add only the free choice
  of the positive family G to the shipped laws. They need no chart closure: `lift_thin` is a
  side fact, and tail closure is `pull_tail_profile`. No new Beck-Chevalley proof.
- `extend_map_thin` is pointwise at thin points. It is not an equation of sections on a thin
  sub-presheaf.
- No source syntax and no Rust twin.

Placement. A research leaf of `Minerva.Experiments.FutureEvidence` after
`FutureEvidenceThinUnique` and the shipped signed modules of `MinervaOrder`; its namespace is
`Minerva.Experiments.FutureEvidence.ThinSigned`.
-/

namespace Minerva.Experiments.FutureEvidence.ThinSigned

open MinervaOrder.FutureEvidence
open CategoryTheory MinervaOrder.FunctorToTypesSlice MinervaOrder.RestrictedEvidence Refinement DependentExtension
  DiscardChart ThinMonad

universe u

variable {C : Type u} [Category.{u} C] {A : C ⥤ Type u}

/-! ## Casts at the diagonal -/

/-- A cast along an equation of functors keeps the value. -/
theorem cast_heq {E : Type u} [Category.{u} E] {X Y : E ⥤ Type u} (same : X = Y) (e : E)
    (v : X.obj e) : (eqToHom same : X ⟶ Y).app e v ≍ v := by
  subst same
  rfl

/-- A section takes heterogeneously equal values at equal points. -/
theorem value_heq {E : Type u} [Category.{u} E] {X : E ⥤ Type u} (s : Section X) {e e' : E}
    (same : e = e') : s.app e PUnit.unit ≍ s.app e' PUnit.unit := by
  subst same
  rfl

/-- An arrow of elements over an identity between equal points acts as the identity. -/
theorem map_heq {E : Type u} [Category.{u} E] {F : E ⥤ Type u} (G : F.Elements ⥤ Type u)
    {p q : F.Elements} (k : p ⟶ q) (identity : k.1 ≍ 𝟙 p.1) (same : p = q) (v : G.obj p) :
    G.map k v ≍ v := by
  subst same
  obtain rfl : k = 𝟙 p := CategoryOfElements.ext F k (𝟙 p) (eq_of_heq identity)
  exact heq_of_eq (G.map_id_apply p v)

section Tail

variable {Θ : (MinervaOrder.FutureEvidence.diagram A).Elements ⥤ Type u} {N : NegativeTail Θ}
  {P : Algebra (totalFunctor Θ).Elements}

/-- A negative tail restricts along an equal pair as the identity. -/
theorem tail_diagonal (N : NegativeTail Θ) {c : C} {T R : Behavior A c}
    (included : T.Included R) (same : T = R) (δ : Θ.obj ⟨c, R⟩) :
    N.restriction.app ⟨c, ⟨T, R, included⟩⟩ δ ≍ δ := by
  subst same
  exact heq_of_eq (N.identity c T δ)

/-- A positive transport along an equal pair is the identity. -/
theorem transport_diagonal (F : PositiveFamily N P) {c : C} {T R : Behavior A c}
    (included : T.Included R) (same : T = R) (δ : Θ.obj ⟨c, R⟩)
    (v : P.A.obj ((CategoryOfElements.map (smallerTail Θ N)).obj ⟨c, ⟨⟨T, R, included⟩, δ⟩⟩)) :
    F.transport.f.app ⟨c, ⟨⟨T, R, included⟩, δ⟩⟩ v ≍ v := by
  subst same
  exact (PositiveTransport.identity_apply_iff F.transport).mp F.identity ⟨c, ⟨T, δ⟩⟩ v

/-- At a point whose profile is the return of the witness, the chosen value is the body value
at the body index; the transport has no effect (contrast `RightUnitPin`). -/
theorem chosenMap_thin (F : PositiveFamily N P) (b : DependentExtension.Body P)
    (y : (totalFunctor Θ).Elements) (a : (MembershipTransport.generators Θ).obj y)
    (same : Behavior.pure (B := A) (c := y.1) a.val = y.2.1) :
    (chosenMap F b).app y a ≍
      b.app ((CategoryOfElements.map (bodyIndex Θ N)).obj ⟨y.1, ⟨y.2, a⟩⟩) PUnit.unit := by
  let w : (witnesses Θ).Elements := ⟨y.1, ⟨y.2, a⟩⟩
  let v := (eqToHom (congrArg (fun f => reindex f P.A) (bodyIndex_lift Θ N))).app w
    (b.app ((CategoryOfElements.map (bodyIndex Θ N)).obj w) PUnit.unit)
  change F.transport.f.app ((CategoryOfElements.map (choose Θ)).obj w) v ≍ _
  exact (transport_diagonal F _ same y.2.2 v).trans (cast_heq _ w _)

/-- A thin point restricts to a return at every witness of its future. -/
theorem pure_of_thin {x y : (totalFunctor Θ).Elements} (thin : Thin x.2.1) (f : x ⟶ y)
    (a : (MembershipTransport.generators Θ).obj y) :
    Behavior.pure (B := A) (c := y.1) a.val = y.2.1 := by
  have profile : x.2.1.restrict f.1 = y.2.1 := congrArg Sigma.fst f.property
  have member : a.val ∈ y.2.1.app (𝟙 y.1) := a.property
  rw [← profile] at member ⊢
  exact (thin_current_eq_pure _ (Behavior.Sub.restrict thin f.1) a.val member).symm

/-- THEOREM: at a thin point, the positive transport has no effect on the signed extension, for
every negative tail. Off the thin chart it has an effect
(`RightUnitPin.bottom_extension_ne_ordinary`). -/
theorem extend_transport_free (F G : PositiveFamily N P) (b : DependentExtension.Body P)
    (x : (totalFunctor Θ).Elements) (thin : Thin x.2.1) :
    (DependentExtension.extend F b).app x PUnit.unit =
      (DependentExtension.extend G b).app x PUnit.unit := by
  classical
  rw [extend_apply, extend_apply]
  congr 1
  apply Behavior.ext
  intro y f
  change (evidence F b).app y = (evidence G b).app y
  rw [evidence_app, evidence_app]
  apply Finset.image_congr
  intro a _
  exact eq_of_heq ((chosenMap_thin F b y a (pure_of_thin thin f a)).trans
    (chosenMap_thin G b y a (pure_of_thin thin f a)).symm)

/-- A natural map takes heterogeneously equal values at equal points to such values. -/
theorem app_heq {E : Type u} [Category.{u} E] {X Y : E ⥤ Type u} (α : X ⟶ Y) {e e' : E}
    (same : e = e') {v : X.obj e} {v' : X.obj e'} (values : v ≍ v') :
    α.app e v ≍ α.app e' v' := by
  subst same
  obtain rfl := eq_of_heq values
  rfl

/-- At a point whose profile is the return of the witness, the body index lifts to the point. -/
theorem bodyIndex_point (y : (totalFunctor Θ).Elements)
    (a : (MembershipTransport.generators Θ).obj y)
    (same : Behavior.pure (B := A) (c := y.1) a.val = y.2.1) :
    (CategoryOfElements.map (unitLift Θ)).obj
      ((CategoryOfElements.map (bodyIndex Θ N)).obj ⟨y.1, ⟨y.2, a⟩⟩) = y := by
  have lift := congrArg (fun α => (CategoryOfElements.map α).obj
    (⟨y.1, ⟨y.2, a⟩⟩ : (witnesses Θ).Elements)) (bodyIndex_lift Θ N)
  refine lift.trans (Sigma.ext rfl (heq_of_eq (Sigma.ext same ?_)))
  exact tail_diagonal N _ same y.2.2

/-- THEOREM: at a thin point, the signed extension commutes with every algebra map, for every
pair of positive families and every negative tail. -/
theorem extend_map_thin {Q : Algebra (totalFunctor Θ).Elements} (k : P ⟶ Q)
    (F : PositiveFamily N P) (G : PositiveFamily N Q) (b : DependentExtension.Body P)
    (x : (totalFunctor Θ).Elements) (thin : Thin x.2.1) :
    k.f.app x ((DependentExtension.extend F b).app x PUnit.unit) =
      (DependentExtension.extend G (mapBody k b)).app x PUnit.unit := by
  classical
  rw [extend_apply, extend_apply, Algebra.hom_action]
  congr 1
  apply Behavior.ext
  intro y f
  change ((evidence F b).app y).image (k.f.app y) = (evidence G (mapBody k b)).app y
  rw [evidence_app, evidence_app, Finset.image_image]
  apply Finset.image_congr
  intro a _
  have same := pure_of_thin thin f a
  apply eq_of_heq
  exact (app_heq k.f (bodyIndex_point y a same).symm (chosenMap_thin F b y a same)).trans
    (chosenMap_thin G (mapBody k b) y a same).symm

/-- Tail substitution keeps the profile of a point. -/
theorem pull_tail_profile {Ψ : (MinervaOrder.FutureEvidence.diagram A).Elements ⥤ Type u}
    {M : NegativeTail Ψ} (h : NegativeMap N M) (x : (totalFunctor Θ).Elements) :
    ((CategoryOfElements.map (totalNatTrans h.map)).obj x).2.1 = x.2.1 := rfl

/-- THEOREM (tail substitution on the thin chart): at a thin point, the extension after a
negative map is the extension at the image point, for every positive family of the pulled-back
algebra. The image point has the same profile (`pull_tail_profile`). -/
theorem thin_extend_pull_tail {Ψ : (MinervaOrder.FutureEvidence.diagram A).Elements ⥤ Type u}
    {M : NegativeTail Ψ} (h : NegativeMap N M) {Q : Algebra (totalFunctor Ψ).Elements}
    (F : PositiveFamily M Q)
    (G : PositiveFamily N ((Algebra.reindex (totalNatTrans h.map)).obj Q))
    (b : DependentExtension.Body Q) (x : (totalFunctor Θ).Elements) (thin : Thin x.2.1) :
    (DependentExtension.extend G (TailSubstitution.body h b)).app x PUnit.unit =
      (DependentExtension.extend F b).app
        ((CategoryOfElements.map (totalNatTrans h.map)).obj x) PUnit.unit :=
  (extend_transport_free G (h.positiveFamily F) _ x thin).trans
    (congrArg (fun s => s.app x PUnit.unit) (TailSubstitution.extend_pull h F b))

end Tail

section Base

variable {D E : C ⥤ Type u} (θ : D ⟶ E) {B : E.Elements ⥤ Type u}
  {Θ : (MinervaOrder.FutureEvidence.diagram B).Elements ⥤ Type u} {N : NegativeTail Θ}
  {P : Algebra (totalFunctor Θ).Elements}

/-- Base substitution keeps the thin chart: the lifted point of a thin point is thin. -/
theorem lift_thin (x : (totalFunctor (BaseSubstitution.native θ B ⋙ Θ)).Elements)
    (thin : Thin x.2.1) :
    Thin ((elementsLift (CategoryOfElements.map θ) (BaseSubstitution.lift θ Θ)).obj x).2.1 :=
  ThinExtension.thin_extendContext θ x.2.1 thin

/-- THEOREM (base substitution on the thin chart): at a thin point, the extension after a base
substitution is the extension at the lifted point, for every positive family of the substituted
algebra. The lifted point is thin (`lift_thin`). -/
theorem thin_extend_pull_base (F : PositiveFamily N P)
    (G : PositiveFamily (BaseSubstitution.negativeTail θ N) ((BaseSubstitution.motive θ Θ).obj P))
    (b : DependentExtension.Body P)
    (x : (totalFunctor (BaseSubstitution.native θ B ⋙ Θ)).Elements) (thin : Thin x.2.1) :
    (DependentExtension.extend G (BaseSubstitution.body θ b)).app x PUnit.unit =
      (DependentExtension.extend F b).app
        ((elementsLift (CategoryOfElements.map θ) (BaseSubstitution.lift θ Θ)).obj x)
          PUnit.unit :=
  (extend_transport_free G (BaseSubstitution.positiveFamily θ F) _ x thin).trans
    (congrArg (fun s => s.app x PUnit.unit) (BaseSubstitution.extend_pull θ F b))

end Base

/-! ## The constant tail -/

/-- The constant one-point tail. -/
abbrev unitTail (A : C ⥤ Type u) : (MinervaOrder.FutureEvidence.diagram A).Elements ⥤ Type u :=
  CategoryOfElements.π (MinervaOrder.FutureEvidence.diagram A) ⋙ (Functor.const C).obj PUnit.{u + 1}

/-- The thin points in the context of the constant tail. -/
def thinPoint (A : C ⥤ Type u) : thinDiagram A ⟶ totalFunctor (unitTail A) where
  app _ := ↾fun R => ⟨R.1, PUnit.unit⟩
  naturality _ _ _ := rfl

/-- The values in the singleton context of the constant tail. -/
def valuePoint (A : C ⥤ Type u) : A ⟶ singletonContext (unitTail A) where
  app _ := ↾fun a => ⟨a, PUnit.unit⟩
  naturality _ _ _ := rfl

variable {P : Algebra (totalFunctor (unitTail A)).Elements}

/-- The thin family of a full algebra: its restriction to the thin points. -/
noncomputable abbrev thinFamily (P : Algebra (totalFunctor (unitTail A)).Elements) :
    ThinExtension.Family A :=
  ThinExtension.ofFull ((Algebra.reindex (thinPoint A)).obj P)

/-- The thin body of a signed body. -/
def thinBody (b : DependentExtension.Body P) : ThinExtension.Body (thinFamily P) :=
  b.precompose (CategoryOfElements.map (valuePoint A))

/-- At a thin point of the constant tail, the chosen value is the thin evidence value. -/
theorem chosenMap_const (F : PositiveFamily (NegativeTail.constant _) P)
    (b : DependentExtension.Body P) (z : (thinDiagram A).Elements) (a : A.obj z.1)
    (ha : a ∈ z.2.1.app (𝟙 z.1)) (same : z.2 = (thinUnit A).app z.1 a) :
    (chosenMap F b).app ((CategoryOfElements.map (thinPoint A)).obj z) ⟨a, ha⟩ =
      ThinExtension.retValue (thinBody b) z a same := by
  apply eq_of_heq
  let y := (CategoryOfElements.map (thinPoint A)).obj z
  have index : (CategoryOfElements.map (bodyIndex (unitTail A) (NegativeTail.constant _))).obj
      (⟨y.1, ⟨y.2, ⟨a, ha⟩⟩⟩ : (witnesses (unitTail A)).Elements) =
        (CategoryOfElements.map (valuePoint A)).obj ⟨z.1, a⟩ := by
    have argument := congrArg (fun α => α.app y.1 ⟨y.2, ⟨a, ha⟩⟩)
      (bodyIndex_argument (unitTail A) (NegativeTail.constant _))
    exact Sigma.ext rfl (heq_of_eq (Sigma.ext argument
      (Subsingleton.helim (α := PUnit.{u + 1}) (β := PUnit.{u + 1}) rfl _ _)))
  have point : (⟨z.1, (thinUnit A).app z.1 a⟩ : (thinDiagram A).Elements) = z :=
    Sigma.ext rfl (heq_of_eq same.symm)
  refine (chosenMap_thin F b y ⟨a, ha⟩ (congrArg Subtype.val same.symm)).trans
    ((value_heq b index).trans ?_)
  exact (map_heq P.A ((CategoryOfElements.map (thinPoint A)).map
    (ThinExtension.retArrow z a same)) HEq.rfl (congrArg _ point) _).symm

/-- THEOREM: at the constant tail, the signed extension restricted to the thin points is the
thin extension of the restricted family and body. -/
theorem signed_extend_eq_thin (F : PositiveFamily (NegativeTail.constant _) P)
    (b : DependentExtension.Body P) :
    (DependentExtension.extend F b).precompose (CategoryOfElements.map (thinPoint A)) =
      ThinExtension.extend A (thinFamily P) (thinBody b) := by
  apply NatTrans.ext
  funext z
  apply ConcreteCategory.hom_ext
  intro t
  cases t
  change P.a.app ((CategoryOfElements.map (thinPoint A)).obj z)
      ((classify (evidence F b)).app ((CategoryOfElements.map (thinPoint A)).obj z) PUnit.unit) =
    P.a.app ((CategoryOfElements.map (thinPoint A)).obj z)
      ((ThinExtension.evidence (thinBody b) z).extendContext (thinPoint A))
  congr 1
  apply (contextEquiv (thinPoint A) (B := P.A) z).injective
  change _ = ((ThinExtension.evidence (thinBody b) z).extendContext (thinPoint A)).precompose
    (CategoryOfElements.map (thinPoint A))
  rw [Behavior.precompose_extendContext]
  apply Behavior.ext_mem
  intro z' g
  change ∀ v : P.A.obj ((CategoryOfElements.map (thinPoint A)).obj z'),
    v ∈ (evidence F b).app ((CategoryOfElements.map (thinPoint A)).obj z') ↔
      v ∈ (ThinExtension.evidence (thinBody b) z).app g
  intro v
  refine (mem_evidence_iff F b _ v).trans
    (Iff.trans ?_ (ThinExtension.mem_evidence (thinBody b) z g v).symm)
  have current : z'.2.1.app (𝟙 z'.1) = z.2.1.app g.1 := by
    have profile := congrArg (fun R : (thinDiagram A).obj z'.1 => R.1.app (𝟙 z'.1)) g.property
    change z.2.1.app (g.1 ≫ 𝟙 z'.1) = z'.2.1.app (𝟙 z'.1) at profile
    rw [Category.comp_id] at profile
    exact profile.symm
  constructor
  · rintro ⟨⟨a, ha⟩, rfl⟩
    have ha' : a ∈ z.2.1.app g.1 := current ▸ ha
    exact ⟨a, ha', (chosenMap_const F b z' a ha _).symm⟩
  · rintro ⟨a, ha, rfl⟩
    have ha' : a ∈ z'.2.1.app (𝟙 z'.1) := current.symm ▸ ha
    exact ⟨⟨a, ha'⟩, chosenMap_const F b z' a ha' _⟩

/-- THEOREM: at the constant tail, every thin scheme with E1 and E6 gives, on the restricted
family, the signed extension restricted to the thin points. -/
theorem scheme_eq_signed (ext : ThinExtension.Scheme C) (unit : ThinExtension.UnitLaw ext)
    (maps : ThinExtension.MapLaw ext) (F : PositiveFamily (NegativeTail.constant _) P)
    (b : DependentExtension.Body P) :
    ext A (thinFamily P) (thinBody b) =
      (DependentExtension.extend F b).precompose (CategoryOfElements.map (thinPoint A)) := by
  rw [ThinUnique.eq_extend ext unit maps, signed_extend_eq_thin]

/-! ## Base substitution of the thin extension at the constant tail -/

section BaseConst

variable {D E : C ⥤ Type u} (θ : D ⟶ E) {B : E.Elements ⥤ Type u}

/-- The base substitution of the constant tail is the constant tail. -/
theorem native_unitTail :
    BaseSubstitution.native θ B ⋙ unitTail B = unitTail (reindex θ B) := rfl

/-- The base substitution of the constant negative tail is the constant negative tail. -/
theorem negativeTail_constant :
    BaseSubstitution.negativeTail θ
        (NegativeTail.constant ((Functor.const E.Elements).obj PUnit.{u + 1}) :
          NegativeTail (unitTail B)) =
      NegativeTail.constant ((Functor.const D.Elements).obj PUnit.{u + 1}) := rfl

/-- The base substitution of thin points: the lifted thin profile. -/
noncomputable abbrev thinLift :
    (thinDiagram (reindex θ B)).Elements ⥤ (thinDiagram B).Elements :=
  elementsLift (CategoryOfElements.map θ) (ThinExtension.thinContext θ B)

/-- `thinPoint` commutes with the base map. -/
theorem thinPoint_lift (z : (thinDiagram (reindex θ B)).Elements) :
    (elementsLift (CategoryOfElements.map θ) (BaseSubstitution.lift θ (unitTail B))).obj
        ((CategoryOfElements.map (thinPoint (reindex θ B))).obj z) =
      (CategoryOfElements.map (thinPoint B)).obj ((thinLift θ).obj z) := rfl

/-- THEOREM (Q365, base substitution at the constant tail): the thin extension of the
substituted family and body is the thin extension at the lifted thin point. -/
theorem thin_extend_pull_base_const {P : Algebra (totalFunctor (unitTail B)).Elements}
    (F : PositiveFamily (NegativeTail.constant _) P) (b : DependentExtension.Body P)
    (z : (thinDiagram (reindex θ B)).Elements) :
    (ThinExtension.extend (reindex θ B)
        (thinFamily ((BaseSubstitution.motive θ (unitTail B)).obj P))
        (thinBody (BaseSubstitution.body θ b))).app z PUnit.unit =
      (ThinExtension.extend B (thinFamily P) (thinBody b)).app ((thinLift θ).obj z)
        PUnit.unit := by
  have left := congrArg (fun s => s.app z PUnit.unit)
    (signed_extend_eq_thin (A := reindex θ B) (BaseSubstitution.positiveFamily θ F)
      (BaseSubstitution.body θ b))
  have right := congrArg (fun s => s.app ((thinLift θ).obj z) PUnit.unit)
    (signed_extend_eq_thin F b)
  have pull := congrArg (fun s => s.app
    ((CategoryOfElements.map (thinPoint (reindex θ B))).obj z) PUnit.unit)
    (BaseSubstitution.extend_pull θ F b)
  exact left.symm.trans (pull.trans right)

end BaseConst

end Minerva.Experiments.FutureEvidence.ThinSigned

/-- info: 'Minerva.Experiments.FutureEvidence.ThinSigned.cast_heq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinSigned.cast_heq

/-- info: 'Minerva.Experiments.FutureEvidence.ThinSigned.value_heq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinSigned.value_heq

/-- info: 'Minerva.Experiments.FutureEvidence.ThinSigned.map_heq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinSigned.map_heq

/-- info: 'Minerva.Experiments.FutureEvidence.ThinSigned.tail_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinSigned.tail_diagonal

/-- info: 'Minerva.Experiments.FutureEvidence.ThinSigned.transport_diagonal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinSigned.transport_diagonal

/-- info: 'Minerva.Experiments.FutureEvidence.ThinSigned.chosenMap_thin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinSigned.chosenMap_thin

/-- info: 'Minerva.Experiments.FutureEvidence.ThinSigned.pure_of_thin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinSigned.pure_of_thin

/-- info: 'Minerva.Experiments.FutureEvidence.ThinSigned.extend_transport_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinSigned.extend_transport_free

/-- info: 'Minerva.Experiments.FutureEvidence.ThinSigned.app_heq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinSigned.app_heq

/-- info: 'Minerva.Experiments.FutureEvidence.ThinSigned.bodyIndex_point' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinSigned.bodyIndex_point

/-- info: 'Minerva.Experiments.FutureEvidence.ThinSigned.extend_map_thin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinSigned.extend_map_thin

/-- info: 'Minerva.Experiments.FutureEvidence.ThinSigned.thin_extend_pull_tail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinSigned.thin_extend_pull_tail

/-- info: 'Minerva.Experiments.FutureEvidence.ThinSigned.lift_thin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinSigned.lift_thin

/-- info: 'Minerva.Experiments.FutureEvidence.ThinSigned.thin_extend_pull_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinSigned.thin_extend_pull_base

/-- info: 'Minerva.Experiments.FutureEvidence.ThinSigned.unitTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinSigned.unitTail

/-- info: 'Minerva.Experiments.FutureEvidence.ThinSigned.thinPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinSigned.thinPoint

/-- info: 'Minerva.Experiments.FutureEvidence.ThinSigned.valuePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinSigned.valuePoint

/-- info: 'Minerva.Experiments.FutureEvidence.ThinSigned.thinFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinSigned.thinFamily

/-- info: 'Minerva.Experiments.FutureEvidence.ThinSigned.thinBody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinSigned.thinBody

/-- info: 'Minerva.Experiments.FutureEvidence.ThinSigned.chosenMap_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinSigned.chosenMap_const

/-- info: 'Minerva.Experiments.FutureEvidence.ThinSigned.signed_extend_eq_thin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinSigned.signed_extend_eq_thin

/-- info: 'Minerva.Experiments.FutureEvidence.ThinSigned.scheme_eq_signed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinSigned.scheme_eq_signed

/-- info: 'Minerva.Experiments.FutureEvidence.ThinSigned.pull_tail_profile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinSigned.pull_tail_profile

/-- info: 'Minerva.Experiments.FutureEvidence.ThinSigned.native_unitTail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinSigned.native_unitTail

/-- info: 'Minerva.Experiments.FutureEvidence.ThinSigned.negativeTail_constant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinSigned.negativeTail_constant

/-- info: 'Minerva.Experiments.FutureEvidence.ThinSigned.thinLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinSigned.thinLift

/-- info: 'Minerva.Experiments.FutureEvidence.ThinSigned.thinPoint_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinSigned.thinPoint_lift

/-- info: 'Minerva.Experiments.FutureEvidence.ThinSigned.thin_extend_pull_base_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinSigned.thin_extend_pull_base_const
