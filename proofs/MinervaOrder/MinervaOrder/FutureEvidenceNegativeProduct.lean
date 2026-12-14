import MinervaOrder.FutureEvidenceNegativeResult
import MinervaOrder.FutureEvidenceNegativeFamily

/-!
# Negative dependent products over positive arguments

Restriction extends the source argument, evaluates the target function, and
restricts its result. Only the source comprehension square is inverted.
-/

namespace MinervaOrder.FutureEvidence.Refinement.PositiveValueFamily

open CategoryTheory CategoryTheory.Limits FunctorToTypesSlice

universe u

variable {C : Type u} [Category.{u} C] {A : C ⥤ Type u}
  {Θ : (FutureEvidence.diagram A).Elements ⥤ Type u}
  {N : NegativeTail Θ} {D : (totalFunctor Θ).Elements ⥤ Type u}
  (F : PositiveValueFamily N D) {P : Algebra (totalFunctor D).Elements}

noncomputable def negativeProductTransport (ρ : NegativeResultTransport F P) :
    (Algebra.reindex (largerTail Θ)).obj ((Algebra.dependentProduct (totalProjection D)).obj P) ⟶
      (Algebra.reindex (smallerTail Θ N)).obj ((Algebra.dependentProduct (totalProjection D)).obj P) :=
  (Algebra.beckChevalley (totalProjection D) (positiveProjection N D)
    (largerTail Θ) F.target F.target_projection.symm).app P ≫
      (Algebra.dependentProduct (positiveProjection N D)).map ρ ≫
        (Algebra.beckChevalleyIso (positiveSource_isPullback (N := N) (D := D))).inv.app P

theorem negativeProductTransport_family (ρ : NegativeResultTransport F P)
    (x : (tailContext Θ).Elements)
    (b : ((Algebra.dependentProduct (totalProjection D)).obj P).A.obj
      ((CategoryOfElements.map (largerTail Θ)).obj x))
    {y : (positiveContext N D).Elements}
    (f : x ⟶ (CategoryOfElements.map (positiveProjection N D)).obj y) :
    (Algebra.dependentFamilyEquiv (totalProjection D) P.A
      ((CategoryOfElements.map (smallerTail Θ N)).obj x) ((F.negativeProductTransport ρ).f.app x b)).app
        (FunctorToTypesFuturePullback.mapArrow positiveSource_projection.symm f) =
      ρ.f.app y ((Algebra.dependentFamilyEquiv (totalProjection D) P.A
        ((CategoryOfElements.map (largerTail Θ)).obj x) b).app
          (FunctorToTypesFuturePullback.mapArrow F.target_projection.symm f)) := by
  unfold negativeProductTransport
  change (Algebra.dependentFamilyEquiv _ _ _
    (((Algebra.beckChevalleyIso (positiveSource_isPullback (N := N) (D := D))).inv.app P).f.app x _)).app _ = _
  rw [Algebra.beckChevalleyIso_inv_family]
  change (Algebra.dependentFamilyEquiv (positiveProjection N D) _ x
    (((Algebra.valueDependentProduct (positiveProjection N D)).map ρ.f).app x _)).app f = _
  rw [Algebra.dependentFamilyEquiv_map]
  change ρ.f.app y ((Algebra.dependentFamilyEquiv (positiveProjection N D) _ x
    (((Algebra.beckChevalley _ _ _ _ F.target_projection.symm).app P).f.app x b)).app f) = _
  rw [Algebra.beckChevalley_family]

theorem negativeProductTransport_evaluation (ρ : NegativeResultTransport F P)
    (x : (positiveContext N D).Elements)
    (b : ((Algebra.dependentProduct (totalProjection D)).obj P).A.obj
      ((CategoryOfElements.map (largerTail Θ)).obj
        ((CategoryOfElements.map (positiveProjection N D)).obj x))) :
    (Algebra.dependentProductEvaluation (totalProjection D) P.A).app
        ((CategoryOfElements.map (positiveSource N D)).obj x)
        ((F.negativeProductTransport ρ).f.app ((CategoryOfElements.map (positiveProjection N D)).obj x) b) =
      ρ.f.app x ((Algebra.dependentFamilyEquiv (totalProjection D) P.A _ b).app
        (FunctorToTypesFuturePullback.mapArrow F.target_projection.symm (𝟙 _))) := by
  have law := F.negativeProductTransport_family ρ
    ((CategoryOfElements.map (positiveProjection N D)).obj x) b (𝟙 _)
  rw [Algebra.dependentFamilyEquiv_apply] at law
  change (Algebra.dependentProductEvaluation (totalProjection D) P.A).app _
    (((Algebra.valueDependentProduct (totalProjection D)).obj P.A).map (𝟙 _) _) = _ at law
  simpa only [CategoryTheory.Functor.map_id, types_id_apply] using law

private theorem family_value_heq {X Y : (totalFunctor Θ).Elements}
    (source : X = Y) {x y : (totalFunctor D).Elements} (target : x = y)
    {b : ((Algebra.valueDependentProduct (totalProjection D)).obj P.A).obj X}
    {b' : ((Algebra.valueDependentProduct (totalProjection D)).obj P.A).obj Y}
    (values : b ≍ b')
    (f : X ⟶ (CategoryOfElements.map (totalProjection D)).obj x)
    (g : Y ⟶ (CategoryOfElements.map (totalProjection D)).obj y)
    (arrows : f.val ≍ g.val) :
    (Algebra.dependentFamilyEquiv (totalProjection D) P.A X b).app f ≍
      (Algebra.dependentFamilyEquiv (totalProjection D) P.A Y b').app g := by
  subst Y
  subst y
  cases values
  have same : f = g := Subtype.ext (eq_of_heq arrows)
  subst g
  rfl

theorem negativeProductTransport_identity (G : NegativeResultFamily F P)
    (x : (totalFunctor Θ).Elements)
    (v : ((Algebra.dependentProduct (totalProjection D)).obj P).A.obj x) :
    (F.negativeProductTransport G.transport).f.app
        ((CategoryOfElements.map (diagonalTail Θ)).obj x) v ≍ v := by
  let product := (Algebra.dependentProduct (totalProjection D)).obj P
  let w := (F.negativeProductTransport G.transport).f.app
    ((CategoryOfElements.map (diagonalTail Θ)).obj x) v
  have source : (CategoryOfElements.map (diagonalTail Θ ≫ smallerTail Θ N)).obj x = x :=
    congrArg (fun k => (CategoryOfElements.map k).obj x) (diagonalTail_smaller Θ N)
  let w' : product.A.obj x := cast (congrArg product.A.obj source) w
  have values : w ≍ w' := (cast_heq _ _).symm
  have compared : w' = v := by
    apply (Algebra.dependentFamilyEquiv (totalProjection D) P.A x).injective
    apply FutureFamily.ext
    intro y f
    let y' := (CategoryOfElements.map (positiveDiagonal N D)).obj y
    let g : (CategoryOfElements.map (diagonalTail Θ)).obj x ⟶
        (CategoryOfElements.map (positiveProjection N D)).obj y' :=
      (CategoryOfElements.map (diagonalTail Θ)).map f
    let a := (Algebra.dependentFamilyEquiv (totalProjection D) P.A _ v).app
      (FunctorToTypesFuturePullback.mapArrow F.target_projection.symm g)
    have selected := F.negativeProductTransport_family G.transport
      ((CategoryOfElements.map (diagonalTail Θ)).obj x) v g
    have lower : (CategoryOfElements.map (positiveSource N D)).obj y' = y :=
      congrArg (fun k => (CategoryOfElements.map k).obj y) positiveDiagonal_source
    have upper : (CategoryOfElements.map F.target).obj y' = y :=
      congrArg (fun k => (CategoryOfElements.map k).obj y) F.diagonal_target
    have lhs := family_value_heq source lower values
      (FunctorToTypesFuturePullback.mapArrow positiveSource_projection.symm g) f HEq.rfl
    have rhs := family_value_heq (P := P) rfl upper (HEq.refl v)
      (FunctorToTypesFuturePullback.mapArrow F.target_projection.symm g) f HEq.rfl
    exact eq_of_heq (lhs.symm.trans ((heq_of_eq selected).trans
      ((G.identity_apply y a).trans rhs)))
  exact values.trans (heq_of_eq compared)

theorem negativeProductTransport_composition (G : NegativeResultFamily F P)
    (x : (chainTailContext Θ).Elements)
    (v : ((Algebra.dependentProduct (totalProjection D)).obj P).A.obj
      ((CategoryOfElements.map (lastTail Θ ≫ largerTail Θ)).obj x)) :
    (F.negativeProductTransport G.transport).f.app ((CategoryOfElements.map (firstTail Θ N)).obj x)
        ((F.negativeProductTransport G.transport).f.app ((CategoryOfElements.map (lastTail Θ)).obj x) v) ≍
      (F.negativeProductTransport G.transport).f.app ((CategoryOfElements.map (compositeTail Θ)).obj x) v := by
  let product := (Algebra.dependentProduct (totalProjection D)).obj P
  let w := (F.negativeProductTransport G.transport).f.app
    ((CategoryOfElements.map (compositeTail Θ)).obj x) v
  have source : (CategoryOfElements.map (firstTail Θ N ≫ smallerTail Θ N)).obj x =
      (CategoryOfElements.map (compositeTail Θ ≫ smallerTail Θ N)).obj x :=
    congrArg (fun k => (CategoryOfElements.map k).obj x) (chainTail_lower Θ N)
  let w' : product.A.obj ((CategoryOfElements.map (firstTail Θ N ≫ smallerTail Θ N)).obj x) :=
    cast (congrArg product.A.obj source.symm) w
  have values : w' ≍ w := cast_heq _ _
  have compared :
      (F.negativeProductTransport G.transport).f.app ((CategoryOfElements.map (firstTail Θ N)).obj x)
        ((F.negativeProductTransport G.transport).f.app ((CategoryOfElements.map (lastTail Θ)).obj x) v) = w' := by
    apply Algebra.valuePullback_ext
      (Algebra.comprehension_isPullback (firstTail Θ N ≫ smallerTail Θ N) D) P.A x
    intro y f
    let first : (CategoryOfElements.map (firstTail Θ N)).obj x ⟶
        (CategoryOfElements.map (positiveProjection N D)).obj
          ((CategoryOfElements.map (positiveFirst N D)).obj y) :=
      (CategoryOfElements.map (firstTail Θ N)).map f
    let last : (CategoryOfElements.map (lastTail Θ)).obj x ⟶
        (CategoryOfElements.map (positiveProjection N D)).obj
          ((CategoryOfElements.map F.last).obj y) :=
      (CategoryOfElements.map (lastTail Θ)).map f
    let composite : (CategoryOfElements.map (compositeTail Θ)).obj x ⟶
        (CategoryOfElements.map (positiveProjection N D)).obj
          ((CategoryOfElements.map (positiveComposite N D)).obj y) :=
      (CategoryOfElements.map (compositeTail Θ)).map f
    let a := (Algebra.dependentFamilyEquiv (totalProjection D) P.A _ v).app
      (FunctorToTypesFuturePullback.mapArrow F.target_projection.symm last)
    let a' := (Algebra.dependentFamilyEquiv (totalProjection D) P.A _ v).app
      (FunctorToTypesFuturePullback.mapArrow F.target_projection.symm composite)
    have inner := F.negativeProductTransport_family G.transport
      ((CategoryOfElements.map (lastTail Θ)).obj x) v last
    have outer := F.negativeProductTransport_family G.transport
      ((CategoryOfElements.map (firstTail Θ N)).obj x)
      ((F.negativeProductTransport G.transport).f.app ((CategoryOfElements.map (lastTail Θ)).obj x) v) first
    have direct := F.negativeProductTransport_family G.transport
      ((CategoryOfElements.map (compositeTail Θ)).obj x) v composite
    have upper : (CategoryOfElements.map (F.last ≫ F.target)).obj y =
        (CategoryOfElements.map (positiveComposite N D ≫ F.target)).obj y :=
      congrArg (fun k => (CategoryOfElements.map k).obj y) F.chain_upper
    have lower : (CategoryOfElements.map (positiveFirst N D ≫ positiveSource N D)).obj y =
        (CategoryOfElements.map (positiveComposite N D ≫ positiveSource N D)).obj y :=
      congrArg (fun k => (CategoryOfElements.map k).obj y) positiveChain_lower
    have arguments : a ≍ a' := family_value_heq (P := P) rfl upper (HEq.refl v) _ _ HEq.rfl
    have result := family_value_heq source lower values
      (FunctorToTypesFuturePullback.mapArrow positiveSource_projection.symm first)
      (FunctorToTypesFuturePullback.mapArrow positiveSource_projection.symm composite) HEq.rfl
    exact eq_of_heq ((heq_of_eq (outer.trans (congrArg
      (G.transport.f.app ((CategoryOfElements.map (positiveFirst N D)).obj y)) inner))).trans
        ((G.composition_apply y a a' arguments).trans ((heq_of_eq direct).symm.trans result.symm)))
  exact (heq_of_eq compared).trans values

private theorem family_map_heq (B : (totalFunctor Θ).Elements ⥤ Type u)
    {x y z : (totalFunctor Θ).Elements} (same : y = z)
    (f : x ⟶ y) (g : x ⟶ z) (arrows : f.val ≍ g.val) (v : B.obj x) :
    B.map f v ≍ B.map g v := by
  subst z
  have equal : f = g := Subtype.ext (eq_of_heq arrows)
  subst g
  rfl

noncomputable def negativeProduct (G : NegativeResultFamily F P) :
    NegativeFamily N ((Algebra.dependentProduct (totalProjection D)).obj P).A where
  tail := {
    restriction := {
      app x := ↾fun v => ⟨N.restriction.app x v.1,
        (F.negativeProductTransport G.transport).f.app ⟨x.1, ⟨x.2, v.1⟩⟩ v.2⟩
      naturality x y f := by
        apply ConcreteCategory.hom_ext
        rintro ⟨δ, v⟩
        rcases x with ⟨c, p⟩
        rcases y with ⟨d, q⟩
        rcases f with ⟨f, h⟩
        change c ⟶ d at f
        change (diagram A).map f p = q at h
        subst q
        let source : (diagram A).Elements := ⟨c, p⟩
        let target : (diagram A).Elements := ⟨d, (diagram A).map f p⟩
        let k : source ⟶ target := CategoryOfElements.homMk _ _ f rfl
        let sourceTail : (tailContext Θ).Elements := ⟨c, ⟨p, δ⟩⟩
        let targetTail : (tailContext Θ).Elements := ⟨d, (tailContext Θ).map f ⟨p, δ⟩⟩
        let lift : sourceTail ⟶ targetTail := CategoryOfElements.homMk _ _ f rfl
        have context := N.restriction.naturality_apply k δ
        refine Sigma.ext context ?_
        have law := (F.negativeProductTransport G.transport).f.naturality_apply lift v
        let moved : (totalFunctor Θ).Elements :=
          ⟨d, (totalFunctor Θ).map f ((smallerTail Θ N).app c ⟨p, δ⟩)⟩
        have indices : (CategoryOfElements.map (smallerTail Θ N)).obj targetTail = moved :=
          Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq context)))
        let g : (CategoryOfElements.map (smallerTail Θ N)).obj sourceTail ⟶ moved :=
          CategoryOfElements.homMk _ _ f rfl
        exact (heq_of_eq law).trans (family_map_heq
          ((Algebra.dependentProduct (totalProjection D)).obj P).A indices
          ((CategoryOfElements.map (smallerTail Θ N)).map lift) g HEq.rfl _)
    }
    identity c R v := Sigma.ext (N.identity c R v.1)
      (F.negativeProductTransport_identity G ⟨c, ⟨R, v.1⟩⟩ v.2)
    composition c p v := Sigma.ext (N.composition c p v.1)
      (F.negativeProductTransport_composition G ⟨c, ⟨p, v.1⟩⟩ v.2)
  }
  preserves := by ext x v; rfl

theorem negativeProduct_restriction (G : NegativeResultFamily F P) :
    (F.negativeProduct G).restriction = (F.negativeProductTransport G.transport).f := by
  ext x v
  rfl

theorem negativeProductTransport_map {Q : Algebra (totalFunctor D).Elements}
    {G : NegativeResultFamily F P} {H : NegativeResultFamily F Q} (h : NegativeResultMap G H) :
    (Algebra.reindex (largerTail Θ)).map ((Algebra.dependentProduct (totalProjection D)).map h.map) ≫
        F.negativeProductTransport H.transport =
      F.negativeProductTransport G.transport ≫
        (Algebra.reindex (smallerTail Θ N)).map ((Algebra.dependentProduct (totalProjection D)).map h.map) := by
  apply Monad.Algebra.Hom.ext
  ext x v
  change (F.negativeProductTransport H.transport).f.app x
      (((Algebra.valueDependentProduct (totalProjection D)).map h.map.f).app
        ((CategoryOfElements.map (largerTail Θ)).obj x) v) =
    ((Algebra.valueDependentProduct (totalProjection D)).map h.map.f).app
      ((CategoryOfElements.map (smallerTail Θ N)).obj x) ((F.negativeProductTransport G.transport).f.app x v)
  apply Algebra.valuePullback_ext (positiveSource_isPullback (N := N) (D := D)) Q.A x
  intro y f
  rw [negativeProductTransport_family, Algebra.dependentFamilyEquiv_map, Algebra.dependentFamilyEquiv_map]
  change H.transport.f.app y (h.map.f.app _
    ((Algebra.dependentFamilyEquiv (totalProjection D) P.A _ v).app _)) =
      h.map.f.app _ ((Algebra.dependentFamilyEquiv (totalProjection D) P.A _
        ((F.negativeProductTransport G.transport).f.app x v)).app _)
  rw [negativeProductTransport_family]
  exact h.preserves_apply y _

noncomputable def negativeProductMap {Q : Algebra (totalFunctor D).Elements}
    {G : NegativeResultFamily F P} {H : NegativeResultFamily F Q} (h : NegativeResultMap G H) :
    NegativeMap (F.negativeProduct G).tail (F.negativeProduct H).tail where
  map := totalNatTrans (Functor.whiskerLeft (flattenElements Θ)
    ((Algebra.dependentProduct (totalProjection D)).map h.map).f)
  preserves := by
    ext x v
    exact Sigma.ext rfl (heq_of_eq (congrArg (fun k => k.f.app ⟨x.1, ⟨x.2, v.1⟩⟩ v.2)
      (F.negativeProductTransport_map h)))

theorem negativeProductMap_id (G : NegativeResultFamily F P) :
    F.negativeProductMap (NegativeResultMap.id G) = NegativeMap.id (F.negativeProduct G).tail := by
  unfold negativeProductMap NegativeResultMap.id NegativeMap.id
  congr 1
  rw [(Algebra.dependentProduct (totalProjection D)).map_id]
  rfl

theorem negativeProductMap_comp {Q T : Algebra (totalFunctor D).Elements}
    {G : NegativeResultFamily F P} {H : NegativeResultFamily F Q} {I : NegativeResultFamily F T}
    (h : NegativeResultMap G H) (k : NegativeResultMap H I) :
    F.negativeProductMap (NegativeResultMap.comp h k) =
      NegativeMap.comp (F.negativeProductMap h) (F.negativeProductMap k) := by
  unfold negativeProductMap NegativeResultMap.comp NegativeMap.comp
  congr 1
  rw [(Algebra.dependentProduct (totalProjection D)).map_comp]
  rfl

end MinervaOrder.FutureEvidence.Refinement.PositiveValueFamily

/-- info: 'MinervaOrder.FutureEvidence.Refinement.PositiveValueFamily.negativeProductTransport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.PositiveValueFamily.negativeProductTransport

/-- info: 'MinervaOrder.FutureEvidence.Refinement.PositiveValueFamily.negativeProductTransport_family' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.PositiveValueFamily.negativeProductTransport_family

/-- info: 'MinervaOrder.FutureEvidence.Refinement.PositiveValueFamily.negativeProductTransport_evaluation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.PositiveValueFamily.negativeProductTransport_evaluation

/-- info: 'MinervaOrder.FutureEvidence.Refinement.PositiveValueFamily.negativeProductTransport_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.PositiveValueFamily.negativeProductTransport_identity

/-- info: 'MinervaOrder.FutureEvidence.Refinement.PositiveValueFamily.negativeProductTransport_composition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.PositiveValueFamily.negativeProductTransport_composition

/-- info: 'MinervaOrder.FutureEvidence.Refinement.PositiveValueFamily.negativeProduct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.PositiveValueFamily.negativeProduct

/-- info: 'MinervaOrder.FutureEvidence.Refinement.PositiveValueFamily.negativeProduct_restriction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.PositiveValueFamily.negativeProduct_restriction

/-- info: 'MinervaOrder.FutureEvidence.Refinement.PositiveValueFamily.negativeProductTransport_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.PositiveValueFamily.negativeProductTransport_map

/-- info: 'MinervaOrder.FutureEvidence.Refinement.PositiveValueFamily.negativeProductMap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.PositiveValueFamily.negativeProductMap

/-- info: 'MinervaOrder.FutureEvidence.Refinement.PositiveValueFamily.negativeProductMap_id' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.PositiveValueFamily.negativeProductMap_id

/-- info: 'MinervaOrder.FutureEvidence.Refinement.PositiveValueFamily.negativeProductMap_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.PositiveValueFamily.negativeProductMap_comp
