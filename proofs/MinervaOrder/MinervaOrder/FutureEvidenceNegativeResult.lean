import MinervaOrder.FutureEvidencePositiveComprehension

/-!
# Negative computation results over positive arguments

Result restriction follows the argument's comparison graph backward. The
canonical diagonal and chain equations retain both dependent endpoints.
-/

namespace MinervaOrder.FutureEvidence.Refinement

open CategoryTheory FunctorToTypesSlice

universe u

variable {C : Type u} [Category.{u} C] {A : C ⥤ Type u}
  {Θ : (FutureEvidence.diagram A).Elements ⥤ Type u}
  {N : NegativeTail Θ} {D : (totalFunctor Θ).Elements ⥤ Type u}
  {F : PositiveValueFamily N D} {P : Algebra (totalFunctor D).Elements}

abbrev NegativeResultTransport (F : PositiveValueFamily N D)
    (P : Algebra (totalFunctor D).Elements) :=
  (Algebra.reindex F.target).obj P ⟶ (Algebra.reindex (positiveSource N D)).obj P

noncomputable def NegativeResultTransport.pull (ρ : NegativeResultTransport F P)
    {X : C ⥤ Type u} (f : X ⟶ positiveContext N D) :
    (Algebra.reindex (f ≫ F.target)).obj P ⟶
      (Algebra.reindex (f ≫ positiveSource N D)).obj P :=
  (Algebra.reindexComposition f F.target).hom.app P ≫
    (Algebra.reindex f).map ρ ≫
      (Algebra.reindexComposition f (positiveSource N D)).inv.app P

structure NegativeResultFamily (F : PositiveValueFamily N D)
    (P : Algebra (totalFunctor D).Elements) where
  transport : NegativeResultTransport F P
  identity : transport.pull (positiveDiagonal N D) =
    eqToHom (congrArg (fun f => (Algebra.reindex f).obj P)
      (F.diagonal_target.trans positiveDiagonal_source.symm))
  composition :
    transport.pull F.last ≫
        eqToHom (congrArg (fun f => (Algebra.reindex f).obj P) F.chain_middle.symm) ≫
          transport.pull (positiveFirst N D) =
      eqToHom (congrArg (fun f => (Algebra.reindex f).obj P) F.chain_upper) ≫
        transport.pull (positiveComposite N D) ≫
          eqToHom (congrArg (fun f => (Algebra.reindex f).obj P) positiveChain_lower.symm)

private theorem algebra_cast_heq {K : Type u} [Category.{u} K] {X Y : Algebra K}
    (same : X = Y) (x : K) (v : X.A.obj x) :
    (eqToHom same : X ⟶ Y).f.app x v ≍ v := by
  subst Y
  rfl

theorem NegativeResultFamily.identity_apply (G : NegativeResultFamily F P)
    (x : (totalFunctor D).Elements)
    (v : P.A.obj ((CategoryOfElements.map (positiveDiagonal N D ≫ F.target)).obj x)) :
    G.transport.f.app ((CategoryOfElements.map (positiveDiagonal N D)).obj x) v ≍ v :=
  (heq_of_eq (congrArg (fun k => k.f.app x v) G.identity)).trans
    (algebra_cast_heq (congrArg (fun f => (Algebra.reindex f).obj P)
      (F.diagonal_target.trans positiveDiagonal_source.symm)) x v)

theorem NegativeResultFamily.composition_apply (G : NegativeResultFamily F P)
    (x : (positiveChainContext N D).Elements)
    (v : P.A.obj ((CategoryOfElements.map (F.last ≫ F.target)).obj x))
    (v' : P.A.obj ((CategoryOfElements.map (positiveComposite N D ≫ F.target)).obj x))
    (values : v ≍ v') :
    G.transport.f.app ((CategoryOfElements.map (positiveFirst N D)).obj x)
        (G.transport.f.app ((CategoryOfElements.map F.last).obj x) v) ≍
      G.transport.f.app ((CategoryOfElements.map (positiveComposite N D)).obj x) v' := by
  have law := congrArg (fun k => k.f.app x v) G.composition
  simp only [Monad.Algebra.comp_f, NatTrans.comp_app, types_comp_apply] at law
  have middle (w : P.A.obj ((CategoryOfElements.map (F.last ≫ positiveSource N D)).obj x)) :
      (eqToHom (congrArg (fun f => (Algebra.reindex f).obj P) F.chain_middle.symm)).f.app x w = w :=
    eq_of_heq (algebra_cast_heq
      (congrArg (fun f => (Algebra.reindex f).obj P) F.chain_middle.symm) x w)
  rw [middle] at law
  have upper : (eqToHom (congrArg (fun f => (Algebra.reindex f).obj P)
      F.chain_upper)).f.app x v = v' :=
    eq_of_heq ((algebra_cast_heq
      (congrArg (fun f => (Algebra.reindex f).obj P) F.chain_upper) x v).trans values)
  rw [upper] at law
  exact (heq_of_eq law).trans (algebra_cast_heq
    (congrArg (fun f => (Algebra.reindex f).obj P) positiveChain_lower.symm) x _)

structure NegativeResultMap {Q : Algebra (totalFunctor D).Elements}
    (G : NegativeResultFamily F P) (H : NegativeResultFamily F Q) where
  map : P ⟶ Q
  preserves : (Algebra.reindex F.target).map map ≫ H.transport =
    G.transport ≫ (Algebra.reindex (positiveSource N D)).map map

theorem NegativeResultMap.preserves_apply {Q : Algebra (totalFunctor D).Elements}
    {G : NegativeResultFamily F P} {H : NegativeResultFamily F Q} (h : NegativeResultMap G H)
    (x : (positiveContext N D).Elements)
    (v : P.A.obj ((CategoryOfElements.map F.target).obj x)) :
    H.transport.f.app x (h.map.f.app ((CategoryOfElements.map F.target).obj x) v) =
      h.map.f.app ((CategoryOfElements.map (positiveSource N D)).obj x) (G.transport.f.app x v) :=
  congrArg (fun k => k.f.app x v) h.preserves

noncomputable def NegativeResultMap.id (G : NegativeResultFamily F P) : NegativeResultMap G G where
  map := 𝟙 P
  preserves := by simp

noncomputable def NegativeResultMap.comp {Q T : Algebra (totalFunctor D).Elements}
    {G : NegativeResultFamily F P} {H : NegativeResultFamily F Q} {I : NegativeResultFamily F T}
    (h : NegativeResultMap G H) (k : NegativeResultMap H I) : NegativeResultMap G I where
  map := h.map ≫ k.map
  preserves := by
    apply Monad.Algebra.Hom.ext
    ext x v
    exact (k.preserves_apply x (h.map.f.app ((CategoryOfElements.map F.target).obj x) v)).trans
      (congrArg (k.map.f.app ((CategoryOfElements.map (positiveSource N D)).obj x))
        (h.preserves_apply x v))

noncomputable def NegativeResultFamily.constant (F : PositiveValueFamily N D)
    (Q : Algebra ((Functor.const C).obj PUnit).Elements) :
    NegativeResultFamily F ((Algebra.reindex (totalProjection D ≫ baseProjection Θ)).obj Q) where
  transport :=
    (Algebra.reindexComposition F.target (totalProjection D ≫ baseProjection Θ)).inv.app Q ≫
      (Algebra.reindexComposition (positiveSource N D)
        (totalProjection D ≫ baseProjection Θ)).hom.app Q
  identity := by
    apply Monad.Algebra.Hom.ext
    ext x v
    exact eq_of_heq (algebra_cast_heq _ x v).symm
  composition := by
    apply Monad.Algebra.Hom.ext
    apply NatTrans.ext
    funext x
    apply ConcreteCategory.hom_ext
    intro v
    let P := (Algebra.reindex (totalProjection D ≫ baseProjection Θ)).obj Q
    let middle := congrArg (fun f => (Algebra.reindex f).obj P) F.chain_middle.symm
    let upper := congrArg (fun f => (Algebra.reindex f).obj P) F.chain_upper
    let lower := congrArg (fun f => (Algebra.reindex f).obj P)
      (positiveChain_lower (N := N) (D := D)).symm
    change (eqToHom middle).f.app x v = (eqToHom lower).f.app x ((eqToHom upper).f.app x v)
    exact eq_of_heq ((algebra_cast_heq middle x v).trans
      ((algebra_cast_heq lower x _).trans (algebra_cast_heq upper x v)).symm)

end MinervaOrder.FutureEvidence.Refinement

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeResultTransport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeResultTransport

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeResultTransport.pull' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeResultTransport.pull

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeResultFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeResultFamily

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeResultFamily.identity_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeResultFamily.identity_apply

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeResultFamily.composition_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeResultFamily.composition_apply

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeResultMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeResultMap

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeResultMap.preserves_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeResultMap.preserves_apply

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeResultMap.id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeResultMap.id

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeResultMap.comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeResultMap.comp

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeResultFamily.constant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeResultFamily.constant
