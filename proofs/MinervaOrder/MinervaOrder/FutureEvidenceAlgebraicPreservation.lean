import MinervaOrder.FutureEvidenceAlgebraicSection
import MinervaOrder.FutureEvidenceTailSubstitution

/-!
# Algebraic sections along admitted lifts

Pulling an algebraic section back along an admitted tail map, or along a
Kleisli program map, gives an algebraic section for the induced family. The
tail-substitution law and the changing-motive composition law then follow from
uniqueness: both sides are algebraic and agree on singletons.
-/

namespace MinervaOrder.FutureEvidence.AlgebraicSection

open CategoryTheory FunctorToTypesSlice RestrictedEvidence Refinement DependentExtension

universe u

variable {C : Type u} [Category.{u} C] {A : C ⥤ Type u}

private theorem section_cast {D E : C ⥤ Type u} {θ ρ : D ⟶ E} (same : θ = ρ)
    {X : E.Elements ⥤ Type u} (s : Section X) (x : D.Elements) :
    (eqToHom (congrArg (fun f => reindex f X) same)).app x
        (s.app ((CategoryOfElements.map θ).obj x) PUnit.unit) =
      s.app ((CategoryOfElements.map ρ).obj x) PUnit.unit := by
  subst same
  rfl

section Tail

variable {Θ Ψ : (FutureEvidence.diagram A).Elements ⥤ Type u}
  {N : NegativeTail Θ} {M : NegativeTail Ψ} (h : NegativeMap N M)
  {P : Algebra (totalFunctor Ψ).Elements}

/-- Pull a section back along the total map of an admitted tail map. -/
def pullTail (t : Section P.A) :
    Section ((Algebra.reindex (totalNatTrans h.map)).obj P).A :=
  t.precompose (CategoryOfElements.map (totalNatTrans h.map))

theorem restrict_pullTail (t : Section P.A) :
    restrict (pullTail h t) = TailSubstitution.body h (restrict t) := by
  apply NatTrans.ext
  funext x
  apply ConcreteCategory.hom_ext
  intro u
  cases u
  rfl

theorem along_pullTail_apply (F : PositiveFamily M P) (t : Section P.A)
    (x : (totalFunctor Θ).Elements) (Q : (members Θ).obj x) :
    (along (h.positiveFamily F).transport.f (pullTail h t)).app x Q =
      (along F.transport.f t).app ((CategoryOfElements.map (totalNatTrans h.map)).obj x) Q := by
  change (h.positiveTransport F.transport).f.app (pair x Q)
    ((pullTail h t).app ((CategoryOfElements.map (smallerTail Θ N)).obj (pair x Q))
      PUnit.unit) = _
  rw [NegativeMap.positiveTransport_apply]
  exact congrArg (F.transport.f.app _) (section_cast h.smaller_square.symm t (pair x Q))

theorem pairs_map_pullTail (F : PositiveFamily M P) (t : Section P.A)
    (x : (totalFunctor Θ).Elements) (Z : Behavior (FutureEvidence.diagram A) x.1) :
    ((pairs ((CategoryOfElements.map (totalNatTrans h.map)).obj x) Z).map
        (along F.transport.f t)).precompose (CategoryOfElements.map (totalNatTrans h.map)) =
      (pairs x Z).map (along (h.positiveFamily F).transport.f (pullTail h t)) := by
  classical
  apply Behavior.ext
  intro y f
  change ((pairs x Z).app f).image
      ((along F.transport.f t).app ((CategoryOfElements.map (totalNatTrans h.map)).obj y)) =
    ((pairs x Z).app f).image
      ((along (h.positiveFamily F).transport.f (pullTail h t)).app y)
  exact Finset.image_congr (fun Q _ => (along_pullTail_apply h F t y Q).symm)

/-- Algebraicity is preserved by pullback along an admitted tail map. -/
theorem algebraic_pullTail (F : PositiveFamily M P) {t : Section P.A} (ht : Algebraic F t) :
    Algebraic (h.positiveFamily F) (pullTail h t) := by
  intro x Z joined
  have same := ht ((CategoryOfElements.map (totalNatTrans h.map)).obj x) Z joined
  have flattened : ((Algebra.reindex (totalNatTrans h.map)).obj P).a.app x
      ((pairs x Z).map (along (h.positiveFamily F).transport.f (pullTail h t))) =
    P.a.app ((CategoryOfElements.map (totalNatTrans h.map)).obj x)
      ((pairs ((CategoryOfElements.map (totalNatTrans h.map)).obj x) Z).map
        (along F.transport.f t)) := by
    rw [Algebra.reindex_action, ← pairs_map_pullTail h F t x Z,
      Behavior.extendContext_precompose]
  exact same.trans flattened.symm

/-- S1 through the universal property: both sides are algebraic with the same restriction. -/
theorem extend_pullTail (F : PositiveFamily M P) (b : Body P) :
    extend (h.positiveFamily F) (TailSubstitution.body h b) =
      (extend F b).precompose (CategoryOfElements.map (totalNatTrans h.map)) := by
  have same := algebraic_extend_restrict (h.positiveFamily F)
    (algebraic_pullTail h F (extend_algebraic F b))
  rw [restrict_pullTail, restrict_extend] at same
  exact same

end Tail

section Kleisli

variable {B : C ⥤ Type u} (g : A ⟶ FutureEvidence.diagram B)
  {Θ : (FutureEvidence.diagram B).Elements ⥤ Type u} {N : NegativeTail Θ}
  {P : Algebra (totalFunctor Θ).Elements}

/-- The Kleisli extension is a free-algebra map: it commutes with join. -/
theorem kleisli_join {c : C} (Z : Behavior (FutureEvidence.diagram A) c) :
    (Safety.kleisli g).app c Z.join = (Z.map (Safety.kleisli g)).join :=
  Algebra.hom_action ((Algebra.homEquiv A (monad.free.obj B)).symm g) c Z

theorem along_pullKleisli_apply (F : PositiveFamily N P) (t : Section P.A)
    (x : (totalFunctor (reindex (Safety.kleisli g) Θ)).Elements)
    (Q : (members (reindex (Safety.kleisli g) Θ)).obj x) :
    (along (KleisliRefinement.positiveFamily g F).transport.f
        (NestedExtension.pulledSection g t)).app x Q =
      (along F.transport.f t).app
        ((CategoryOfElements.map (KleisliRefinement.lift g Θ)).obj x)
        ⟨(Safety.kleisli g).app x.1 Q.1, KleisliRefinement.included g Q.2⟩ := rfl

theorem pairs_map_pullKleisli (F : PositiveFamily N P) (t : Section P.A)
    (x : (totalFunctor (reindex (Safety.kleisli g) Θ)).Elements)
    {Z : Behavior (FutureEvidence.diagram A) x.1} (joined : Z.join = x.2.1) :
    ((pairs ((CategoryOfElements.map (KleisliRefinement.lift g Θ)).obj x)
        (Z.map (Safety.kleisli g))).map (along F.transport.f t)).precompose
          (CategoryOfElements.map (KleisliRefinement.lift g Θ)) =
      (pairs x Z).map (along (KleisliRefinement.positiveFamily g F).transport.f
        (NestedExtension.pulledSection g t)) := by
  classical
  apply Behavior.ext
  intro y f
  change ((pairs ((CategoryOfElements.map (KleisliRefinement.lift g Θ)).obj x)
      (Z.map (Safety.kleisli g))).app
        ((CategoryOfElements.map (KleisliRefinement.lift g Θ)).map f)).image
      ((along F.transport.f t).app ((CategoryOfElements.map (KleisliRefinement.lift g Θ)).obj y)) =
    ((pairs x Z).app f).image ((along (KleisliRefinement.positiveFamily g F).transport.f
      (NestedExtension.pulledSection g t)).app y)
  ext v
  constructor
  · intro member
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp member
    have hQ' := (mem_pairs _ _ Q).mp hQ
    change Q.1 ∈ (Z.app f.1).image ((Safety.kleisli g).app y.1) at hQ'
    obtain ⟨Q', hQ'', same⟩ := Finset.mem_image.mp hQ'
    let below : (members (reindex (Safety.kleisli g) Θ)).obj y :=
      ⟨Q', member_included f joined hQ''⟩
    refine Finset.mem_image.mpr ⟨below, (mem_pairs Z f below).mpr hQ'', ?_⟩
    rw [along_pullKleisli_apply]
    exact congrArg ((along F.transport.f t).app _) (Subtype.ext same)
  · intro member
    obtain ⟨below, hbelow, rfl⟩ := Finset.mem_image.mp member
    have hbelow' := (mem_pairs Z f below).mp hbelow
    let lifted : (members Θ).obj ((CategoryOfElements.map (KleisliRefinement.lift g Θ)).obj y) :=
      ⟨(Safety.kleisli g).app y.1 below.1, KleisliRefinement.included g below.2⟩
    refine Finset.mem_image.mpr ⟨lifted, (mem_pairs _ _ lifted).mpr ?_, ?_⟩
    · change (Safety.kleisli g).app y.1 below.1 ∈ (Z.app f.1).image ((Safety.kleisli g).app y.1)
      exact Finset.mem_image.mpr ⟨below.1, hbelow', rfl⟩
    · exact (along_pullKleisli_apply g F t y below).symm

/-- Algebraicity is preserved by pullback along a Kleisli program map. -/
theorem algebraic_pullKleisli (F : PositiveFamily N P) {t : Section P.A} (ht : Algebraic F t) :
    Algebraic (KleisliRefinement.positiveFamily g F) (NestedExtension.pulledSection g t) := by
  intro x Z joined
  have joined' : (Z.map (Safety.kleisli g)).join =
      ((CategoryOfElements.map (KleisliRefinement.lift g Θ)).obj x).2.1 := by
    rw [← kleisli_join, joined]
    rfl
  have same := ht ((CategoryOfElements.map (KleisliRefinement.lift g Θ)).obj x)
    (Z.map (Safety.kleisli g)) joined'
  have flattened : ((Algebra.reindex (KleisliRefinement.lift g Θ)).obj P).a.app x
      ((pairs x Z).map (along (KleisliRefinement.positiveFamily g F).transport.f
        (NestedExtension.pulledSection g t))) =
    P.a.app ((CategoryOfElements.map (KleisliRefinement.lift g Θ)).obj x)
      ((pairs ((CategoryOfElements.map (KleisliRefinement.lift g Θ)).obj x)
        (Z.map (Safety.kleisli g))).map (along F.transport.f t)) := by
    rw [Algebra.reindex_action, ← pairs_map_pullKleisli g F t x joined,
      Behavior.extendContext_precompose]
  exact same.trans flattened.symm

/-- K4 through the universal property: both sides are algebraic with the same restriction. -/
theorem composition_of_algebraic (F : PositiveFamily N P) (b : Body P) :
    extend (KleisliRefinement.positiveFamily g F) (NestedExtension.body g (extend F b)) =
      NestedExtension.pulledSection g (extend F b) :=
  algebraic_extend_restrict (KleisliRefinement.positiveFamily g F)
    (algebraic_pullKleisli g F (extend_algebraic F b))

end Kleisli

end MinervaOrder.FutureEvidence.AlgebraicSection

/-- info: 'MinervaOrder.FutureEvidence.AlgebraicSection.pullTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraicSection.pullTail

/-- info: 'MinervaOrder.FutureEvidence.AlgebraicSection.restrict_pullTail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraicSection.restrict_pullTail

/-- info: 'MinervaOrder.FutureEvidence.AlgebraicSection.along_pullTail_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraicSection.along_pullTail_apply

/-- info: 'MinervaOrder.FutureEvidence.AlgebraicSection.pairs_map_pullTail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraicSection.pairs_map_pullTail

/-- info: 'MinervaOrder.FutureEvidence.AlgebraicSection.algebraic_pullTail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraicSection.algebraic_pullTail

/-- info: 'MinervaOrder.FutureEvidence.AlgebraicSection.extend_pullTail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraicSection.extend_pullTail

/-- info: 'MinervaOrder.FutureEvidence.AlgebraicSection.kleisli_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraicSection.kleisli_join

/-- info: 'MinervaOrder.FutureEvidence.AlgebraicSection.along_pullKleisli_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraicSection.along_pullKleisli_apply

/-- info: 'MinervaOrder.FutureEvidence.AlgebraicSection.pairs_map_pullKleisli' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraicSection.pairs_map_pullKleisli

/-- info: 'MinervaOrder.FutureEvidence.AlgebraicSection.algebraic_pullKleisli' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraicSection.algebraic_pullKleisli

/-- info: 'MinervaOrder.FutureEvidence.AlgebraicSection.composition_of_algebraic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraicSection.composition_of_algebraic
