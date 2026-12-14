import MinervaOrder.FutureEvidenceAlgebraicSection
import MinervaOrder.FutureEvidenceTransportChoice

/-!
# Positive natural sections

A section is positive natural when the positive transport carries its value at
the smaller endpoint to its value at the larger endpoint. The empty profile is
below every profile. A positive natural section is therefore fixed by its values
over the empty profile. The one-world Boolean model separates the two judgments:
the dependent extension is an algebraic section there, and it is not a positive
natural section. Signed world movement is functorial. It keeps identity arrows
and it composes.
-/

namespace MinervaOrder.FutureEvidence

open CategoryTheory FunctorToTypesSlice RestrictedEvidence

universe u

variable {C : Type u} [Category.{u} C] {B : C ⥤ Type u}

/-- The empty profile is included in every profile. -/
theorem Behavior.Included.empty {c : C} (R : Behavior B c) :
    (Behavior.empty : Behavior B c).Included R :=
  fun _ _ => Finset.empty_subset _

/-- Restriction along an identity arrow keeps the profile. -/
theorem Behavior.restrict_id {c : C} (R : Behavior B c) : R.restrict (𝟙 c) = R := by
  apply Behavior.ext
  intro d f
  change R.app (𝟙 c ≫ f) = R.app f
  rw [Category.id_comp]

/-- Restriction along a composite arrow is restriction twice. -/
theorem Behavior.restrict_comp {c d e : C} (R : Behavior B c) (f : c ⟶ d) (g : d ⟶ e) :
    (R.restrict f).restrict g = R.restrict (f ≫ g) := by
  apply Behavior.ext
  intro x h
  change R.app (f ≫ g ≫ h) = R.app ((f ≫ g) ≫ h)
  rw [Category.assoc]

namespace Refinement

open FutureEvidence.Refinement DependentExtension

variable {A : C ⥤ Type u} {Θ : (FutureEvidence.diagram A).Elements ⥤ Type u}

/-- Signed movement only reads the bound, so an equal bound gives an equal value. -/
private theorem move_congr (N : NegativeTail Θ) {c e : C} {R : Behavior A c}
    {U : Behavior A e} (k : c ⟶ e) (S : Behavior A e) (same : R.restrict k = S)
    (included : U.Included (R.restrict k)) (bound : U.Included S) (δ : Θ.obj ⟨c, R⟩) :
    N.move R U k included δ =
      N.restriction.app ⟨e, ⟨U, S, bound⟩⟩
        (Θ.map (CategoryOfElements.homMk
          (⟨c, R⟩ : (FutureEvidence.diagram A).Elements) ⟨e, S⟩ k same) δ) := by
  subst same
  rfl

/-- Signed movement along an identity arrow keeps the tail value. -/
theorem NegativeTail.move_id (N : NegativeTail Θ) {c : C} (R : Behavior A c)
    (included : R.Included (R.restrict (𝟙 c))) (δ : Θ.obj ⟨c, R⟩) :
    N.move R R (𝟙 c) included δ = δ := by
  rw [move_congr N (𝟙 c) R (Behavior.restrict_id R) included (Behavior.Included.refl R) δ]
  have arrow : CategoryOfElements.homMk (⟨c, R⟩ : (FutureEvidence.diagram A).Elements)
      ⟨c, R⟩ (𝟙 c) (Behavior.restrict_id R) = 𝟙 _ := rfl
  rw [arrow]
  exact (congrArg (N.restriction.app ⟨c, ⟨R, R, Behavior.Included.refl R⟩⟩)
    (Θ.map_id_apply _ δ)).trans (N.identity c R δ)

/-- Two signed movements agree with the single movement along the composite arrow. -/
theorem NegativeTail.move_comp (N : NegativeTail Θ) {c d e : C} {R : Behavior A c}
    {T : Behavior A d} {U : Behavior A e} (f : c ⟶ d) (g : d ⟶ e)
    (first : T.Included (R.restrict f)) (second : U.Included (T.restrict g))
    (composite : U.Included (R.restrict (f ≫ g))) (δ : Θ.obj ⟨c, R⟩) :
    N.move T U g second (N.move R T f first δ) = N.move R U (f ≫ g) composite δ := by
  have step := N.restriction.naturality_apply
    (CategoryOfElements.homMk (⟨d, (⟨T, R.restrict f, first⟩ : Refinement A d)⟩ :
        (Refinement.diagram A).Elements)
      ⟨e, ⟨T.restrict g, (R.restrict f).restrict g, first.restrict g⟩⟩ g rfl)
    (Θ.map (CategoryOfElements.homMk (⟨c, R⟩ : (FutureEvidence.diagram A).Elements)
      ⟨d, R.restrict f⟩ f rfl) δ)
  have bridge : (reindex (upperProjection A) Θ).map
        (CategoryOfElements.homMk (⟨d, (⟨T, R.restrict f, first⟩ : Refinement A d)⟩ :
            (Refinement.diagram A).Elements)
          ⟨e, ⟨T.restrict g, (R.restrict f).restrict g, first.restrict g⟩⟩ g rfl)
        (Θ.map (CategoryOfElements.homMk (⟨c, R⟩ : (FutureEvidence.diagram A).Elements)
          ⟨d, R.restrict f⟩ f rfl) δ) =
      Θ.map (CategoryOfElements.homMk (⟨c, R⟩ : (FutureEvidence.diagram A).Elements)
        ⟨e, (R.restrict f).restrict g⟩ (f ≫ g) (Behavior.restrict_comp R f g).symm) δ :=
    (Θ.map_comp_apply _ _ δ).symm
  have law := N.composition e
    (⟨U, T.restrict g, (R.restrict f).restrict g, second, first.restrict g⟩ : Chain A e)
    (Θ.map (CategoryOfElements.homMk (⟨c, R⟩ : (FutureEvidence.diagram A).Elements)
      ⟨e, (R.restrict f).restrict g⟩ (f ≫ g) (Behavior.restrict_comp R f g).symm) δ)
  rw [move_congr N (f ≫ g) ((R.restrict f).restrict g) (Behavior.restrict_comp R f g).symm
    composite (second.trans (first.restrict g)) δ]
  exact (congrArg (N.restriction.app ⟨e, ⟨U, T.restrict g, second⟩⟩) step.symm).trans
    ((congrArg (fun u => N.restriction.app ⟨e, ⟨U, T.restrict g, second⟩⟩
      (N.restriction.app ⟨e, ⟨T.restrict g, (R.restrict f).restrict g, first.restrict g⟩⟩ u))
      bridge).trans law)

variable {N : NegativeTail Θ} {P : Algebra (totalFunctor Θ).Elements}

/-- A section is positive natural when transport carries its smaller value to its
larger value at every refinement point. -/
def PositiveNatural (F : PositiveFamily N P) (t : Section P.A) : Prop :=
  ∀ x : (tailContext Θ).Elements,
    F.transport.f.app x
        (t.app ((CategoryOfElements.map (smallerTail Θ N)).obj x) PUnit.unit) =
      t.app ((CategoryOfElements.map (largerTail Θ)).obj x) PUnit.unit

/-- The refinement point that puts the empty profile below the current profile. -/
def emptyPair (x : (totalFunctor Θ).Elements) : (tailContext Θ).Elements :=
  ⟨x.1, ⟨⟨Behavior.empty, x.2.1, Behavior.Included.empty x.2.1⟩, x.2.2⟩⟩

/-- The larger endpoint of the empty refinement point is the original point. -/
theorem emptyPair_larger (x : (totalFunctor Θ).Elements) :
    (CategoryOfElements.map (largerTail Θ)).obj (emptyPair x) = x := rfl

/-- A positive natural section is determined by its values over the empty profile. -/
theorem positiveNatural_determined_by_empty {F : PositiveFamily N P} {t : Section P.A}
    (natural : PositiveNatural F t) (x : (totalFunctor Θ).Elements) :
    t.app x PUnit.unit =
      F.transport.f.app (emptyPair x)
        (t.app ((CategoryOfElements.map (smallerTail Θ N)).obj (emptyPair x)) PUnit.unit) :=
  (natural (emptyPair x)).symm

end Refinement

namespace TransportChoice

open FunctorToTypesSlice RestrictedEvidence Refinement DependentExtension

/-- Over the empty profile the extension has no witness, so its current evidence is empty. -/
theorem empty_extension (c : World) :
    ((extend (positive identityTail) body).app ⟨c, ⟨Behavior.empty, true⟩⟩ PUnit.unit).app
      (𝟙 (basePoint c)) = ∅ := by
  classical
  rw [extension_current]
  change (∅ : Finset Bool).attach.image _ = ∅
  simp

/-- The one-world model separates the two judgments: the dependent extension is an
algebraic section there, and it is not a positive natural section. -/
theorem extend_algebraic_not_positiveNatural :
    AlgebraicSection.Algebraic (positive identityTail) (extend (positive identityTail) body) ∧
      ¬ PositiveNatural (positive identityTail) (extend (positive identityTail) body) := by
  refine ⟨AlgebraicSection.extend_algebraic _ _, ?_⟩
  intro natural
  let c : World := ⟨PUnit.unit⟩
  have law := natural (emptyPair ⟨c, ⟨full c, true⟩⟩)
  change (extend (positive identityTail) body).app ⟨c, ⟨Behavior.empty, true⟩⟩ PUnit.unit =
    (extend (positive identityTail) body).app ⟨c, ⟨full c, true⟩⟩ PUnit.unit at law
  have current := congrArg
    (fun R : Behavior Booleans (basePoint c) => R.app (𝟙 (basePoint c))) law
  rw [empty_extension, identity_extension] at current
  exact (by decide : (∅ : Finset Bool) ≠ {true}) current

end TransportChoice

end MinervaOrder.FutureEvidence

/-- info: 'MinervaOrder.FutureEvidence.Behavior.Included.empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.Included.empty

/-- info: 'MinervaOrder.FutureEvidence.Behavior.restrict_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.restrict_id

/-- info: 'MinervaOrder.FutureEvidence.Behavior.restrict_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.restrict_comp

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeTail.move_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeTail.move_id

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeTail.move_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeTail.move_comp

/-- info: 'MinervaOrder.FutureEvidence.Refinement.PositiveNatural' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.PositiveNatural

/-- info: 'MinervaOrder.FutureEvidence.Refinement.emptyPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.emptyPair

/-- info: 'MinervaOrder.FutureEvidence.Refinement.emptyPair_larger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.emptyPair_larger

/-- info: 'MinervaOrder.FutureEvidence.Refinement.positiveNatural_determined_by_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.positiveNatural_determined_by_empty

/-- info: 'MinervaOrder.FutureEvidence.TransportChoice.empty_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.TransportChoice.empty_extension

/-- info: 'MinervaOrder.FutureEvidence.TransportChoice.extend_algebraic_not_positiveNatural' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.TransportChoice.extend_algebraic_not_positiveNatural
