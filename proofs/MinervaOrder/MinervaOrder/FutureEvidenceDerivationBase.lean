import MinervaOrder.FutureEvidenceDerivation
import MinervaOrder.FutureEvidenceBaseTail
import MinervaOrder.FutureEvidenceBaseProgram

/-!
# Ordinary base change of certified derivations

Base change transforms every constructor of a derivation. It commutes with a
supplied body and with a compatible motive map on the nose. It commutes with an
admitted tail substitution and with a Kleisli program pullback only up to the
shipped comparison isomorphisms of motives, `motiveTail` and `motiveProgram`.
The transformed derivation therefore carries administrative nodes:

* a tail node becomes a tail node under one comparison map;
* a program node becomes a program node under one tail node and one comparison
  map.

So base change does not preserve the shape of a derivation. It preserves the
shape up to an explicit administrative expansion, `baseShape`, and the erasure
of administrative nodes is not the identity. The interpretation square holds at
the actual reindexed algebra carriers: the interpretation of the transformed
derivation is the base change of the interpretation.

A positive map with an invertible motive map has an inverse positive map. The
administrative nodes use that inverse; no backward transport rule is added to
the signature.

Identity and composition coherence hold on interpretations, through the shipped
identity and composition comparisons of motives. They do not hold as equations
of derivation trees: two successive base changes insert two layers of
administrative nodes, and one base change along the composite inserts one.

Boundary: no normalization that fuses administrative nodes is defined.
-/

namespace MinervaOrder.FutureEvidence

open CategoryTheory FunctorToTypesSlice RestrictedEvidence Refinement DependentExtension

universe u

variable {C : Type u} [Category.{u} C]

/-- A positive map with an invertible motive map has an inverse positive map. -/
noncomputable def Refinement.PositiveMap.symmOfIso {K : Type u} [Category.{u} K] {T : K ⥤ Type u}
    {Ω : (FutureEvidence.diagram T).Elements ⥤ Type u} {M : NegativeTail Ω}
    {P Q : Algebra (totalFunctor Ω).Elements} {F : PositiveFamily M P} {G : PositiveFamily M Q}
    (k : PositiveMap F G) (e : P ≅ Q) (same : e.hom = k.map) : PositiveMap G F where
  map := e.inv
  preserves := by
    have key := k.preserves
    rw [← same] at key
    refine (((Algebra.reindex (smallerTail Ω M)).mapIso e).inv_comp_eq).mpr ?_
    rw [← Category.assoc]
    exact (((Algebra.reindex (largerTail Ω)).mapIso e).eq_comp_inv).mpr key.symm

/-- The shape of a derivation: its constructors, without their certificates. -/
inductive DerivationShape where
  | body
  | map (source : DerivationShape)
  | tail (source : DerivationShape)
  | program (source : DerivationShape)
  deriving DecidableEq

namespace DerivationShape

/-- The administrative expansion of a shape under base change. -/
def baseShape : DerivationShape → DerivationShape
  | body => body
  | map source => map (baseShape source)
  | tail source => map (tail (baseShape source))
  | program source => map (tail (program (baseShape source)))

/-- The number of tail and program nodes: the nodes that base change expands. -/
def expanding : DerivationShape → Nat
  | body => 0
  | map source => expanding source
  | tail source => expanding source + 1
  | program source => expanding source + 1

/-- The number of nodes. -/
def size : DerivationShape → Nat
  | body => 1
  | map source => size source + 1
  | tail source => size source + 1
  | program source => size source + 1

/-- The administrative expansion adds one node for every tail node and two for every program
node, so it is the identity exactly on shapes of bodies and motive maps. -/
theorem size_baseShape_ge (s : DerivationShape) : size s + expanding s ≤ size (baseShape s) := by
  induction s with
  | body => exact le_refl _
  | map source step => simp only [size, expanding, baseShape]; omega
  | tail source step => simp only [size, expanding, baseShape]; omega
  | program source step => simp only [size, expanding, baseShape]; omega

theorem baseShape_ne_of_expanding {s : DerivationShape} (positive : 0 < expanding s) :
    baseShape s ≠ s := by
  intro same
  have bound := size_baseShape_ge s
  rw [same] at bound
  omega

end DerivationShape

namespace Derivation

/-- The shape of a derivation. -/
def shape : {A : C ⥤ Type u} →
    {Θ : (FutureEvidence.diagram A).Elements ⥤ Type u} → {N : NegativeTail Θ} →
    {P : Algebra (totalFunctor Θ).Elements} → {F : PositiveFamily N P} →
    Derivation A Θ N P F → DerivationShape
  | _, _, _, _, _, .body _ => .body
  | _, _, _, _, _, .map _ source => .map (shape source)
  | _, _, _, _, _, .tail _ source => .tail (shape source)
  | _, _, _, _, _, .program _ source => .program (shape source)

variable {D E : C ⥤ Type u} (θ : D ⟶ E)

/-- The inverse of the tail comparison, as a positive map. -/
noncomputable def tailBack {A : E.Elements ⥤ Type u}
    {Θ Ψ : (FutureEvidence.diagram A).Elements ⥤ Type u} {N : NegativeTail Θ}
    {M : NegativeTail Ψ} (h : NegativeMap N M) {P : Algebra (totalFunctor Ψ).Elements}
    (F : PositiveFamily M P) :
    PositiveMap ((BaseSubstitution.negativeMap θ h).positiveFamily
        (BaseSubstitution.positiveFamily θ F))
      (BaseSubstitution.positiveFamily θ (h.positiveFamily F)) :=
  (BaseSubstitution.positiveTail θ h F).symmOfIso ((BaseSubstitution.motiveTail θ h).app P) rfl

/-- The inverse of the program comparison, as a positive map. -/
noncomputable def programBack {A B : E.Elements ⥤ Type u} (g : A ⟶ FutureEvidence.diagram B)
    {Θ : (FutureEvidence.diagram B).Elements ⥤ Type u} {N : NegativeTail Θ}
    {P : Algebra (totalFunctor Θ).Elements} (F : PositiveFamily N P) :
    PositiveMap ((BaseSubstitution.negativeProgram θ g N).positiveFamily
        (KleisliRefinement.positiveFamily (BaseSubstitution.program θ g)
          (BaseSubstitution.positiveFamily θ F)))
      (BaseSubstitution.positiveFamily θ (KleisliRefinement.positiveFamily g F)) :=
  (BaseSubstitution.positiveProgram θ g F).symmOfIso
    ((BaseSubstitution.motiveProgram θ g Θ).app P) rfl

/-- Ordinary base change of a derivation. Tail and program nodes acquire administrative
nodes. -/
noncomputable def baseChange : {B : E.Elements ⥤ Type u} →
    {Ξ : (FutureEvidence.diagram B).Elements ⥤ Type u} → {M : NegativeTail Ξ} →
    {Q : Algebra (totalFunctor Ξ).Elements} → {G : PositiveFamily M Q} →
    Derivation B Ξ M Q G →
    Derivation (reindex θ B) (BaseSubstitution.native θ B ⋙ Ξ)
      (BaseSubstitution.negativeTail θ M) ((BaseSubstitution.motive θ Ξ).obj Q)
      (BaseSubstitution.positiveFamily θ G)
  | _, _, _, _, _, .body b => .body (BaseSubstitution.body θ b)
  | _, _, _, _, _, .map k source => .map (BaseSubstitution.positiveMap θ k) (baseChange source)
  | _, _, _, _, _, .tail (F := F) h source =>
      .map (tailBack θ h F) (.tail (BaseSubstitution.negativeMap θ h) (baseChange source))
  | _, _, _, _, _, .program (N := N) (F := F) g source =>
      .map (programBack θ g F)
        (.tail (BaseSubstitution.negativeProgram θ g N)
          (.program (BaseSubstitution.program θ g) (baseChange source)))

/-- Base change expands the shape administratively. -/
theorem baseChange_shape : {B : E.Elements ⥤ Type u} →
    {Ξ : (FutureEvidence.diagram B).Elements ⥤ Type u} → {M : NegativeTail Ξ} →
    {Q : Algebra (totalFunctor Ξ).Elements} → {G : PositiveFamily M Q} →
    (term : Derivation B Ξ M Q G) → shape (baseChange θ term) = (shape term).baseShape
  | _, _, _, _, _, .body _ => rfl
  | _, _, _, _, _, .map _ source => congrArg DerivationShape.map (baseChange_shape source)
  | _, _, _, _, _, .tail _ source =>
      congrArg (fun s => DerivationShape.map (DerivationShape.tail s)) (baseChange_shape source)
  | _, _, _, _, _, .program _ source =>
      congrArg (fun s => DerivationShape.map (DerivationShape.tail (DerivationShape.program s)))
        (baseChange_shape source)

/-- Base change does not preserve the shape of a derivation with a tail or a program node. -/
theorem baseChange_shape_ne {B : E.Elements ⥤ Type u}
    {Ξ : (FutureEvidence.diagram B).Elements ⥤ Type u} {M : NegativeTail Ξ}
    {Q : Algebra (totalFunctor Ξ).Elements} {G : PositiveFamily M Q}
    (term : Derivation B Ξ M Q G) (positive : 0 < (shape term).expanding) :
    shape (baseChange θ term) ≠ shape term := by
  rw [baseChange_shape]
  exact DerivationShape.baseShape_ne_of_expanding positive

/-- The interpretation square: the interpretation of the transformed derivation is the base
change of the interpretation, at the actual reindexed algebra carriers. -/
theorem interpret_baseChange : {B : E.Elements ⥤ Type u} →
    {Ξ : (FutureEvidence.diagram B).Elements ⥤ Type u} → {M : NegativeTail Ξ} →
    {Q : Algebra (totalFunctor Ξ).Elements} → {G : PositiveFamily M Q} →
    (term : Derivation B Ξ M Q G) →
    (interpret (baseChange θ term)).val = AlgebraicSection.pullBase θ (interpret term).val
  | _, _, _, _, G, .body b => (AlgebraicSection.pullBase_extend θ G b).symm
  | _, _, _, _, _, .map k source => by
      change (interpret (baseChange θ source)).val ≫ (BaseSubstitution.positiveMap θ k).map.f = _
      rw [interpret_baseChange source]
      exact (BaseSubstitution.pullBase_map θ k (interpret source).val).symm
  | _, _, _, _, _, .tail (P := P) h source => by
      change AlgebraicSection.pullTail (BaseSubstitution.negativeMap θ h)
        (interpret (baseChange θ source)).val ≫
          ((BaseSubstitution.motiveTail θ h).app P).inv.f = _
      rw [interpret_baseChange source]
      have cancel : ((BaseSubstitution.motiveTail θ h).hom.app P).f ≫
          ((BaseSubstitution.motiveTail θ h).app P).inv.f = 𝟙 _ :=
        congrArg Monad.Algebra.Hom.f ((BaseSubstitution.motiveTail θ h).app P).hom_inv_id
      have step := congrArg (fun t => t ≫ ((BaseSubstitution.motiveTail θ h).app P).inv.f)
        (BaseSubstitution.pullBase_tail θ h (interpret source).val)
      exact step.symm.trans ((Category.assoc _ _ _).trans
        ((congrArg (fun m => AlgebraicSection.pullBase θ
          (AlgebraicSection.pullTail h (interpret source).val) ≫ m) cancel).trans
          (Category.comp_id _)))
  | _, _, _, _, _, .program (Θ := Θ) (N := N) (P := P) g source => by
      change AlgebraicSection.pullTail (BaseSubstitution.negativeProgram θ g N)
        (NestedExtension.pulledSection (BaseSubstitution.program θ g)
          (interpret (baseChange θ source)).val) ≫
          ((BaseSubstitution.motiveProgram θ g Θ).app P).inv.f = _
      rw [interpret_baseChange source]
      have cancel : ((BaseSubstitution.motiveProgram θ g Θ).hom.app P).f ≫
          ((BaseSubstitution.motiveProgram θ g Θ).app P).inv.f = 𝟙 _ :=
        congrArg Monad.Algebra.Hom.f ((BaseSubstitution.motiveProgram θ g Θ).app P).hom_inv_id
      have step := congrArg (fun t => t ≫ ((BaseSubstitution.motiveProgram θ g Θ).app P).inv.f)
        (BaseSubstitution.pullBase_program θ g N (interpret source).val)
      exact step.symm.trans ((Category.assoc _ _ _).trans
        ((congrArg (fun m => AlgebraicSection.pullBase θ
          (NestedExtension.pulledSection g (interpret source).val) ≫ m) cancel).trans
          (Category.comp_id _)))

/-- The singleton erasure of the transformed derivation is the base change of the erasure. -/
theorem erase_baseChange {B : E.Elements ⥤ Type u}
    {Ξ : (FutureEvidence.diagram B).Elements ⥤ Type u} {M : NegativeTail Ξ}
    {Q : Algebra (totalFunctor Ξ).Elements} {G : PositiveFamily M Q}
    (term : Derivation B Ξ M Q G) :
    erase (baseChange θ term) = BaseSubstitution.body θ (erase term) := by
  change AlgebraicSection.restrict (interpret (baseChange θ term)).val = _
  rw [interpret_baseChange]
  exact AlgebraicSection.restrict_pullBase θ G (interpret term).property

/-- Identity coherence, on interpretations: base change along the identity is the identity
tail substitution, through the shipped identity comparison of motives. An equation of
derivation trees is not available, because the administrative nodes remain. -/
theorem interpret_baseChange_identity {B : D.Elements ⥤ Type u}
    {Ξ : (FutureEvidence.diagram B).Elements ⥤ Type u} {M : NegativeTail Ξ}
    {Q : Algebra (totalFunctor Ξ).Elements} {G : PositiveFamily M Q}
    (term : Derivation B Ξ M Q G) :
    (interpret (baseChange (𝟙 D) term)).val ≫
        ((BaseSubstitution.motiveIdentity Ξ).hom.app Q).f =
      AlgebraicSection.pullTail (BaseSubstitution.negativeIdentity M) (interpret term).val := by
  rw [interpret_baseChange]
  exact AlgebraicSection.pullBase_identity G (interpret term).property

/-- Composition coherence, on interpretations: base change along a composite is the two
successive base changes, through the shipped composition comparison of motives. -/
theorem interpret_baseChange_composition {H : C ⥤ Type u} (ρ : E ⟶ H)
    {B : H.Elements ⥤ Type u} {Ξ : (FutureEvidence.diagram B).Elements ⥤ Type u}
    {M : NegativeTail Ξ} {Q : Algebra (totalFunctor Ξ).Elements} {G : PositiveFamily M Q}
    (term : Derivation B Ξ M Q G) :
    (interpret (baseChange (θ ≫ ρ) term)).val ≫
        ((BaseSubstitution.motiveComposition θ ρ Ξ).hom.app Q).f =
      AlgebraicSection.pullTail (BaseSubstitution.negativeComposition θ ρ M)
        (interpret (baseChange θ (baseChange ρ term))).val := by
  rw [interpret_baseChange, interpret_baseChange, interpret_baseChange]
  exact AlgebraicSection.pullBase_composition θ ρ G (interpret term).property

end Derivation

end MinervaOrder.FutureEvidence

/-- info: 'MinervaOrder.FutureEvidence.Refinement.PositiveMap.symmOfIso' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.PositiveMap.symmOfIso

/-- info: 'MinervaOrder.FutureEvidence.DerivationShape.baseShape' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DerivationShape.baseShape

/-- info: 'MinervaOrder.FutureEvidence.DerivationShape.expanding' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DerivationShape.expanding

/-- info: 'MinervaOrder.FutureEvidence.DerivationShape.size' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DerivationShape.size

/-- info: 'MinervaOrder.FutureEvidence.DerivationShape.size_baseShape_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DerivationShape.size_baseShape_ge

/-- info: 'MinervaOrder.FutureEvidence.DerivationShape.baseShape_ne_of_expanding' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DerivationShape.baseShape_ne_of_expanding

/-- info: 'MinervaOrder.FutureEvidence.Derivation.shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Derivation.shape

/-- info: 'MinervaOrder.FutureEvidence.Derivation.tailBack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Derivation.tailBack

/-- info: 'MinervaOrder.FutureEvidence.Derivation.programBack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Derivation.programBack

/-- info: 'MinervaOrder.FutureEvidence.Derivation.baseChange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Derivation.baseChange

/-- info: 'MinervaOrder.FutureEvidence.Derivation.baseChange_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Derivation.baseChange_shape

/-- info: 'MinervaOrder.FutureEvidence.Derivation.baseChange_shape_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Derivation.baseChange_shape_ne

/-- info: 'MinervaOrder.FutureEvidence.Derivation.interpret_baseChange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Derivation.interpret_baseChange

/-- info: 'MinervaOrder.FutureEvidence.Derivation.erase_baseChange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Derivation.erase_baseChange

/-- info: 'MinervaOrder.FutureEvidence.Derivation.interpret_baseChange_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Derivation.interpret_baseChange_identity

/-- info: 'MinervaOrder.FutureEvidence.Derivation.interpret_baseChange_composition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Derivation.interpret_baseChange_composition
