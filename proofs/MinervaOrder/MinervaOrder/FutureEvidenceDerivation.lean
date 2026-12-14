import MinervaOrder.FutureEvidenceAlgebraicPreservation

/-!
# Certified dependent-sequencing derivations

The fold packages the existing extension and preservation laws over a finite
certificate syntax. Leaves are supplied semantic bodies; this signature is not
a source admission algorithm. Ordinary base change and equality of distinct
transport choices need separate laws.
-/

namespace MinervaOrder.FutureEvidence

open CategoryTheory FunctorToTypesSlice RestrictedEvidence Refinement DependentExtension

universe u

variable {C : Type u} [Category.{u} C]

inductive Derivation :
    (A : C ⥤ Type u) →
    (Θ : (FutureEvidence.diagram A).Elements ⥤ Type u) →
    (N : NegativeTail Θ) →
    (P : Algebra (totalFunctor Θ).Elements) → PositiveFamily N P → Type (u + 1) where
  | body {A Θ N P F} (body : Body P) : Derivation A Θ N P F
  | map {A Θ N P Q F G} (map : PositiveMap F G)
      (source : Derivation A Θ N P F) : Derivation A Θ N Q G
  | tail {A Θ Ψ N M P F} (map : NegativeMap N M)
      (source : Derivation A Ψ M P F) :
      Derivation A Θ N ((Algebra.reindex (totalNatTrans map.map)).obj P)
        (map.positiveFamily F)
  | program {A B Θ N P F} (program : A ⟶ FutureEvidence.diagram B)
      (source : Derivation B Θ N P F) :
      Derivation A (reindex (Safety.kleisli program) Θ)
        (KleisliRefinement.negativeTail program N)
        ((Algebra.reindex (KleisliRefinement.lift program Θ)).obj P)
        (KleisliRefinement.positiveFamily program F)

namespace Derivation

noncomputable def interpret : {A : C ⥤ Type u} →
    {Θ : (FutureEvidence.diagram A).Elements ⥤ Type u} → {N : NegativeTail Θ} →
    {P : Algebra (totalFunctor Θ).Elements} → {F : PositiveFamily N P} →
    Derivation A Θ N P F → { value : Section P.A // AlgebraicSection.Algebraic F value }
  | _, _, _, _, F, .body b =>
      ⟨extend F b, AlgebraicSection.extend_algebraic F b⟩
  | _, _, _, _, _, .map h source =>
      let value := interpret source
      ⟨value.val ≫ h.map.f, AlgebraicSection.algebraic_map h value.property⟩
  | _, _, _, _, _, .tail h source =>
      let value := interpret source
      ⟨AlgebraicSection.pullTail h value.val,
        AlgebraicSection.algebraic_pullTail h _ value.property⟩
  | _, _, _, _, _, .program g source =>
      let value := interpret source
      ⟨NestedExtension.pulledSection g value.val,
        AlgebraicSection.algebraic_pullKleisli g _ value.property⟩

variable {A : C ⥤ Type u}
  {Θ : (FutureEvidence.diagram A).Elements ⥤ Type u}
  {N : NegativeTail Θ} {P : Algebra (totalFunctor Θ).Elements}
  {F : PositiveFamily N P}

theorem interpret_body (body : Body P) :
    (interpret (.body body : Derivation A Θ N P F)).val = extend F body := rfl

theorem interpret_map {Q : Algebra (totalFunctor Θ).Elements}
    {G : PositiveFamily N Q} (map : PositiveMap F G) (term : Derivation A Θ N P F) :
    (interpret (.map map term)).val = (interpret term).val ≫ map.map.f := rfl

theorem interpret_tail
    {Ψ : (FutureEvidence.diagram A).Elements ⥤ Type u} {M : NegativeTail Ψ}
    {Q : Algebra (totalFunctor Ψ).Elements} {G : PositiveFamily M Q}
    (map : NegativeMap N M) (term : Derivation A Ψ M Q G) :
    (interpret (.tail map term)).val = AlgebraicSection.pullTail map (interpret term).val := rfl

theorem interpret_program {B : C ⥤ Type u}
    {Ψ : (FutureEvidence.diagram B).Elements ⥤ Type u} {M : NegativeTail Ψ}
    {Q : Algebra (totalFunctor Ψ).Elements} {G : PositiveFamily M Q}
    (program : A ⟶ FutureEvidence.diagram B) (term : Derivation B Ψ M Q G) :
    (interpret (.program program term)).val =
      NestedExtension.pulledSection program (interpret term).val := rfl

theorem interpret_algebraic (term : Derivation A Θ N P F) :
    AlgebraicSection.Algebraic F (interpret term).val := (interpret term).property

theorem coherent_when_singletons_agree
    {Q : Algebra (totalFunctor Θ).Elements} {G : PositiveFamily N Q}
    (map : PositiveMap F G) (left : Derivation A Θ N P F) (right : Derivation A Θ N Q G)
    (singletons : mapBody map.map (AlgebraicSection.restrict (interpret left).val) =
      AlgebraicSection.restrict (interpret right).val) :
    (interpret left).val ≫ map.map.f = (interpret right).val := by
  have reconstructed := AlgebraicSection.algebraic_extend_restrict G
    (AlgebraicSection.algebraic_map map (interpret left).property)
  rw [AlgebraicSection.restrict_comp, singletons] at reconstructed
  exact reconstructed.symm.trans
    (AlgebraicSection.algebraic_extend_restrict G (interpret right).property)

/-- Singleton restriction retains the chosen admission; it is not source compilation. -/
noncomputable def erase (term : Derivation A Θ N P F) : Body P :=
  AlgebraicSection.restrict (interpret term).val

theorem reconstruct_erasure (term : Derivation A Θ N P F) :
    extend F (erase term) = (interpret term).val :=
  AlgebraicSection.algebraic_extend_restrict F (interpret term).property

theorem erase_body (body : Body P) :
    erase (.body body : Derivation A Θ N P F) = body :=
  AlgebraicSection.restrict_extend F body

theorem erase_map {Q : Algebra (totalFunctor Θ).Elements}
    {G : PositiveFamily N Q} (map : PositiveMap F G) (term : Derivation A Θ N P F) :
    erase (.map map term) = mapBody map.map (erase term) := rfl

theorem erase_tail
    {Ψ : (FutureEvidence.diagram A).Elements ⥤ Type u} {M : NegativeTail Ψ}
    {Q : Algebra (totalFunctor Ψ).Elements} {G : PositiveFamily M Q}
    (map : NegativeMap N M) (term : Derivation A Ψ M Q G) :
    erase (.tail map term) = TailSubstitution.body map (erase term) :=
  AlgebraicSection.restrict_pullTail map (interpret term).val

theorem erase_program {B : C ⥤ Type u}
    {Ψ : (FutureEvidence.diagram B).Elements ⥤ Type u} {M : NegativeTail Ψ}
    {Q : Algebra (totalFunctor Ψ).Elements} {G : PositiveFamily M Q}
    (program : A ⟶ FutureEvidence.diagram B) (term : Derivation B Ψ M Q G) :
    erase (.program program term) = NestedExtension.body program (interpret term).val := rfl

/-- Equality of interpretations, without identifying distinct derivation trees. -/
theorem interpret_eq_iff_erasure_eq (left right : Derivation A Θ N P F) :
    interpret left = interpret right ↔ erase left = erase right := by
  constructor
  · intro same
    exact congrArg (fun value => AlgebraicSection.restrict value.val) same
  · intro same
    apply Subtype.ext
    rw [← reconstruct_erasure left, ← reconstruct_erasure right, same]

end Derivation

end MinervaOrder.FutureEvidence

/-- info: 'MinervaOrder.FutureEvidence.Derivation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Derivation

/-- info: 'MinervaOrder.FutureEvidence.Derivation.interpret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Derivation.interpret

/-- info: 'MinervaOrder.FutureEvidence.Derivation.interpret_body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Derivation.interpret_body

/-- info: 'MinervaOrder.FutureEvidence.Derivation.interpret_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Derivation.interpret_map

/-- info: 'MinervaOrder.FutureEvidence.Derivation.interpret_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Derivation.interpret_tail

/-- info: 'MinervaOrder.FutureEvidence.Derivation.interpret_program' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Derivation.interpret_program

/-- info: 'MinervaOrder.FutureEvidence.Derivation.interpret_algebraic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Derivation.interpret_algebraic

/-- info: 'MinervaOrder.FutureEvidence.Derivation.coherent_when_singletons_agree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Derivation.coherent_when_singletons_agree

/-- info: 'MinervaOrder.FutureEvidence.Derivation.erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Derivation.erase

/-- info: 'MinervaOrder.FutureEvidence.Derivation.reconstruct_erasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Derivation.reconstruct_erasure

/-- info: 'MinervaOrder.FutureEvidence.Derivation.erase_body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Derivation.erase_body

/-- info: 'MinervaOrder.FutureEvidence.Derivation.erase_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Derivation.erase_map

/-- info: 'MinervaOrder.FutureEvidence.Derivation.erase_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Derivation.erase_tail

/-- info: 'MinervaOrder.FutureEvidence.Derivation.erase_program' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Derivation.erase_program

/-- info: 'MinervaOrder.FutureEvidence.Derivation.interpret_eq_iff_erasure_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Derivation.interpret_eq_iff_erasure_eq
