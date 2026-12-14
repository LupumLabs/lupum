import MinervaOrder.FutureEvidenceDcbpvMinus
import MinervaOrder.FunctorToTypesComprehension
import MinervaOrder.FutureEvidenceUnit
import MinervaOrder.FutureEvidenceSigma
import Mathlib.CategoryTheory.Monad.Kleisli

/-!
# A categorical model of dCBPV-minus

This is a checked, hole-free entry point to the existing formalization. The
generic contract and its proofs remain in `MinervaOrder`; this file packages
their established instance for readers and for dependent extension challenges.
Build from `proofs/` with `lake build DcbpvMinusChallenge`.

## Contract and scope

`DcbpvMinus` records the obligations of Vákár, *An Effectful Treatment
of Dependent Types*, Definitions 1 and 2. Ordinary substitution has specified
identity/composition isomorphisms (a coherent presentation). Strong displays
and their elimination laws use the specified comparisons. This is a categorical
model formalization; no separately formalized source calculus, source-soundness
theorem, or transfer to a split presentation is asserted here.

For every small world category `C`, including the empty category:

* contexts are covariant diagrams `C ⥤ Type u`, with all natural transformations;
* values over `Γ` are diagrams on `Γ.Elements`;
* computations over `Γ` are full algebras for the complete future-profile monad;
* the indexed free/forgetful adjunction is compatible with context substitution;
* computation dependent products satisfy the canonical Beck–Chevalley law;
* finite computation products include the terminal, nullary case;
* value unit and dependent sums have strong displays and substitution laws;
* identity is extensional, using ordinary equality in this instance;
* finite value coproducts have branch-map bijections in both fibres, including zero.

Profiles retain finite evidence at each future arrow, including delayed evidence.
Full algebra maps preserve the complete action. The Kleisli category describes
ordinary effectful value-to-computation maps. It is not identified with the
whole category of computation algebras.

This baseline does not require signed dependent extensions, general computation
aggregates, history insertion, or extracted Rust models. Their additional
obligations belong in `challenges/DcbpvPlus.lean` and the implementation adapters.
-/

namespace MinervaChallenge.DcbpvMinus

open CategoryTheory MinervaOrder

universe u

variable (C : Type u) [Category.{u} C]

/-- The established instance fills every field of the ordinary-minus contract. -/
noncomputable def model : DcbpvMinus (C ⥤ Type u) :=
  FutureEvidence.dcbpvMinus C

/-! ## The ordinary effect structure at a fixed context

Write `TΓ` for `effectMonad C Γ`. A Kleisli arrow from `A` to `B` is an ordinary
natural transformation `A ⟶ TΓ.obj B`; composition uses the monad multiplication.
The following declarations select Mathlib's existing Kleisli construction for
the same profile monad used by the model's free/forgetful adjunction.
They add no dependent sequencing rule.
-/

noncomputable abbrev effectMonad (Γ : C ⥤ Type u) : Monad (Γ.Elements ⥤ Type u) :=
  FutureEvidence.monad (C := Γ.Elements)

abbrev Programs (Γ : C ⥤ Type u) := Kleisli (effectMonad C Γ)

/-- The model's free-then-forget functor is the selected effect functor. -/
theorem free_forget (Γ : C ⥤ Type u) :
    (model C).adjunction.left.app Γ ⋙ (model C).adjunction.right.app Γ =
      (effectMonad C Γ).toFunctor := rfl

/-- The standard Kleisli adjunction for the selected ordinary effect monad. -/
noncomputable def kleisliAdjunction (Γ : C ⥤ Type u) :
    Kleisli.Adjunction.toKleisli (effectMonad C Γ) ⊣
      Kleisli.Adjunction.fromKleisli (effectMonad C Γ) :=
  Kleisli.Adjunction.adj (effectMonad C Γ)

/-! ## Declarative inventory

The single `model` value above supplies every field below with the same
indexing, comprehension, and adjunction. These checks point to reusable
contracts and proved consequences; they are not additional assumptions.
-/

#check DcbpvMinus.values
#check DcbpvMinus.computations
#check DcbpvMinus.comprehension
#check DcbpvMinus.adjunction
#check DcbpvMinus.dependentProducts
#check DcbpvMinus.finiteProducts
#check DcbpvMinus.unit
#check DcbpvMinus.sigma
#check DcbpvMinus.identity
#check DcbpvMinus.coproducts

#check FunctorToTypesComprehension.representation
#check FunctorToTypesComprehension.displayFullyFaithful
#check FunctorToTypesUnit.democracyEquivalence
#check FutureEvidence.Algebra.freeReindex
#check FutureEvidence.Algebra.sigmaHomEquiv
#check FutureEvidence.Algebra.adjunction_unit
#check FutureEvidence.Algebra.adjunction_counit
#check DcbpvMinus.termHomEquiv
#check DcbpvMinus.termHomEquiv_reindex
#check DcbpvMinus.computationEliminate_beta
#check DcbpvMinus.computationEliminate_eta

end MinervaChallenge.DcbpvMinus

/-- info: 'MinervaChallenge.DcbpvMinus.model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaChallenge.DcbpvMinus.model

/-- info: 'MinervaChallenge.DcbpvMinus.effectMonad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaChallenge.DcbpvMinus.effectMonad

/-- info: 'MinervaChallenge.DcbpvMinus.Programs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaChallenge.DcbpvMinus.Programs

/-- info: 'MinervaChallenge.DcbpvMinus.free_forget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaChallenge.DcbpvMinus.free_forget

/-- info: 'MinervaChallenge.DcbpvMinus.kleisliAdjunction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaChallenge.DcbpvMinus.kleisliAdjunction
