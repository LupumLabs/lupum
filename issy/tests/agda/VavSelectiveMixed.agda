{-# OPTIONS --safe --cubical #-}

module VavSelectiveMixed where

open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Builtin.Unit using (⊤; tt)
open import Cubical.Transport using (compose; inverse; along; along-refl)
open import Vav.Target using (Term; lit; param; branch)
open import Vav.Boolean using (Bool; true; false)
open import VavRewriteSpec
open import VavComparisonSpec using (Atom; Chain; link; stop; single; root;
  substituted-atom; under-atom; duplicate; erase-condition; exchange; before-atom; after-atom)
open import VavComparisonProduct using (left; right)
open import VavComparisonTarget using (AtomicSquare)
open import VavActionParameters
open import VavContextSubstitution
open import VavMixedActions
open import VavSquareCoherence using (module Aligned)
import VavComparisonTarget as Target
import VavComparisonAction as Action
import VavSelectiveSquare as Selective
import VavSelectiveParameters as Parameters
import VavWordTransport as WordTransport

mixed : MixedLaws Selective.Combined.target Selective.combined-actions
MapAgreement.pointwise (MixedLaws.substitution-context mixed σ k (boundary a b p q)) value i left =
  WordTransport.unshift (value left) i
MapAgreement.pointwise (MixedLaws.substitution-context mixed σ k (boundary a b p q)) value i right =
  WordTransport.unshift (value right) i

module Insertion = Derived Selective.Combined.target Selective.combined-actions Parameters.laws mixed

module Selected {n : Nat} (choice : Selective.Choice)
  {a b c : Term n} {p q : Sequence a b} {r s : Sequence b c}
  (u : Atom p q) (v : Atom r s) (admitted : Selective.Admitted u v) where

  B = boundary a c (append p r) (append q s)
  square : AtomicSquare Selective.Combined.target u v
  square = Selective.choose (Selective.interpret-choice choice) u v admitted

  module A = VavActionParameters.Action Selective.Combined.target Selective.combined-actions

  mixed-witness : {m : Nat} → (σ : Substitution m n) → (k : Context n) →
    Aligned.path (MapAgreement.alignment (MixedLaws.substitution-context mixed σ k B) _ _) square ≡
      (λ i → A.context (substitute-context σ k) (substitution-boundary σ B) (A.substitution σ B (square i)))
  mixed-witness σ k = MapAgreement.witness (MixedLaws.substitution-context mixed σ k B) square

  insertion-identity : Aligned.path (MapAgreement.alignment (Insertion.insertion-identity B) _ _) square ≡ square
  insertion-identity = MapAgreement.witness (Insertion.insertion-identity B) square

  module Composition {l m : Nat} (outer : Context l) (τ : Substitution l m)
    (inner : Context m) (σ : Substitution m n) where
    module Law = Insertion.At outer τ inner σ B

    witness : Aligned.path (MapAgreement.alignment Law.composition _ _) square ≡
      (λ i → Law.combined (square i))
    witness = MapAgreement.witness Law.composition square

private
  substitution-head : {n : Nat} {a b : Term n} {p q : Sequence a b} → Atom p q → Bool
  substitution-head (substituted-atom σ u) = true
  substitution-head (root t) = false
  substitution-head (duplicate c step) = false
  substitution-head (erase-condition t step) = false
  substitution-head (exchange c r s) = false
  substitution-head (under-atom k u) = false
  substitution-head (before-atom p u) = false
  substitution-head (after-atom u p) = false

  chain-head : {n : Nat} {a b : Term n} {p q : Sequence a b} → Chain p q → Bool
  chain-head stop = false
  chain-head (link u rest) = substitution-head u

  distinguish : Bool → Set
  distinguish true = ⊤
  distinguish false = Empty

  term : Term 0
  term = lit true
  B = boundary (branch (lit true) term term) term (true-route term) (same-route term)
  module Retained = VavActionParameters.Action Target.retained Action.retained-actions
  source = Retained.substitution param (context-boundary hole B) (Retained.context hole B (single (root term)))

-- Even the identity substitution and hole context retain their order as raw labels.
no-retained-mixed : MixedLaws Target.retained Action.retained-actions → Empty
no-retained-mixed laws = along distinguish
  (λ i → chain-head (compose (inverse (along-refl {x = B} (Hom Target.retained) source))
    (MapAgreement.pointwise (MixedLaws.substitution-context laws param hole B) (single (root term))) i)) tt
