{-# OPTIONS --safe --cubical #-}

module VavSelectiveParameters where

open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Cubical.Transport using (inverse; compose; along-refl)
open import Vav.Target using (Term; lit; branch)
open import Vav.Boolean using (true)
open import VavRewriteSpec
open import VavComparisonSpec using (Atom; root; single)
open import VavComparisonTarget using (AtomicSquare; AtomicInterchange)
open import VavComparisonProduct using (left; right)
open import VavSquareCoherence using (module Aligned)
open import VavActionParameters
import VavComparisonTarget as Target
import VavComparisonAction as Action
import VavSelectiveSquare as Selective
import VavHigherWitness as Higher
import VavWordTransport as WordTransport

-- Both observations ignore boundary indices; constant transport still has an explicit path.
laws : Laws Selective.Combined.target Selective.combined-actions
MapAgreement.pointwise (Laws.substitution-identity laws (boundary a b p q)) value i left =
  WordTransport.unshift (value left) i
MapAgreement.pointwise (Laws.substitution-identity laws (boundary a b p q)) value i right =
  WordTransport.unshift (value right) i
MapAgreement.pointwise (Laws.substitution-composition laws σ τ (boundary a b p q)) value i left =
  WordTransport.unshift (value left) i
MapAgreement.pointwise (Laws.substitution-composition laws σ τ (boundary a b p q)) value i right =
  WordTransport.unshift (value right) i
MapAgreement.pointwise (Laws.context-identity laws (boundary a b p q)) value i left =
  WordTransport.unshift (value left) i
MapAgreement.pointwise (Laws.context-identity laws (boundary a b p q)) value i right =
  WordTransport.unshift (value right) i
MapAgreement.pointwise (Laws.context-composition laws outer inner (boundary a b p q)) value i left =
  WordTransport.unshift (value left) i
MapAgreement.pointwise (Laws.context-composition laws outer inner (boundary a b p q)) value i right =
  WordTransport.unshift (value right) i
MapAgreement.pointwise (Laws.prefix-identity laws (boundary a b p q)) value i left =
  WordTransport.unshift (value left) i
MapAgreement.pointwise (Laws.prefix-identity laws (boundary a b p q)) value i right =
  WordTransport.unshift (value right) i
MapAgreement.pointwise (Laws.prefix-composition laws (boundary a b p q) outer inner) value i left =
  WordTransport.unshift (value left) i
MapAgreement.pointwise (Laws.prefix-composition laws (boundary a b p q) outer inner) value i right =
  WordTransport.unshift (value right) i
MapAgreement.pointwise (Laws.suffix-identity laws (boundary a b p q)) value i left =
  WordTransport.unshift (value left) i
MapAgreement.pointwise (Laws.suffix-identity laws (boundary a b p q)) value i right =
  WordTransport.unshift (value right) i
MapAgreement.pointwise (Laws.suffix-composition laws (boundary a b p q) inner outer) value i left =
  WordTransport.unshift (value left) i
MapAgreement.pointwise (Laws.suffix-composition laws (boundary a b p q) inner outer) value i right =
  WordTransport.unshift (value right) i

-- The retained target records even a hole-context label, so Actions alone cannot supply Laws.
no-retained-laws : Laws Target.retained Action.retained-actions → Empty
no-retained-laws supplied = Action.retained-hole-nonidentity term
  (compose (inverse (along-refl {x = B} (Hom Target.retained)
    (RetainedAction.context hole B (single (root term)))))
    (MapAgreement.pointwise (Laws.context-identity supplied B) (single (root term))))
  where
    module RetainedAction = VavActionParameters.Action Target.retained Action.retained-actions
    term : Term zero
    term = lit true
    B : Boundary zero
    B = boundary (branch (lit true) term term) term (true-route term) (same-route term)

module SelectedAction = VavActionParameters.Action Selective.Combined.target Selective.combined-actions

-- These compare the actual maps on one chosen hom path, using the laws' endpoint homotopies.
module Selected {n : Nat} (choice : Selective.Choice)
  {a b c : Term n} {p q : Sequence a b} {r s : Sequence b c}
  (u : Atom p q) (v : Atom r s) (admitted : Selective.Admitted u v) where

  B : Boundary n
  B = boundary a c (append p r) (append q s)

  square : AtomicSquare Selective.Combined.target u v
  square = Selective.choose (Selective.interpret-choice choice) u v admitted

  substitution-identity :
    Aligned.path (MapAgreement.alignment (Laws.substitution-identity laws B) _ _) square ≡ square
  substitution-identity = MapAgreement.witness (Laws.substitution-identity laws B) square

  substitution-composition : {l m : Nat} → (σ : Substitution l m) → (τ : Substitution m n) →
    Aligned.path (MapAgreement.alignment (Laws.substitution-composition laws σ τ B) _ _) square ≡
      (λ i → SelectedAction.substitution (λ x → substitute σ (τ x)) B (square i))
  substitution-composition σ τ = MapAgreement.witness (Laws.substitution-composition laws σ τ B) square

  context-identity :
    Aligned.path (MapAgreement.alignment (Laws.context-identity laws B) _ _) square ≡ square
  context-identity = MapAgreement.witness (Laws.context-identity laws B) square

  context-composition : (outer inner : Context n) →
    Aligned.path (MapAgreement.alignment (Laws.context-composition laws outer inner B) _ _) square ≡
      (λ i → SelectedAction.context (compose-context outer inner) B (square i))
  context-composition outer inner = MapAgreement.witness (Laws.context-composition laws outer inner B) square

  prefix-identity :
    Aligned.path (MapAgreement.alignment (Laws.prefix-identity laws B) _ _) square ≡ square
  prefix-identity = MapAgreement.witness (Laws.prefix-identity laws B) square

  prefix-composition : {d e : Term n} → (outer : Sequence d e) → (inner : Sequence e a) →
    Aligned.path (MapAgreement.alignment (Laws.prefix-composition laws B outer inner) _ _) square ≡
      (λ i → SelectedAction.prefix B (append outer inner) (square i))
  prefix-composition outer inner = MapAgreement.witness (Laws.prefix-composition laws B outer inner) square

  suffix-identity :
    Aligned.path (MapAgreement.alignment (Laws.suffix-identity laws B) _ _) square ≡ square
  suffix-identity = MapAgreement.witness (Laws.suffix-identity laws B) square

  suffix-composition : {d e : Term n} → (inner : Sequence c d) → (outer : Sequence d e) →
    Aligned.path (MapAgreement.alignment (Laws.suffix-composition laws B inner outer) _ _) square ≡
      (λ i → SelectedAction.suffix B (append inner outer) (square i))
  suffix-composition inner outer = MapAgreement.witness (Laws.suffix-composition laws B inner outer) square

parameter-laws-do-not-imply-interchange :
  ((target : Target.Target) → (actions : Action.Actions target) → Laws target actions → AtomicInterchange target) → Empty
parameter-laws-do-not-imply-interchange supply =
  Selective.no-unrestricted (supply Selective.Combined.target Selective.combined-actions laws)
