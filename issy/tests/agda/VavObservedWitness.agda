{-# OPTIONS --safe --cubical #-}

module VavObservedWitness where

open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Cubical.Transport using (refl; compose; inverse)
open import Vav.Target using (Term)
open import VavRewriteSpec
open import VavComparisonSpec
import VavComparisonEquations as Equations
import VavComparisonTarget as Target
import VavComparisonAction as Action
import VavSquareCoherence as Square
open import VavComparisonProduct using (left; right; module Product)
import VavHigherWitness as Higher
open import VavWitnessCircle using (turn; turn-distinct)

module Observed = Product Target.retained Higher.target

observed-actions : Action.Actions Observed.target
observed-actions = Observed.actions Action.retained-actions Higher.actions

module ObservedAction = Observed.ActionProjection Action.retained-actions Higher.actions

-- The observation is the normalized chain, including its atomic action labels.
observation : {n : Nat} {a b : Term n} {p q : Sequence a b} → (w : Comparison p q) →
  Target.Interpret.raw Observed.target w left ≡ normalize w
observation w = compose (Observed.raw-component left w) (Target.retained-run (normalize w))

reflects : {n : Nat} {a b : Term n} {p q : Sequence a b} → (u v : Comparison p q) →
  Target.Interpret.raw Observed.target u ≡ Target.Interpret.raw Observed.target v → Equations.Equation u v
reflects u v equal = Target.retained-reflects u v
  (compose (inverse (Observed.raw-component left u))
    (compose (λ i → equal i left) (Observed.raw-component left v)))

horizontal-distinct : {n : Nat} {a b c : Term n} {p q : Sequence a b} {r s : Sequence b c} →
  (u : Atom p q) → (v : Atom r s) →
  Target.Interpret.run Observed.target (horizontal-left u v) ≡
  Target.Interpret.run Observed.target (horizontal-right u v) → Empty
horizontal-distinct u v equal = horizontal-orders-distinct u v
  (compose (inverse (compose (Observed.run-component left (horizontal-left u v))
    (Target.retained-run (horizontal-left u v))))
    (compose (λ i → equal i left) (compose (Observed.run-component left (horizontal-right u v))
      (Target.retained-run (horizontal-right u v)))))

no-interchange : Target.AtomicInterchange Observed.target → Empty
no-interchange I = Target.retained-no-interchange (Observed.project-interchange I left)

no-alignments : Square.Alignments Observed.target → Empty
no-alignments X = Square.retained-no-alignments (Observed.project-alignments X left)

module AtTerm {n : Nat} (term : Term n) where
  value = Target.Interpret.raw Observed.target (true-same term)

  labels-distinct : value ≡ Target.Interpret.raw Observed.target (under hole (true-same term)) → Empty
  labels-distinct equal = action-label-retained term
    (compose (inverse (observation (true-same term)))
      (compose (λ i → equal i left) (observation (under hole (true-same term)))))

  loop : value ≡ value
  loop i left = value left
  loop i right = turn i ∷ []

  fixed-observation : (λ i → loop i left) ≡ refl
  fixed-observation = refl

  loop-distinct : loop ≡ refl → Empty
  loop-distinct equal = turn-distinct (λ i j → Higher.head (equal i j right))

-- Multiplicity and higher witnesses admit coherent interchange in both factors.
module Counted = Product Target.counting Higher.target

counted-actions : Action.Actions Counted.target
counted-actions = Counted.actions Action.counting-actions Higher.actions

counted-alignments : Square.Alignments Counted.target
counted-alignments = Counted.alignments Square.counting-alignments Higher.alignments

plain winding twisted : Target.AtomicInterchange Counted.target
plain = Counted.interchange Target.counting-interchange Higher.plain
winding = Counted.interchange Target.counting-interchange Higher.winding
twisted = Counted.interchange Target.counting-interchange Higher.twisted

module Plain = Counted.Compatible Action.counting-actions Higher.actions
  Target.counting-interchange Higher.plain Square.counting-alignments Higher.alignments
module Winding = Counted.Compatible Action.counting-actions Higher.actions
  Target.counting-interchange Higher.winding Square.counting-alignments Higher.alignments
module Twisted = Counted.Compatible Action.counting-actions Higher.actions
  Target.counting-interchange Higher.twisted Square.counting-alignments Higher.alignments

plain-coherent : Square.Coherence Counted.target counted-actions plain counted-alignments
plain-coherent = Plain.combine Square.counting-coherence Higher.plain-coherent

winding-coherent : Square.Coherence Counted.target counted-actions winding counted-alignments
winding-coherent = Winding.combine Square.counting-coherence Higher.winding-coherent

winding-distinct : winding ≡ plain → Empty
winding-distinct equal = Higher.winding-distinct (λ i → Counted.project-interchange (equal i) right)

no-twisted-coherence : Square.Coherence Counted.target counted-actions twisted counted-alignments → Empty
no-twisted-coherence C = Higher.no-twisted-coherence (Twisted.project C right)
