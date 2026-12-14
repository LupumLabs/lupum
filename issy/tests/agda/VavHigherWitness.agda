{-# OPTIONS --safe --cubical #-}
module VavHigherWitness where

open import Agda.Primitive.Cubical using (primTransp; i0)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Builtin.Nat using (Nat; zero)
open import Vav.Target using (Term; lit; param; branch)
open import Vav.Boolean using (Bool; true; false)
open import Cubical.Transport using (refl; compose; inverse; along)
open import VavRewriteSpec
open import VavComparisonSpec
open import VavComparisonTarget using (Target; module Interpret; AtomicInterchange)
open import VavComparisonAction using (Actions; VerticalMap; Lift; module TransportedInterchange)
open import VavSquareCoherence using (Alignment; Alignments; Coherence; module Aligned)
import VavAlignedTransport as Transport
import VavWordTransport as WordTransport
open import VavWitnessCircle using (Circle; base; turn; turn-distinct)

Word : Set
Word = List Circle

append-word : Word → Word → Word
append-word [] ys = ys
append-word (x ∷ xs) ys = x ∷ append-word xs ys

right-unit : (xs : Word) → append-word xs [] ≡ xs
right-unit [] = refl
right-unit (x ∷ xs) i = x ∷ right-unit xs i

assoc : (xs ys zs : Word) → append-word (append-word xs ys) zs ≡ append-word xs (append-word ys zs)
assoc [] ys zs = refl
assoc (x ∷ xs) ys zs i = x ∷ assoc xs ys zs i

target : Target
Target.vertical target a b = record
  { Hom = λ _ _ → Word
  ; unit = []
  ; then = append-word
  ; left-unit = λ _ → refl
  ; right-unit = right-unit
  ; assoc = assoc
  }
-- Atomic interpretations retain multiplicity; witness paths can traverse the circle.
Target.on-atom target _ = base ∷ []

actions : Actions target
VerticalMap.map (Lift.action (Actions.substitution actions σ)) n = n
VerticalMap.on-unit (Lift.action (Actions.substitution actions σ)) = refl
VerticalMap.on-paste (Lift.action (Actions.substitution actions σ)) u v = refl
Lift.on-atom (Actions.substitution actions σ) atom = refl
VerticalMap.map (Lift.action (Actions.context actions c)) n = n
VerticalMap.on-unit (Lift.action (Actions.context actions c)) = refl
VerticalMap.on-paste (Lift.action (Actions.context actions c)) u v = refl
Lift.on-atom (Actions.context actions c) atom = refl
VerticalMap.map (Lift.action (Actions.prefix actions r)) n = n
VerticalMap.on-unit (Lift.action (Actions.prefix actions r)) = refl
VerticalMap.on-paste (Lift.action (Actions.prefix actions r)) u v = refl
Lift.on-atom (Actions.prefix actions r) atom = refl
VerticalMap.map (Lift.action (Actions.suffix actions r)) n = n
VerticalMap.on-unit (Lift.action (Actions.suffix actions r)) = refl
VerticalMap.on-paste (Lift.action (Actions.suffix actions r)) u v = refl
Lift.on-atom (Actions.suffix actions r) atom = refl

alignments : Alignments target
Alignment.first (Alignments.substitution alignments σ u v) = refl
Alignment.last (Alignments.substitution alignments σ u v) = refl
Alignment.first (Alignments.context alignments k u v) = refl
Alignment.last (Alignments.context alignments k u v) = refl
Alignment.first (Alignments.prefix alignments t u v) = refl
Alignment.last (Alignments.prefix alignments t u v) = refl
Alignment.first (Alignments.suffix alignments t u v) = refl
Alignment.last (Alignments.suffix alignments t u v) = refl

plain : AtomicInterchange target
AtomicInterchange.commute plain u v = refl

private
  two = base ∷ base ∷ []

  equivariant-two : two ≡ two
  equivariant-two = WordTransport.two-loop base base

  equivariant-two-null : equivariant-two ≡ refl
  equivariant-two-null = WordTransport.two-loop-null base base

  mapped : two ≡ two → two ≡ two
  mapped w = compose (inverse equivariant-two) (compose w equivariant-two)

  mapped-preserves : (w : two ≡ two) → mapped w ≡ w
  mapped-preserves w = compose
    (λ i → compose (inverse (equivariant-two-null i)) (compose w (equivariant-two-null i)))
    (Transport.identity-path w)

  shift : Word → Word
  shift = WordTransport.shift

  aligned-preserves : (w : two ≡ two) → Aligned.path (Transport.reflexive shift two two) (mapped w) ≡ w
  aligned-preserves w = compose (Transport.reflexive-path shift (mapped w))
    (compose (λ i j → shift (mapped-preserves w i j)) (λ i j → primTransp (λ _ → Word) i (w j)))

plain-coherent : Coherence target actions plain alignments
Coherence.substitution plain-coherent σ u v = aligned-preserves refl
Coherence.context plain-coherent k u v = aligned-preserves refl
Coherence.prefix plain-coherent t u v = aligned-preserves refl
Coherence.suffix plain-coherent t u v = aligned-preserves refl

private
  substituted? : {n : Nat} {a b : Term n} {p q : Sequence a b} → Atom p q → Bool
  substituted? (root term) = false
  substituted? (duplicate c step) = false
  substituted? (erase-condition t step) = false
  substituted? (exchange c left right) = false
  substituted? (substituted-atom σ atom) = true
  substituted? (under-atom k atom) = false
  substituted? (before-atom r atom) = false
  substituted? (after-atom atom r) = false

  selected : Bool → (base ∷ base ∷ []) ≡ (base ∷ base ∷ [])
  selected false = refl
  selected true i = turn i ∷ base ∷ []

winding : AtomicInterchange target
AtomicInterchange.commute winding u v = selected true

winding-coherent : Coherence target actions winding alignments
Coherence.substitution winding-coherent σ u v = aligned-preserves (selected true)
Coherence.context winding-coherent k u v = aligned-preserves (selected true)
Coherence.prefix winding-coherent t u v = aligned-preserves (selected true)
Coherence.suffix winding-coherent t u v = aligned-preserves (selected true)

twisted : AtomicInterchange target
AtomicInterchange.commute twisted u v = selected (substituted? u)

head : Word → Circle
head [] = base
head (x ∷ _) = x

module IdentitySubstitution {n : Nat} (term : Term n) where
  left-atom : Atom (true-route (branch (lit true) term term)) (same-route (branch (lit true) term term))
  left-atom = root (branch (lit true) term term)

  right-atom : Atom (true-route term) (same-route term)
  right-atom = root term

  SelectedCoherence : Set
  SelectedCoherence = Aligned.Coherent (Alignments.substitution alignments param left-atom right-atom)
    (TransportedInterchange.substitution target actions twisted param left-atom right-atom)
    (AtomicInterchange.commute twisted (substituted-atom param left-atom) (substituted-atom param right-atom))

  obstruction : SelectedCoherence → Empty
  obstruction chosen = turn-distinct
    (λ i j → head (compose (inverse chosen)
      (Coherence.substitution plain-coherent param left-atom right-atom) i j))

no-twisted-coherence : Coherence target actions twisted alignments → Empty
no-twisted-coherence coherent = IdentitySubstitution.obstruction term
  (Coherence.substitution coherent param (IdentitySubstitution.left-atom term)
    (IdentitySubstitution.right-atom term))
  where
    term : Term zero
    term = lit true

coherence-not-automatic : ((P : Target) → (A : Actions P) → (I : AtomicInterchange P) →
  (L : Alignments P) → Coherence P A I L) → Empty
coherence-not-automatic supply = no-twisted-coherence (supply target actions twisted alignments)

interchanges-distinct : twisted ≡ plain → Empty
interchanges-distinct equal = no-twisted-coherence
  (along (λ choice → Coherence target actions choice alignments) (inverse equal) plain-coherent)

winding-distinct : winding ≡ plain → Empty
winding-distinct equal = turn-distinct
  (λ i j → head (AtomicInterchange.commute (equal i)
    (IdentitySubstitution.left-atom term) (IdentitySubstitution.right-atom term) j))
  where
    term : Term zero
    term = lit true
