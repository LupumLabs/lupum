{-# OPTIONS --safe --cubical #-}

module VavActionParameters where

open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Primitive.Cubical renaming (primINeg to ~_)
open import Cubical.Transport using (refl; along)
open import Vav.Target using (Term; param)
open import VavRewriteSpec
open import VavSequenceActions
open import VavComparisonSpec using (Vertical)
open import VavComparisonTarget using (Target)
open import VavComparisonAction using (Actions; VerticalMap; Lift)
open import VavSquareCoherence using (Alignment; module Aligned)
import VavAlignedTransport as Transport

-- A boundary path moves both terms and both parallel routes together.
record Boundary (n : Nat) : Set where
  constructor boundary
  field
    source destination : Term n
    first last : Sequence source destination

substitution-boundary : {n m : Nat} → Substitution n m → Boundary m → Boundary n
substitution-boundary σ (boundary a b p q) =
  boundary (substitute σ a) (substitute σ b) (substitute-sequence σ p) (substitute-sequence σ q)

context-boundary : {n : Nat} → Context n → Boundary n → Boundary n
context-boundary k (boundary a b p q) = boundary (plug k a) (plug k b) (under-sequence k p) (under-sequence k q)

prefix-boundary : {n : Nat} → (B : Boundary n) → {a : Term n} → Sequence a (Boundary.source B) → Boundary n
prefix-boundary (boundary b c p q) {a} t = boundary a c (append t p) (append t q)

suffix-boundary : {n : Nat} → (B : Boundary n) → {c : Term n} → Sequence (Boundary.destination B) c → Boundary n
suffix-boundary (boundary a b p q) {c} t = boundary a c (append p t) (append q t)

substitution-id : {n : Nat} → (B : Boundary n) → substitution-boundary param B ≡ B
substitution-id (boundary a b p q) i =
  boundary (substitute-id a i) (substitute-id b i) (substitute-sequence-id p i) (substitute-sequence-id q i)

substitution-compose : {l m n : Nat} → (σ : Substitution l m) → (τ : Substitution m n) → (B : Boundary n) →
  substitution-boundary σ (substitution-boundary τ B) ≡ substitution-boundary (λ x → substitute σ (τ x)) B
substitution-compose σ τ (boundary a b p q) i = boundary (substitute-compose σ τ a i) (substitute-compose σ τ b i)
  (substitute-sequence-compose σ τ p i) (substitute-sequence-compose σ τ q i)

context-id : {n : Nat} → (B : Boundary n) → context-boundary hole B ≡ B
context-id (boundary a b p q) i = boundary a b (under-sequence-id p i) (under-sequence-id q i)

context-compose : {n : Nat} → (outer inner : Context n) → (B : Boundary n) →
  context-boundary outer (context-boundary inner B) ≡ context-boundary (compose-context outer inner) B
context-compose outer inner (boundary a b p q) i = boundary (plug-compose outer inner a (~ i)) (plug-compose outer inner b (~ i))
  (under-sequence-compose outer inner p (~ i)) (under-sequence-compose outer inner q (~ i))

prefix-id : {n : Nat} → (B : Boundary n) → prefix-boundary B done ≡ B
prefix-id (boundary a b p q) = refl

prefix-compose : {n : Nat} → (B : Boundary n) → {a b : Term n} →
  (outer : Sequence a b) → (inner : Sequence b (Boundary.source B)) →
  prefix-boundary (prefix-boundary B inner) outer ≡ prefix-boundary B (append outer inner)
prefix-compose (boundary b c p q) outer inner i =
  boundary _ c (append-assoc outer inner p (~ i)) (append-assoc outer inner q (~ i))

suffix-id : {n : Nat} → (B : Boundary n) → suffix-boundary B done ≡ B
suffix-id (boundary a b p q) i = boundary a b (append-done p i) (append-done q i)

suffix-compose : {n : Nat} → (B : Boundary n) → {c d : Term n} →
  (inner : Sequence (Boundary.destination B) c) → (outer : Sequence c d) →
  suffix-boundary (suffix-boundary B inner) outer ≡ suffix-boundary B (append inner outer)
suffix-compose (boundary a b p q) inner outer i = boundary a _ (append-assoc p inner outer i) (append-assoc q inner outer i)

Hom : (target : Target) → {n : Nat} → Boundary n → Set
Hom target (boundary a b p q) = Vertical.Hom (Target.vertical target a b) p q

module Action (target : Target) (actions : Actions target) where
  substitution : {n m : Nat} → (σ : Substitution n m) → (B : Boundary m) → Hom target B → Hom target (substitution-boundary σ B)
  substitution σ (boundary a b p q) = VerticalMap.map (Lift.action (Actions.substitution actions σ))

  context : {n : Nat} → (k : Context n) → (B : Boundary n) → Hom target B → Hom target (context-boundary k B)
  context k (boundary a b p q) = VerticalMap.map (Lift.action (Actions.context actions k))

  prefix : {n : Nat} → (B : Boundary n) → {a : Term n} → (t : Sequence a (Boundary.source B)) →
    Hom target B → Hom target (prefix-boundary B t)
  prefix (boundary b c p q) t = VerticalMap.map (Lift.action (Actions.prefix actions t))

  suffix : {n : Nat} → (B : Boundary n) → {c : Term n} → (t : Sequence (Boundary.destination B) c) →
    Hom target B → Hom target (suffix-boundary B t)
  suffix (boundary a b p q) t = VerticalMap.map (Lift.action (Actions.suffix actions t))

record MapAgreement {A B : Set} (f g : A → B) : Set where
  field
    pointwise : (x : A) → f x ≡ g x

  alignment : (x y : A) → Alignment f x y (g x) (g y)
  alignment = Transport.homotopy-alignment f g pointwise

  witness : {x y : A} → (w : x ≡ y) → Aligned.path (alignment x y) w ≡ (λ i → g (w i))
  witness = Transport.homotopy-path f g pointwise

record Laws (target : Target) (actions : Actions target) : Set where
  module A = Action target actions
  field
    substitution-identity : {n : Nat} → (B : Boundary n) →
      MapAgreement (λ x → along (Hom target) (substitution-id B) (A.substitution param B x)) (λ x → x)
    substitution-composition : {l m n : Nat} → (σ : Substitution l m) → (τ : Substitution m n) → (B : Boundary n) →
      MapAgreement (λ x → along (Hom target) (substitution-compose σ τ B)
        (A.substitution σ (substitution-boundary τ B) (A.substitution τ B x)))
        (A.substitution (λ x → substitute σ (τ x)) B)
    context-identity : {n : Nat} → (B : Boundary n) →
      MapAgreement (λ x → along (Hom target) (context-id B) (A.context hole B x)) (λ x → x)
    context-composition : {n : Nat} → (outer inner : Context n) → (B : Boundary n) →
      MapAgreement (λ x → along (Hom target) (context-compose outer inner B)
        (A.context outer (context-boundary inner B) (A.context inner B x))) (A.context (compose-context outer inner) B)
    prefix-identity : {n : Nat} → (B : Boundary n) →
      MapAgreement (λ x → along (Hom target) (prefix-id B) (A.prefix B done x)) (λ x → x)
    prefix-composition : {n : Nat} → (B : Boundary n) → {a b : Term n} →
      (outer : Sequence a b) → (inner : Sequence b (Boundary.source B)) →
      MapAgreement (λ x → along (Hom target) (prefix-compose B outer inner)
        (A.prefix (prefix-boundary B inner) outer (A.prefix B inner x))) (A.prefix B (append outer inner))
    suffix-identity : {n : Nat} → (B : Boundary n) →
      MapAgreement (λ x → along (Hom target) (suffix-id B) (A.suffix B done x)) (λ x → x)
    suffix-composition : {n : Nat} → (B : Boundary n) → {c d : Term n} →
      (inner : Sequence (Boundary.destination B) c) → (outer : Sequence c d) →
      MapAgreement (λ x → along (Hom target) (suffix-compose B inner outer)
        (A.suffix (suffix-boundary B inner) outer (A.suffix B inner x))) (A.suffix B (append inner outer))
