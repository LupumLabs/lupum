{-# OPTIONS --safe --cubical #-}

module VavMixedActions where

open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Cubical.Transport using (compose; inverse; along; along-compose; along-map)
open import Vav.Target using (param)
open import VavRewriteSpec
open import VavContextSubstitution
open import VavActionParameters
open import VavComparisonTarget using (Target)
open import VavComparisonAction using (Actions)

mixed-boundary : {m n : Nat} → (σ : Substitution m n) → (k : Context n) → (B : Boundary n) →
  substitution-boundary σ (context-boundary k B) ≡
    context-boundary (substitute-context σ k) (substitution-boundary σ B)
mixed-boundary σ k (boundary a b p q) i = boundary
  (substitute-plug σ k a i) (substitute-plug σ k b i)
  (substitute-under-sequence σ k p i) (substitute-under-sequence σ k q i)

-- This law is additional evidence about a target; raw action wrappers remain distinct.
record MixedLaws (target : Target) (actions : Actions target) : Set where
  module A = Action target actions
  field
    substitution-context : {m n : Nat} → (σ : Substitution m n) → (k : Context n) → (B : Boundary n) →
      MapAgreement (λ x → along (Hom target) (mixed-boundary σ k B)
        (A.substitution σ (context-boundary k B) (A.context k B x)))
        (λ x → A.context (substitute-context σ k) (substitution-boundary σ B) (A.substitution σ B x))

insertion-boundary : {m n : Nat} → Context m → Substitution m n → Boundary n → Boundary m
insertion-boundary k σ B = context-boundary k (substitution-boundary σ B)

insertion-id : {n : Nat} → (B : Boundary n) → insertion-boundary hole param B ≡ B
insertion-id B = compose (λ i → context-boundary hole (substitution-id B i)) (context-id B)

module InsertionComposition {l m n : Nat}
  (outer : Context l) (τ : Substitution l m) (inner : Context m) (σ : Substitution m n)
  (B : Boundary n) where

  moved = substitute-context τ inner
  composite-substitution : Substitution l n
  composite-substitution x = substitute τ (σ x)
  composite-context = compose-context outer moved

  source = insertion-boundary outer τ (insertion-boundary inner σ B)
  middle₁ = context-boundary outer (context-boundary moved (substitution-boundary τ (substitution-boundary σ B)))
  middle₂ = context-boundary outer (context-boundary moved (substitution-boundary composite-substitution B))
  destination = insertion-boundary composite-context composite-substitution B

  first : source ≡ middle₁
  first i = context-boundary outer (mixed-boundary τ inner (substitution-boundary σ B) i)

  second : middle₁ ≡ middle₂
  second i = context-boundary outer (context-boundary moved (substitution-compose τ σ B i))

  third : middle₂ ≡ destination
  third = context-compose outer moved (substitution-boundary composite-substitution B)

  boundary-path : source ≡ destination
  boundary-path = compose first (compose second third)

private
  compose-agreement : {I X : Set} → (F : I → Set) → {a b c : I} →
    (p : a ≡ b) → (q : b ≡ c) → (f : X → F a) → (g : X → F b) → (h : X → F c) →
    MapAgreement (λ x → along F p (f x)) g → MapAgreement (λ x → along F q (g x)) h →
    MapAgreement (λ x → along F (compose p q) (f x)) h
  MapAgreement.pointwise (compose-agreement F p q f g h first second) x =
    compose (along-compose F p q (f x))
      (compose (λ i → along F q (MapAgreement.pointwise first x i)) (MapAgreement.pointwise second x))

module Derived (target : Target) (actions : Actions target)
  (laws : Laws target actions) (mixed : MixedLaws target actions) where
  module A = Action target actions

  insertion : {m n : Nat} → (k : Context m) → (σ : Substitution m n) → (B : Boundary n) →
    Hom target B → Hom target (insertion-boundary k σ B)
  insertion k σ B x = A.context k (substitution-boundary σ B) (A.substitution σ B x)

  insertion-identity : {n : Nat} → (B : Boundary n) →
    MapAgreement (λ x → along (Hom target) (insertion-id B) (insertion hole param B x)) (λ x → x)
  insertion-identity B = compose-agreement (Hom target)
    (λ i → context-boundary hole (substitution-id B i)) (context-id B)
    (insertion hole param B) (A.context hole B) (λ x → x) first (Laws.context-identity laws B)
    where
      first : MapAgreement
        (λ x → along (Hom target) (λ i → context-boundary hole (substitution-id B i)) (insertion hole param B x))
        (A.context hole B)
      MapAgreement.pointwise first x = compose
        (inverse (along-map (Hom target) (λ D → Hom target (context-boundary hole D))
          (A.context hole) (substitution-id B) (A.substitution param B x)))
        (λ i → A.context hole B (MapAgreement.pointwise (Laws.substitution-identity laws B) x i))

  module At {l m n : Nat} (outer : Context l) (τ : Substitution l m)
    (inner : Context m) (σ : Substitution m n) (B : Boundary n) where
    module C = InsertionComposition outer τ inner σ B

    successive : Hom target B → Hom target C.source
    successive x = insertion outer τ (insertion-boundary inner σ B) (insertion inner σ B x)

    combined : Hom target B → Hom target C.destination
    combined = insertion C.composite-context C.composite-substitution B

    private
      nested-substitution : Hom target B → Hom target (substitution-boundary τ (substitution-boundary σ B))
      nested-substitution x = A.substitution τ (substitution-boundary σ B) (A.substitution σ B x)

      contexts : {k : Nat} → (d c : Context k) → (D : Boundary k) →
        Hom target D → Hom target (context-boundary d (context-boundary c D))
      contexts d c D x = A.context d (context-boundary c D) (A.context c D x)

      stage₁ : Hom target B → Hom target C.middle₁
      stage₁ x = contexts outer C.moved _ (nested-substitution x)

      stage₂ : Hom target B → Hom target C.middle₂
      stage₂ x = contexts outer C.moved _ (A.substitution C.composite-substitution B x)

      first-agreement : MapAgreement (λ x → along (Hom target) C.first (successive x)) stage₁
      MapAgreement.pointwise first-agreement x = compose
        (inverse (along-map (Hom target) (λ D → Hom target (context-boundary outer D))
          (A.context outer) (mixed-boundary τ inner (substitution-boundary σ B))
          (A.substitution τ (context-boundary inner (substitution-boundary σ B))
            (A.context inner (substitution-boundary σ B) (A.substitution σ B x)))))
        (λ i → A.context outer _
          (MapAgreement.pointwise (MixedLaws.substitution-context mixed τ inner (substitution-boundary σ B))
            (A.substitution σ B x) i))

      second-agreement : MapAgreement (λ x → along (Hom target) C.second (stage₁ x)) stage₂
      MapAgreement.pointwise second-agreement x = compose
        (inverse (along-map (Hom target)
          (λ D → Hom target (context-boundary outer (context-boundary C.moved D)))
          (contexts outer C.moved) (substitution-compose τ σ B) (nested-substitution x)))
        (λ i → contexts outer C.moved _
          (MapAgreement.pointwise (Laws.substitution-composition laws τ σ B) x i))

      third-agreement : MapAgreement (λ x → along (Hom target) C.third (stage₂ x)) combined
      MapAgreement.pointwise third-agreement x = MapAgreement.pointwise
        (Laws.context-composition laws outer C.moved (substitution-boundary C.composite-substitution B))
        (A.substitution C.composite-substitution B x)

    composition : MapAgreement (λ x → along (Hom target) C.boundary-path (successive x)) combined
    composition = compose-agreement (Hom target) C.first (compose C.second C.third)
      successive stage₁ combined first-agreement
      (compose-agreement (Hom target) C.second C.third stage₁ stage₂ combined second-agreement third-agreement)
