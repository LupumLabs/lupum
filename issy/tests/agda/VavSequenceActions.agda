{-# OPTIONS --safe --cubical #-}

module VavSequenceActions where

open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Cubical.Path using (_≡_; PathP)
open import Cubical.Transport using (refl)
open import Vav.Target using (Term; param)
open import VavRewriteSpec

substitute-step-id : {n : Nat} {a b : Term n} → (step : Step a b) →
  PathP (λ i → Step (substitute-id a i) (substitute-id b i)) (substitute-step param step) step
substitute-step-id (select-true t u) i = select-true (substitute-id t i) (substitute-id u i)
substitute-step-id (select-false t u) i = select-false (substitute-id t i) (substitute-id u i)
substitute-step-id (same-branches c t) i = same-branches (substitute-id c i) (substitute-id t i)
substitute-step-id (in-condition t u step) i = in-condition (substitute-id t i) (substitute-id u i) (substitute-step-id step i)
substitute-step-id (in-yes c u step) i = in-yes (substitute-id c i) (substitute-id u i) (substitute-step-id step i)
substitute-step-id (in-no c t step) i = in-no (substitute-id c i) (substitute-id t i) (substitute-step-id step i)

substitute-sequence-id : {n : Nat} {a b : Term n} → (path : Sequence a b) →
  PathP (λ i → Sequence (substitute-id a i) (substitute-id b i)) (substitute-sequence param path) path
substitute-sequence-id done i = done
substitute-sequence-id (next step rest) i = next (substitute-step-id step i) (substitute-sequence-id rest i)

substitute-step-compose : {l m n : Nat} → (σ : Substitution l m) → (τ : Substitution m n) →
  {a b : Term n} → (step : Step a b) →
  PathP (λ i → Step (substitute-compose σ τ a i) (substitute-compose σ τ b i))
    (substitute-step σ (substitute-step τ step)) (substitute-step (λ x → substitute σ (τ x)) step)
substitute-step-compose σ τ (select-true t u) i = select-true (substitute-compose σ τ t i) (substitute-compose σ τ u i)
substitute-step-compose σ τ (select-false t u) i = select-false (substitute-compose σ τ t i) (substitute-compose σ τ u i)
substitute-step-compose σ τ (same-branches c t) i = same-branches (substitute-compose σ τ c i) (substitute-compose σ τ t i)
substitute-step-compose σ τ (in-condition t u step) i =
  in-condition (substitute-compose σ τ t i) (substitute-compose σ τ u i) (substitute-step-compose σ τ step i)
substitute-step-compose σ τ (in-yes c u step) i =
  in-yes (substitute-compose σ τ c i) (substitute-compose σ τ u i) (substitute-step-compose σ τ step i)
substitute-step-compose σ τ (in-no c t step) i =
  in-no (substitute-compose σ τ c i) (substitute-compose σ τ t i) (substitute-step-compose σ τ step i)

substitute-sequence-compose : {l m n : Nat} → (σ : Substitution l m) → (τ : Substitution m n) →
  {a b : Term n} → (path : Sequence a b) →
  PathP (λ i → Sequence (substitute-compose σ τ a i) (substitute-compose σ τ b i))
    (substitute-sequence σ (substitute-sequence τ path)) (substitute-sequence (λ x → substitute σ (τ x)) path)
substitute-sequence-compose σ τ done i = done
substitute-sequence-compose σ τ (next step rest) i =
  next (substitute-step-compose σ τ step i) (substitute-sequence-compose σ τ rest i)

under-sequence-id : {n : Nat} {a b : Term n} → (path : Sequence a b) → under-sequence hole path ≡ path
under-sequence-id done = refl
under-sequence-id (next step rest) i = next step (under-sequence-id rest i)

under-step-compose : {n : Nat} → (outer inner : Context n) → {a b : Term n} → (step : Step a b) →
  PathP (λ i → Step (plug-compose outer inner a i) (plug-compose outer inner b i))
    (under-step (compose-context outer inner) step) (under-step outer (under-step inner step))
under-step-compose hole inner step = refl
under-step-compose (condition-context outer t u) inner step i = in-condition t u (under-step-compose outer inner step i)
under-step-compose (yes-context c outer u) inner step i = in-yes c u (under-step-compose outer inner step i)
under-step-compose (no-context c t outer) inner step i = in-no c t (under-step-compose outer inner step i)

under-sequence-compose : {n : Nat} → (outer inner : Context n) → {a b : Term n} → (path : Sequence a b) →
  PathP (λ i → Sequence (plug-compose outer inner a i) (plug-compose outer inner b i))
    (under-sequence (compose-context outer inner) path) (under-sequence outer (under-sequence inner path))
under-sequence-compose outer inner done i = done
under-sequence-compose outer inner (next step rest) i =
  next (under-step-compose outer inner step i) (under-sequence-compose outer inner rest i)
