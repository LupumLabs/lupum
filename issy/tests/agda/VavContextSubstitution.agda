{-# OPTIONS --safe --cubical #-}

module VavContextSubstitution where

open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Cubical.Path using (_≡_; PathP)
open import Cubical.Transport using (refl)
open import Vav.Target using (Term; param; branch)
open import VavRewriteSpec

-- The hole stays single; every fixed side term changes scope with the substitution.
substitute-context : {m n : Nat} → Substitution m n → Context n → Context m
substitute-context σ hole = hole
substitute-context σ (condition-context k t u) =
  condition-context (substitute-context σ k) (substitute σ t) (substitute σ u)
substitute-context σ (yes-context c k u) =
  yes-context (substitute σ c) (substitute-context σ k) (substitute σ u)
substitute-context σ (no-context c t k) =
  no-context (substitute σ c) (substitute σ t) (substitute-context σ k)

substitute-context-id : {n : Nat} → (k : Context n) → substitute-context param k ≡ k
substitute-context-id hole = refl
substitute-context-id (condition-context k t u) i =
  condition-context (substitute-context-id k i) (substitute-id t i) (substitute-id u i)
substitute-context-id (yes-context c k u) i =
  yes-context (substitute-id c i) (substitute-context-id k i) (substitute-id u i)
substitute-context-id (no-context c t k) i =
  no-context (substitute-id c i) (substitute-id t i) (substitute-context-id k i)

substitute-context-compose : {l m n : Nat} → (σ : Substitution l m) → (τ : Substitution m n) →
  (k : Context n) → substitute-context σ (substitute-context τ k) ≡
    substitute-context (λ x → substitute σ (τ x)) k
substitute-context-compose σ τ hole = refl
substitute-context-compose σ τ (condition-context k t u) i =
  condition-context (substitute-context-compose σ τ k i) (substitute-compose σ τ t i) (substitute-compose σ τ u i)
substitute-context-compose σ τ (yes-context c k u) i =
  yes-context (substitute-compose σ τ c i) (substitute-context-compose σ τ k i) (substitute-compose σ τ u i)
substitute-context-compose σ τ (no-context c t k) i =
  no-context (substitute-compose σ τ c i) (substitute-compose σ τ t i) (substitute-context-compose σ τ k i)

substitute-compose-context : {m n : Nat} → (σ : Substitution m n) → (outer inner : Context n) →
  substitute-context σ (compose-context outer inner) ≡
    compose-context (substitute-context σ outer) (substitute-context σ inner)
substitute-compose-context σ hole inner = refl
substitute-compose-context σ (condition-context outer t u) inner i =
  condition-context (substitute-compose-context σ outer inner i) (substitute σ t) (substitute σ u)
substitute-compose-context σ (yes-context c outer u) inner i =
  yes-context (substitute σ c) (substitute-compose-context σ outer inner i) (substitute σ u)
substitute-compose-context σ (no-context c t outer) inner i =
  no-context (substitute σ c) (substitute σ t) (substitute-compose-context σ outer inner i)

substitute-plug : {m n : Nat} → (σ : Substitution m n) → (k : Context n) → (t : Term n) →
  substitute σ (plug k t) ≡ plug (substitute-context σ k) (substitute σ t)
substitute-plug σ hole t = refl
substitute-plug σ (condition-context k t u) value i =
  branch (substitute-plug σ k value i) (substitute σ t) (substitute σ u)
substitute-plug σ (yes-context c k u) value i =
  branch (substitute σ c) (substitute-plug σ k value i) (substitute σ u)
substitute-plug σ (no-context c t k) value i =
  branch (substitute σ c) (substitute σ t) (substitute-plug σ k value i)

substitute-under-step : {m n : Nat} → (σ : Substitution m n) → (k : Context n) →
  {a b : Term n} → (step : Step a b) →
  PathP (λ i → Step (substitute-plug σ k a i) (substitute-plug σ k b i))
    (substitute-step σ (under-step k step))
    (under-step (substitute-context σ k) (substitute-step σ step))
substitute-under-step σ hole step = refl
substitute-under-step σ (condition-context k t u) step i =
  in-condition (substitute σ t) (substitute σ u) (substitute-under-step σ k step i)
substitute-under-step σ (yes-context c k u) step i =
  in-yes (substitute σ c) (substitute σ u) (substitute-under-step σ k step i)
substitute-under-step σ (no-context c t k) step i =
  in-no (substitute σ c) (substitute σ t) (substitute-under-step σ k step i)

substitute-under-sequence : {m n : Nat} → (σ : Substitution m n) → (k : Context n) →
  {a b : Term n} → (path : Sequence a b) →
  PathP (λ i → Sequence (substitute-plug σ k a i) (substitute-plug σ k b i))
    (substitute-sequence σ (under-sequence k path))
    (under-sequence (substitute-context σ k) (substitute-sequence σ path))
substitute-under-sequence σ k done i = done
substitute-under-sequence σ k (next step rest) i =
  next (substitute-under-step σ k step i) (substitute-under-sequence σ k rest i)
