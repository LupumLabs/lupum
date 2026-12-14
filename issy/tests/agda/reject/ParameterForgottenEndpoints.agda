{-# OPTIONS --safe --cubical #-}
module ParameterForgottenEndpoints where
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Vav.Target using (Term)
open import VavRewriteSpec
open import VavSequenceActions

-- Composition changes the term indices; a homogeneous route path cannot omit that transport.
bad : {l m n : Nat} → (σ : Substitution l m) → (τ : Substitution m n) →
  {a b : Term n} → (p : Sequence a b) →
  substitute-sequence σ (substitute-sequence τ p) ≡ substitute-sequence (λ x → substitute σ (τ x)) p
bad σ τ p = substitute-sequence-compose σ τ p
