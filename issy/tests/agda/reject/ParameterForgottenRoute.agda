{-# OPTIONS --safe --cubical #-}
module ParameterForgottenRoute where
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Cubical.Transport using (along)
open import Vav.Target using (Term)
open import VavRewriteSpec
open import VavComparisonSpec using (Chain)

-- Suffix identity must transport the second route as well as the first.
bad : {n : Nat} {a b : Term n} → (p q : Sequence a b) →
  Chain (append p done) (append q done) → Chain p q
bad p q value = along (λ first → Chain first (append q done)) (append-done p) value
