{-# OPTIONS --safe --cubical #-}

module SquareArbitraryWitness where

open import Agda.Builtin.Cubical.Path using (_≡_)
open import Cubical.Transport using (refl)
open import VavSquareCoherence

bad : {A : Set} {x y : A} → (p q : x ≡ y) →
  Aligned.Coherent {map = λ (value : A) → value} (record { first = refl; last = refl }) p q
bad p q = refl
