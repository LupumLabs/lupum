{-# OPTIONS --safe --cubical #-}

module Vav.Boolean where

open import Agda.Builtin.Bool public using (Bool; true; false)
open import Agda.Primitive using (Level)
open import Agda.Primitive.Cubical using (i0; primTransp; primIMin)
open import Agda.Builtin.Cubical.Path using (_≡_)

choose : Bool → Bool → Bool → Bool
choose true yes no = yes
choose false yes no = no

private
  data Empty {ℓ : Level} : Set ℓ where

  refl : {value : Bool} → value ≡ value
  refl {value} i = value

  path-induction : {ℓ : Level} {left : Bool}
    (Family : (right : Bool) → left ≡ right → Set ℓ) →
    Family left refl → {right : Bool} → (path : left ≡ right) → Family right path
  path-induction Family base path =
    primTransp (λ i → Family (path i) (λ j → path (primIMin i j))) i0 base

  -- Disjoint constructors contract Boolean loops without assuming K for other carriers.
  loop-induction : {ℓ : Level} {value : Bool} (Family : value ≡ value → Set ℓ) →
    Family refl → (path : value ≡ value) → Family path
  loop-induction {value = false} Family base =
    path-induction (λ { false path → Family path ; true _ → Empty }) base
  loop-induction {value = true} Family base =
    path-induction (λ { true path → Family path ; false _ → Empty }) base

paths-equal : {left right : Bool} → (first second : left ≡ right) → first ≡ second
paths-equal first = path-induction (λ _ path → ∀ other → path ≡ other)
  (loop-induction (λ path → refl ≡ path) (λ i → refl)) first
