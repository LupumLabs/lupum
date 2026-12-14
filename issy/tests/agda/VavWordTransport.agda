{-# OPTIONS --safe --cubical #-}

module VavWordTransport where

open import Agda.Primitive.Cubical using (primTransp; i0)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Cubical.Transport using (refl; compose)
import VavAlignedTransport as Transport

-- This is the fold-equivariance path of a two-atom word, not an arbitrary loop.
two-loop : {A : Set} → (a b : A) → (a ∷ b ∷ []) ≡ (a ∷ b ∷ [])
two-loop a b = compose refl (λ i → a ∷ compose refl (refl {x = b ∷ []}) i)

two-loop-null : {A : Set} → (a b : A) → two-loop a b ≡ refl
two-loop-null a b = compose (Transport.compose-left-unit (λ i → a ∷ compose refl (refl {x = b ∷ []}) i))
  (λ i j → a ∷ Transport.compose-left-unit (refl {x = b ∷ []}) i j)

shift : {A : Set} → List A → List A
shift {A} value = primTransp (λ _ → List A) i0 value

unshift : {A : Set} → (value : List A) → shift value ≡ value
unshift {A} value i = primTransp (λ _ → List A) i value
