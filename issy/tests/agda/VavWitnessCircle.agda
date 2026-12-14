{-# OPTIONS --safe --cubical #-}
module VavWitnessCircle where

open import Agda.Primitive.Cubical using (i0; i1) renaming (primIMax to _∨_; primINeg to ~_)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Builtin.Cubical.Glue using (primGlue; _≃_; isEquiv; equiv-proof)
open import Agda.Builtin.Sigma using (_,_; fst; snd)
open import Agda.Builtin.Unit using (⊤; tt)
open import Vav.Boolean using (Bool; true; false; paths-equal)
open import Cubical.Transport using (refl; inverse; compose; along; along-refl)
open import VavRewriteSpec using (Empty)

private
  flip : Bool → Bool
  flip true = false
  flip false = true

  Family : Bool → Set
  Family true = ⊤
  Family false = Empty

  true-not-false : true ≡ false → Empty
  true-not-false p = along Family p tt

  absurd : {A : Set} → Empty → A
  absurd ()

  flip-equiv : Bool ≃ Bool
  fst flip-equiv = flip
  fst (equiv-proof (snd flip-equiv) true) = false , refl
  fst (equiv-proof (snd flip-equiv) false) = true , refl
  snd (equiv-proof (snd flip-equiv) true) (false , p) i = false , paths-equal refl p i
  snd (equiv-proof (snd flip-equiv) true) (true , p) = absurd (true-not-false (inverse p))
  snd (equiv-proof (snd flip-equiv) false) (true , p) i = true , paths-equal refl p i
  snd (equiv-proof (snd flip-equiv) false) (false , p) = absurd (true-not-false p)

  identity-equiv : Bool ≃ Bool
  fst identity-equiv b = b
  fst (equiv-proof (snd identity-equiv) b) = b , refl
  snd (equiv-proof (snd identity-equiv) b) (x , p) i = p (~ i) , λ j → p (~ i ∨ j)

  flip-line : Bool ≡ Bool
  flip-line i = primGlue Bool {φ = ~ i ∨ i}
    (λ { (i = i0) → Bool; (i = i1) → Bool })
    (λ { (i = i0) → flip-equiv; (i = i1) → identity-equiv })

-- The double cover distinguishes this loop from reflexivity.
data Circle : Set where
  base : Circle
  turn : base ≡ base

cover : Circle → Set
cover base = Bool
cover (turn i) = flip-line i

turn-flips : along cover turn true ≡ false
turn-flips = refl

turn-distinct : turn ≡ refl → Empty
turn-distinct equal = true-not-false
  (compose (inverse (along-refl {x = base} cover true))
    (compose (λ i → along cover (equal (~ i)) true) turn-flips))
