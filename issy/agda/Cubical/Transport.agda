{-# OPTIONS --safe --cubical #-}

module Cubical.Transport where

open import Agda.Primitive using (Level)
open import Agda.Primitive.Cubical using (i0; i1; primTransp; primHComp)
  renaming (primIMin to _∧_; primIMax to _∨_; primINeg to ~_)
open import Agda.Builtin.Cubical.Path using (_≡_; PathP)

private
  variable
    ℓ ℓ′ : Level
    A : Set ℓ
    x y z : A

refl : x ≡ x
refl {x = x} i = x

inverse : x ≡ y → y ≡ x
inverse path i = path (~ i)

compose : x ≡ y → y ≡ z → x ≡ z
compose {z = z} left right i =
  primHComp (λ j → λ { (i = i0) → left (~ j)
                     ; (i = i1) → z }) (right i)

private
  compose-fill : (left : x ≡ y) (right : y ≡ z) →
    PathP (λ i → left (~ i) ≡ z) right (compose left right)
  compose-fill {z = z} left right i j =
    primHComp (λ k → λ { (j = i0) → left (~ (i ∧ k))
                       ; (j = i1) → z
                       ; (i = i0) → right j }) (right j)

along : (Family : A → Set ℓ′) → x ≡ y → Family x → Family y
along Family path witness = primTransp (λ i → Family (path i)) i0 witness

along-refl : (Family : A → Set ℓ′) → (witness : Family x) →
  along Family refl witness ≡ witness
along-refl {x = x} Family witness i = primTransp (λ _ → Family x) i witness

private
  forward-fill : (Family : A → Set ℓ′) (path : x ≡ y) →
    PathP (λ i → Family x → Family (path i)) (λ witness → witness) (along Family path)
  forward-fill Family path i witness =
    primTransp (λ j → Family (path (i ∧ j))) (~ i) witness

  backward-fill : (Family : A → Set ℓ′) (path : x ≡ y) →
    PathP (λ i → Family (path i) → Family x) (λ witness → witness) (along Family (inverse path))
  backward-fill Family path i witness =
    primTransp (λ j → Family (path (i ∧ ~ j))) (~ i) witness

along-compose : (Family : A → Set ℓ′) (left : x ≡ y) (right : y ≡ z)
  (witness : Family x) →
  along Family (compose left right) witness ≡ along Family right (along Family left witness)
along-compose Family left right witness i =
  along Family (compose-fill left right (~ i)) (forward-fill Family left i witness)

along-inverse-left : (Family : A → Set ℓ′) (path : x ≡ y) (witness : Family x) →
  along Family (inverse path) (along Family path witness) ≡ witness
along-inverse-left Family path witness i =
  backward-fill Family path (~ i) (forward-fill Family path (~ i) witness)

along-inverse-right : (Family : A → Set ℓ′) (path : x ≡ y) (witness : Family y) →
  along Family path (along Family (inverse path) witness) ≡ witness
along-inverse-right Family path = along-inverse-left Family (inverse path)

along-cong : (Family : A → Set ℓ′) {left right : x ≡ y} → left ≡ right →
  (witness : Family x) → along Family left witness ≡ along Family right witness
along-cong Family paths witness i = along Family (paths i) witness

along-reindex : {B : Set ℓ′} {ℓ″ : Level} (map : A → B) (Family : B → Set ℓ″)
  (path : x ≡ y) (witness : Family (map x)) →
  along (λ value → Family (map value)) path witness ≡
    along Family (λ i → map (path i)) witness
along-reindex map Family path witness = refl

along-map : {ℓ″ : Level} (Source : A → Set ℓ′) (Target : A → Set ℓ″)
  (map : (value : A) → Source value → Target value) (path : x ≡ y)
  (witness : Source x) →
  map y (along Source path witness) ≡ along Target path (map x witness)
along-map Source Target map path witness i =
  primTransp (λ j → Target (path (~ i ∨ j))) (~ i)
    (map (path (~ i)) (forward-fill Source path (~ i) witness))
