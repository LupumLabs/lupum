{-# OPTIONS --safe --cubical #-}

module VavBoolSpec where

open import Vav.Boolean using (Bool; true; false; choose)
open import Agda.Builtin.Cubical.Path using (_≡_)

meet : Bool → Bool → Bool
meet x y = choose x y false

-- The value law distinguishes conjunction from other commutative operations.
record Meet (f : Bool → Bool → Bool) : Set where
  field
    value : (x y : Bool) → f x y ≡ meet x y
    commutative : (x y : Bool) → f x y ≡ f y x

commute : (x y : Bool) → meet x y ≡ meet y x
commute true true i = true
commute true false i = false
commute false true i = false
commute false false i = false

meet-contract : Meet meet
Meet.value meet-contract x y i = meet x y
Meet.commutative meet-contract = commute

select : Bool → Bool → Bool
select x y = choose (choose x false true) (choose y true x) (choose x y false)

Select : (Bool → Bool → Bool) → Set
Select f = (x y : Bool) → f x y ≡ y

select-contract : Select select
select-contract true y i = y
select-contract false true i = true
select-contract false false i = false
