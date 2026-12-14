{-# OPTIONS --safe --cubical #-}

module Vav.Function where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Sigma using (fst; snd)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Vav.Boolean using (Bool)
import Vav.Boolean as Boolean
open import Vav.Target using (Env; []; _∷_)

Function : Nat → Set
Function zero = Bool
Function (suc n) = Bool → Function n

curry : {n : Nat} → (Env n → Bool) → Function n
curry {zero} body = body []
curry {suc n} body value = curry {n} (λ rest → body (value ∷ rest))

uncurry : {n : Nat} → Function n → Env n → Bool
uncurry {zero} body inputs = body
uncurry {suc n} body inputs = uncurry {n} (body (fst inputs)) (snd inputs)

uncurry-curry : {n : Nat} → (body : Env n → Bool) → uncurry {n} (curry body) ≡ body
uncurry-curry {zero} body i inputs = body inputs
uncurry-curry {suc n} body i inputs =
  uncurry-curry {n} (λ rest → body (fst inputs ∷ rest)) i (snd inputs)

curry-uncurry : {n : Nat} → (body : Function n) → curry {n} (uncurry body) ≡ body
curry-uncurry {zero} body i = body
curry-uncurry {suc n} body i value = curry-uncurry {n} (body value) i

curry-cong : {n : Nat} {left right : Env n → Bool} →
  ((inputs : Env n) → left inputs ≡ right inputs) → curry left ≡ curry right
curry-cong pointwise i = curry (λ inputs → pointwise inputs i)

paths-equal : {n : Nat} {left right : Function n} →
  (first second : left ≡ right) → first ≡ second
paths-equal {zero} = Boolean.paths-equal
paths-equal {suc n} first second i j value =
  paths-equal {n} (λ k → first k value) (λ k → second k value) i j
