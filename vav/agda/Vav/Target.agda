{-# OPTIONS --safe --cubical #-}

module Vav.Target where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.Unit public using () renaming (tt to [])
open import Agda.Builtin.Sigma using (Σ; fst; snd)
open import Agda.Builtin.Sigma public using () renaming (_,_ to _∷_)
open import Vav.Boolean using (Bool; choose)

data Fin : Nat → Set where
  fzero : {n : Nat} → Fin (suc n)
  fsuc : {n : Nat} → Fin n → Fin (suc n)

Env : Nat → Set
Env zero = ⊤
Env (suc n) = Σ Bool (λ _ → Env n)

lookup : {n : Nat} → Fin n → Env n → Bool
lookup fzero inputs = fst inputs
lookup (fsuc index) inputs = lookup index (snd inputs)

data Term (n : Nat) : Set where
  lit : Bool → Term n
  param : Fin n → Term n
  branch : Term n → Term n → Term n → Term n

eval : {n : Nat} → Term n → Env n → Bool
eval (lit value) inputs = value
eval (param index) inputs = lookup index inputs
eval (branch condition yes no) inputs =
  choose (eval condition inputs) (eval yes inputs) (eval no inputs)
