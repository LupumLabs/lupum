{-# OPTIONS --safe --cubical #-}

module VavFunctionSpec where

open import Agda.Builtin.Cubical.Path using (_≡_)
open import Vav.Boolean using (false)
open import Vav.Target using (Term; lit; param; branch; fzero; fsuc; eval)
open import Vav.Function using (Function; curry)
open import Vav.Encoding using
  (Numbered; literal; parameter; conditional; Encodes;
   literal-code; parameter-code; conditional-code; numbered-function)
open import Cubical.Contract using (along; to-target; to-numbered)
open import VavBoolSpec using (meet; Meet; commute; meet-contract)

numbered-meet : Numbered
numbered-meet = conditional (parameter 0) (parameter 1) (literal false)

target-meet : Term 2
target-meet = branch (param fzero) (param (fsuc fzero)) (lit false)

encoding : Encodes numbered-meet target-meet
encoding = conditional-code parameter-code parameter-code literal-code

target-contract : Meet (curry (eval target-meet))
target-contract = to-target {n = 2} Meet encoding meet-contract

numbered-contract : Meet (numbered-function {2} numbered-meet)
numbered-contract = to-numbered {n = 2} Meet encoding target-contract

swapped : Function 2
swapped x y = meet y x

swapped-path : meet ≡ swapped
swapped-path i x y = commute x y i

-- This function is extensionally equal, but does not normalize to meet.
swapped-contract : Meet swapped
swapped-contract = along {n = 2} Meet swapped-path meet-contract
