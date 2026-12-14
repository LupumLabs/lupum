{-# OPTIONS --safe --cubical #-}

module VavBindingSpec where

open import Vav.Boolean using (Bool; true)

-- A deliberately weak predicate separates proof checking from source binding.
Law : (Bool → Bool → Bool) → Set
Law f = Bool

law : Bool
law = true
