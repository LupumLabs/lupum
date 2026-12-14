{-# OPTIONS --safe --cubical #-}
module ProductLoopCollapsed where

open import Agda.Builtin.Cubical.Path using (_≡_)
open import Cubical.Transport using (refl)
open import Vav.Target using (Term; lit)
open import Vav.Boolean using (true)
open import VavObservedWitness using (module AtTerm)
open import VavComparisonProduct using (right)

private
  term : Term 0
  term = lit true
  module Witness = AtTerm term

bad : (λ i → Witness.loop i right) ≡ refl
bad = refl
