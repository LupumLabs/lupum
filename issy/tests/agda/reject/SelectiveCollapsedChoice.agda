{-# OPTIONS --safe --cubical #-}
module SelectiveCollapsedChoice where

open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Builtin.List using ([]; _∷_)
open import VavWitnessCircle using (base)
open import Cubical.Transport using (refl)
open import Vav.Target using (Term; lit)
open import Vav.Boolean using (true)
open import VavComparisonProduct using (right)
open import VavSelectiveSquare using (module AtTerm; plain-choice; winding-choice)

private
  term : Term 0
  term = lit true
  module Source = AtTerm term

bad : _≡_ {A = (base ∷ base ∷ []) ≡ (base ∷ base ∷ [])}
  (λ i → Source.selected winding-choice i right) (λ i → Source.selected plain-choice i right)
bad = refl
