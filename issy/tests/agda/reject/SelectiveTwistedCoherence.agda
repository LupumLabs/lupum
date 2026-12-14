{-# OPTIONS --safe --cubical #-}
module SelectiveTwistedCoherence where

open import Cubical.Transport using (refl)
open import Vav.Target using (Term; lit; param)
open import Vav.Boolean using (true)
open import VavSelectiveSquare using (module AtTerm; module Plain)
import VavHigherWitness as Higher

private
  term : Term 0
  term = lit true
  module Source = AtTerm term
  module Roots = Higher.IdentitySubstitution term

bad : Source.TwistedCoherence
bad = Plain.substitution param Roots.left-atom Roots.right-atom refl
