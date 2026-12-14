{-# OPTIONS --safe --cubical #-}
module ParameterCollapsedWitness where
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Cubical.Transport using (refl)
open import Vav.Target using (Term; lit)
open import Vav.Boolean using (true)
open import VavActionParameters
open import VavSquareCoherence using (module Aligned)
import VavSelectiveSquare as Selective
import VavHigherWitness as Higher
import VavSelectiveParameters as Parameters

term : Term 0
term = lit true
module Source = Selective.AtTerm term
module Atoms = Higher.IdentitySubstitution term
module Selected = Parameters.Selected Selective.winding-choice Atoms.left-atom Atoms.right-atom refl

-- An identity law preserves the selected higher path; it does not erase it.
bad : Aligned.path (MapAgreement.alignment (Laws.context-identity Parameters.laws Selected.B) _ _)
  Selected.square ≡ Source.selected Selective.plain-choice
bad = Selected.context-identity
