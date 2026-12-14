{-# OPTIONS --safe --cubical #-}
module MixedCollapsedWitness where
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Cubical.Transport using (refl)
open import Vav.Target using (Term; lit; param)
open import Vav.Boolean using (true)
open import VavRewriteSpec
open import VavActionParameters using (MapAgreement)
open import VavSquareCoherence using (module Aligned)
import VavSelectiveSquare as Selective
import VavHigherWitness as Higher
import VavSelectiveMixed as Mixed

term : Term 0
term = lit true
module Atoms = Higher.IdentitySubstitution term
module Source = Selective.AtTerm term
module Selected = Mixed.Selected Selective.winding-choice Atoms.left-atom Atoms.right-atom refl
module Composition = Selected.Composition hole param hole param

-- Composition of action parameters retains the supplied higher path.
bad : Aligned.path (MapAgreement.alignment Composition.Law.composition _ _) Selected.square ≡
  (λ i → Composition.Law.combined (Source.selected Selective.plain-choice i))
bad = Composition.witness
