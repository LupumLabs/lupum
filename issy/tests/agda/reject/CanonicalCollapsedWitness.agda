{-# OPTIONS --safe --cubical #-}
module CanonicalCollapsedWitness where
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Vav.Target using (Term; lit; param)
open import Vav.Boolean using (true)
import VavSelectiveSquare as Selective
import VavHigherWitness as Higher
import VavSelectiveCanonical as Canonical

term : Term 0
term = lit true
module Source = Selective.AtTerm term
module Atoms = Higher.IdentitySubstitution term
module Transport = Canonical.At Atoms.left-atom Atoms.right-atom

-- Actual canonical identity transport retains the selected loop.
bad : Transport.Substitution.canonical param (Source.selected Selective.winding-choice) ≡
  Transport.encode-witness (Source.selected Selective.plain-choice)
bad = Transport.Substitution.preserves param (Source.selected Selective.winding-choice)
