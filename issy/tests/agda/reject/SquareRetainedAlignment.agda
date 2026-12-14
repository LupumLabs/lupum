{-# OPTIONS --safe --cubical #-}

module SquareRetainedAlignment where

open import Agda.Builtin.Nat using (zero)
open import Cubical.Transport using (refl)
open import Vav.Target using (Term; lit; branch; param)
open import Vav.Boolean using (true)
open import VavComparisonSpec using (root)
open import VavComparisonTarget using (retained)
open import VavSquareCoherence

private
  term : Term zero
  term = lit true

bad : Square.substitution retained param (root (branch (lit true) term term)) (root term)
Alignment.first bad = refl
Alignment.last bad = refl
