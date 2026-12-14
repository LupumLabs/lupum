{-# OPTIONS --safe --cubical #-}
module EquationWitnessUniqueness where
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Vav.Target using (lit)
open import Vav.Boolean using (true)
open import Cubical.Transport using (refl)
open import VavRewriteSpec
open import VavComparisonEquations

bad : reflexive {w = true-same (lit {0} true)} ≡ transitive reflexive reflexive
bad = refl
