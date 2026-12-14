{-# OPTIONS --safe --cubical #-}
module EquationInterchange where
open import Vav.Target using (lit; branch)
open import Vav.Boolean using (true)
open import Cubical.Transport using (refl)
open import VavComparisonSpec
open import VavComparisonEquations

bad : Equation
  (decode (horizontal-left (root (branch (lit {0} true) (lit true) (lit true))) (root (lit true))))
  (decode (horizontal-right (root (branch (lit true) (lit true) (lit true))) (root (lit true))))
bad = normal-complete _ _ refl
