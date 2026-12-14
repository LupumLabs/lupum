{-# OPTIONS --safe --cubical #-}
module EquationForgottenLabel where
open import Vav.Target using (lit)
open import Vav.Boolean using (true)
open import VavRewriteSpec
open import VavComparisonEquations

bad : Equation (true-same (lit {0} true)) (under hole (true-same (lit true)))
bad = reflexive
