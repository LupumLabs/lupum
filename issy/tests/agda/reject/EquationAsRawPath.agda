{-# OPTIONS --safe --cubical #-}
module EquationAsRawPath where
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Vav.Target using (lit)
open import Vav.Boolean using (true)
open import VavRewriteSpec
open import VavComparisonEquations

bad : true-same (lit {0} true) ≡ paste (identity (true-route (lit true))) (true-same (lit true))
bad = symmetric (left-unit (true-same (lit true)))
