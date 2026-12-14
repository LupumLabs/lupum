{-# OPTIONS --safe --cubical #-}
module MixedForgottenLabels where
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Cubical.Transport using (refl)
open import Vav.Target using (Term; lit; param)
open import Vav.Boolean using (true)
open import VavRewriteSpec
open import VavComparisonSpec

term : Term 0
term = lit true

-- The target law does not equate the raw action constructors.
bad : substitute-chain param (under-chain hole (single (root term))) ≡
  under-chain hole (substitute-chain param (single (root term)))
bad = refl
