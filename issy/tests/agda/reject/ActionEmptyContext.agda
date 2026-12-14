{-# OPTIONS --safe --cubical #-}

module ActionEmptyContext where

open import Agda.Builtin.Nat using (zero)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Cubical.Transport using (refl)
open import Vav.Target using (Term; lit)
open import Vav.Boolean using (true)
open import VavRewriteSpec using (hole; true-same)
open import VavComparisonTarget using (retained; module Interpret)
open import VavComparisonAction

private
  term : Term zero
  term = lit true

bad : VerticalMap.map (Lift.action (Actions.context retained-actions hole))
  (Interpret.raw retained (true-same term)) ≡ Interpret.raw retained (true-same term)
bad = refl
