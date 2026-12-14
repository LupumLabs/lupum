{-# OPTIONS --safe --cubical #-}
module WitnessCircleCollapsed where

open import Agda.Builtin.Cubical.Path using (_≡_)
open import Cubical.Transport using (refl)
open import VavWitnessCircle using (turn)

bad : turn ≡ refl
bad = refl
