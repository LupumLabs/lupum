{-# OPTIONS --safe --cubical #-}

module TargetFaithfulInterchange where

open import Cubical.Transport using (refl)
open import VavComparisonTarget

bad : AtomicInterchange retained
AtomicInterchange.commute bad u v = refl
