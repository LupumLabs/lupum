{-# OPTIONS --safe --cubical #-}
module ProductRetainedInterchange where

open import Cubical.Transport using (refl)
open import VavComparisonTarget using (AtomicInterchange)
open import VavObservedWitness using (module Observed)

bad : AtomicInterchange Observed.target
AtomicInterchange.commute bad u v = refl
