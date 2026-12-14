{-# OPTIONS --safe --cubical #-}

module TargetEqualityAsChain where

open import Agda.Builtin.Nat using (zero)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Vav.Target using (Term; lit; branch)
open import Vav.Boolean using (true)
open import VavComparisonSpec
open import VavComparisonTarget

private
  term : Term zero
  term = lit true

bad : horizontal-left (root (branch (lit true) term term)) (root term) ≡
  horizontal-right (root (branch (lit true) term term)) (root term)
bad = AtomicInterchange.commute counting-interchange _ _
