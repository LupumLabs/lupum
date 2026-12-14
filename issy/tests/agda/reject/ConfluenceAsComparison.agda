{-# OPTIONS --safe --cubical #-}

module ConfluenceAsComparison where

open import Vav.Target using (Term; lit)
open import Vav.Boolean using (true)
open import VavRewriteSpec
import VavConfluence as C

private
  term : Term 0
  term = lit true

bad : Comparison (true-route term) (same-route term)
bad = C.confluence (true-route term) (same-route term)
