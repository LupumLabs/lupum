{-# OPTIONS --safe --cubical #-}

module ResidualSkippedCopy where

open import Vav.Target using (Term; lit; param; branch; fzero)
open import Vav.Boolean using (true; false)
open import VavRewriteSpec

private
  original : Term 1
  original = branch (lit true) (lit true) (lit false)

bad : Sequence (branch (param fzero) (lit true) original) (lit true)
bad = next (same-branches (param fzero) (lit true)) done
