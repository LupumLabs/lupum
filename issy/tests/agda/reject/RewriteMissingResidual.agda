{-# OPTIONS --safe --cubical #-}

module RewriteMissingResidual where

open import Agda.Builtin.Nat using (Nat)
open import VavRewriteSpec
open import Vav.Target using (Term; branch)

bad : {n : Nat} → (c : Term n) → {t t′ : Term n} → Step t t′ → Sequence (branch c t t) t′
bad c {t} {t′} step = next (in-yes c t step) (next (same-branches c t′) done)
