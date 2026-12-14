{-# OPTIONS --safe --cubical #-}
module ComparisonInterchange where
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Vav.Target using (lit; branch)
open import Vav.Boolean using (true)
open import Cubical.Transport using (refl)
open import VavComparisonSpec

bad : horizontal-left (root (branch (lit {0} true) (lit true) (lit true))) (root (lit true)) ≡
  horizontal-right (root (branch (lit true) (lit true) (lit true))) (root (lit true))
bad = refl
