{-# OPTIONS --safe --cubical #-}
module ComparisonRawInverse where
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Vav.Target using (lit)
open import Vav.Boolean using (true)
open import Cubical.Transport using (refl)
open import VavRewriteSpec
open import VavComparisonSpec

bad : decode (normalize (true-same (lit {0} true))) ≡ true-same (lit true)
bad = refl
