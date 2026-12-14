{-# OPTIONS --safe --cubical #-}
module ComparisonWrongEndpoint where
open import Vav.Target using (lit)
open import Vav.Boolean using (true)
open import VavRewriteSpec
open import VavComparisonSpec

bad : Chain (same-route (lit {0} true)) (true-route (lit true))
bad = single (root (lit true))
