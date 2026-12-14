{-# OPTIONS --safe --cubical #-}
module RewriteMissingComparison where
open import VavRewriteSpec
open import Vav.Target using (Term; lit; [])
open import Vav.Boolean using (true)

bad : Comparison (true-route (lit {0} true)) (same-route (lit true))
bad = comparison-sound (true-same (lit true)) []
