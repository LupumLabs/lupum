{-# OPTIONS --safe --cubical #-}
module RewriteWrongTarget where
open import VavRewriteSpec
open import Vav.Target using (Term; lit; branch)
open import Vav.Boolean using (true; false)

bad : Step {0} (branch (lit true) (lit false) (lit true)) (lit true)
bad = select-true (lit false) (lit true)
