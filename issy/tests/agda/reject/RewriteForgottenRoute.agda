{-# OPTIONS --safe --cubical #-}
module RewriteForgottenRoute where
open import Agda.Builtin.Cubical.Path using (_≡_)
open import VavRewriteSpec
open import Vav.Target using (Term; lit)
open import Vav.Boolean using (true)
open import Cubical.Transport using (refl)

bad : true-route (lit {0} true) ≡ same-route (lit true)
bad = refl
