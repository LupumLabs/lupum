{-# OPTIONS --safe --cubical #-}
module MixedForgottenSides where
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Cubical.Transport using (refl)
open import Vav.Target using (Term; lit; param; fzero)
open import Vav.Boolean using (true; false)
open import VavRewriteSpec

σ : Substitution 1 1
σ index = lit false
k : Context 1
k = yes-context (param fzero) hole (lit true)

-- Equal scopes do not justify leaving a context's side terms unsubstituted.
bad : substitute σ (plug k (lit true)) ≡ plug k (substitute σ (lit true))
bad = refl
