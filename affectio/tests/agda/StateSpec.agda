{-# OPTIONS --safe --cubical #-}

module StateSpec where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Cubical.Transport using (refl)
open import Affectio.State

Pair : Set
Pair = Σ Bool (λ _ → Bool)

write : (value : Bool) → (γ : Pair) → State Bool (λ _ → ⊤) γ
write value γ s = tt , value

ordered : bind (write true) (λ γ _ → write false γ) (true , false) false ≡ (tt , false)
ordered = refl

reversed : bind (write false) (λ γ _ → write true γ) (true , false) false ≡ (tt , true)
reversed = refl

sample : (γ : Pair) → State Bool (λ _ → Pair) γ
sample γ s = γ , s

diagonal : Bool → Pair
diagonal b = b , b

-- Contraction duplicates the coordinate. It does not contract state actions.
diagonal-value : reindex diagonal sample true false ≡ ((true , true) , false)
diagonal-value = refl

after-diagonal : reindex diagonal (bind sample (λ γ _ → write (fst γ) γ)) true false ≡ (tt , true)
after-diagonal = refl

-- A family whose inhabitants depend on the pure base is still allowed.
Family : Bool → Set
Family false = ⊤
Family true = Bool

value : (b : Bool) → Family b
value false = tt
value true = true

dependent-unit : reindex {S = Bool} (λ (_ : ⊤) → false) (ret value) tt true ≡ (tt , true)
dependent-unit = refl
