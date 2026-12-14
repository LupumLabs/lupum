{-# OPTIONS --safe --cubical #-}

module Affectio.State where

open import Agda.Primitive using (Level)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Cubical.Transport using (refl)

private
  variable
    ℓ : Level
    Γ Δ Θ S : Set ℓ
    A B C : Γ → Set ℓ

-- A fixed state object in every fibre of Fam(Set). Reindexing changes the
-- pure base only. In particular, it neither copies nor changes the state.
State : (S : Set ℓ) → (Γ → Set ℓ) → Γ → Set ℓ
State S A γ = S → Σ (A γ) (λ _ → S)

ret : ((γ : Γ) → A γ) → (γ : Γ) → State S A γ
ret a γ s = a γ , s

bind : ((γ : Γ) → State S A γ) →
  ((γ : Γ) → A γ → State S B γ) → (γ : Γ) → State S B γ
bind m k γ s = k γ (fst (m γ s)) (snd (m γ s))

map : ((γ : Γ) → A γ → B γ) →
  ((γ : Γ) → State S A γ) → (γ : Γ) → State S B γ
map f m γ s = f γ (fst (m γ s)) , snd (m γ s)

join : ((γ : Γ) → State S (State S A) γ) → (γ : Γ) → State S A γ
join m γ s = fst (m γ s) (snd (m γ s))

reindex : (σ : Δ → Γ) → ((γ : Γ) → State S A γ) →
  (δ : Δ) → State S (λ δ → A (σ δ)) δ
reindex σ m δ = m (σ δ)

-- This comparison is definitional for a constant state object. It need not
-- be definitional, or available at all, for context-dependent resources.
state-reindex : (σ : Δ → Γ) (δ : Δ) →
  State S (λ δ → A (σ δ)) δ ≡ State S A (σ δ)
state-reindex σ δ = refl

left-unit : (a : (γ : Γ) → A γ)
  (k : (γ : Γ) → A γ → State S B γ) →
  bind (ret a) k ≡ (λ γ → k γ (a γ))
left-unit a k = refl

right-unit : (m : (γ : Γ) → State S A γ) →
  bind m (λ γ a s → a , s) ≡ m
right-unit m = refl

associativity : (m : (γ : Γ) → State S A γ)
  (k : (γ : Γ) → A γ → State S B γ)
  (h : (γ : Γ) → B γ → State S C γ) →
  bind (bind m k) h ≡ bind m (λ γ a s →
    h γ (fst (k γ a s)) (snd (k γ a s)))
associativity m k h = refl

map-identity : (m : (γ : Γ) → State S A γ) → map (λ γ a → a) m ≡ m
map-identity m = refl

map-composition : (f : (γ : Γ) → A γ → B γ)
  (g : (γ : Γ) → B γ → C γ) (m : (γ : Γ) → State S A γ) →
  map g (map f m) ≡ map (λ γ a → g γ (f γ a)) m
map-composition f g m = refl

reindex-identity : (m : (γ : Γ) → State S A γ) → reindex (λ γ → γ) m ≡ m
reindex-identity m = refl

reindex-composition : (σ : Δ → Γ) (τ : Θ → Δ)
  (m : (γ : Γ) → State S A γ) →
  reindex τ (reindex σ m) ≡ reindex (λ θ → σ (τ θ)) m
reindex-composition σ τ m = refl

reindex-unit : (σ : Δ → Γ) (a : (γ : Γ) → A γ) →
  reindex {S = S} σ (ret a) ≡ ret (λ δ → a (σ δ))
reindex-unit σ a = refl

reindex-bind : (σ : Δ → Γ) (m : (γ : Γ) → State S A γ)
  (k : (γ : Γ) → A γ → State S B γ) →
  reindex σ (bind m k) ≡ bind (reindex σ m) (λ δ a → k (σ δ) a)
reindex-bind σ m k = refl

reindex-map : (σ : Δ → Γ) (f : (γ : Γ) → A γ → B γ)
  (m : (γ : Γ) → State S A γ) →
  reindex σ (map f m) ≡ map (λ δ → f (σ δ)) (reindex σ m)
reindex-map σ f m = refl

reindex-join : (σ : Δ → Γ) (m : (γ : Γ) → State S (State S A) γ) →
  reindex σ (join m) ≡ join (reindex σ m)
reindex-join σ m = refl

-- Tensorial strength with an explicitly supplied pure value section.
strength : ∀ {ℓ} {Γ S : Set ℓ} {A B : Γ → Set ℓ} →
  ((γ : Γ) → B γ) → ((γ : Γ) → State S A γ) →
  (γ : Γ) → State S (λ γ → Σ (B γ) (λ _ → A γ)) γ
strength b m γ s = (b γ , fst (m γ s)) , snd (m γ s)

reindex-strength : (σ : Δ → Γ) (b : (γ : Γ) → B γ)
  (m : (γ : Γ) → State S A γ) →
  reindex σ (strength b m) ≡ strength (λ δ → b (σ δ)) (reindex σ m)
reindex-strength σ b m = refl

strength-unit : (b : (γ : Γ) → B γ) (a : (γ : Γ) → A γ) →
  strength {S = S} b (ret a) ≡ ret (λ γ → b γ , a γ)
strength-unit b a = refl

-- These are laws of a total mathematical state model, not a correspondence
-- proof for native Rust FnOnce callbacks, allocation, unwinding, or Drop.
