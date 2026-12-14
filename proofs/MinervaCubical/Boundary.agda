{-# OPTIONS --safe --cubical --no-import-sorts -WnoUnsupportedIndexedMatch --guardedness #-}

module Boundary where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Univalence

open import Cubical.Data.Bool.Base
open import Cubical.Data.Bool.Properties
open import Cubical.Data.Empty as Empty
open import Cubical.Data.Prod.Base
open import Cubical.Data.Prod.Properties

open import Cubical.HITs.TypeQuotients.Base as TypeQuot
open import Cubical.HITs.TypeQuotients.Properties as TypeQuotProperties
open import Cubical.HITs.SetQuotients.Base as SetQuot
open import Cubical.HITs.SetTruncation.Base as SetTrunc
open import Cubical.HITs.SetTruncation.Properties as SetTruncProperties

private
  variable
    ℓ ℓ' : Level

-- Target 1: every family on a set-truncated base has path-independent
-- transport. No h-level condition is imposed on the fibers.
transport-parallel
  : {Q : Type ℓ}
  → isSet Q
  → (P : Q → Type ℓ')
  → {x y : Q}
  → (p q : x ≡ y)
  → transport (cong P p) ≡ transport (cong P q)
transport-parallel Qset P p q = cong (transport ∘ cong P) (Qset _ _ p q)

transport-loop
  : {Q : Type ℓ}
  → isSet Q
  → (P : Q → Type ℓ')
  → {x : Q}
  → (p : x ≡ x)
  → (u : P x)
  → transport (cong P p) u ≡ u
transport-loop Qset P p u =
  cong (λ path → transport (cong P path) u) (Qset _ _ p refl)
  ∙ transportRefl u

set-quotient-loop
  : {A : Type ℓ}
  → {R : A → A → Type ℓ'}
  → (P : A SetQuot./ R → Type (ℓ-max ℓ ℓ'))
  → {x : A SetQuot./ R}
  → (p : x ≡ x)
  → (u : P x)
  → transport (cong P p) u ≡ u
set-quotient-loop P = transport-loop SetQuot.squash/ P

-- Target 2: a deliberately free commutativity relation. The raw quotient
-- imposes no equations between relation-generated paths.
data Expr : Type₀ where
  atom : Expr
  _⋆_ : Expr → Expr → Expr

infixr 20 _⋆_

data Comm : Expr → Expr → Type₀ where
  comm : (x y : Expr) → Comm (x ⋆ y) (y ⋆ x)

HigherExpr : Type₀
HigherExpr = Expr TypeQuot./ₜ Comm

baseExpr : HigherExpr
baseExpr = TypeQuot.[ atom ⋆ atom ]

κ : baseExpr ≡ baseExpr
κ = TypeQuot.eq/ {R = Comm}
  (atom ⋆ atom) (atom ⋆ atom) (comm atom atom)

Certificate : HigherExpr → Type₀
Certificate TypeQuot.[ expression ] = Bool × Bool
Certificate (TypeQuot.eq/ left right relation i) = swapEq Bool Bool i

witness : Certificate baseExpr
witness = false , true

transport-κ-swaps
  : transport (cong Certificate κ) witness ≡ (true , false)
transport-κ-swaps = refl

transport-κ-nontrivial
  : transport (cong Certificate κ) witness ≡ witness → ⊥
transport-κ-nontrivial path = true≢false (cong proj₁ path)

-- Target 3: any family pulled back from the zero-truncation has trivial
-- action along every original loop. This rules out descent of Certificate
-- because transport-κ-nontrivial observes its κ action.
pullback-loop-trivial
  : {H : Type ℓ}
  → (P : SetTrunc.∥ H ∥₂ → Type ℓ')
  → {x : H}
  → (p : x ≡ x)
  → (u : P SetTrunc.∣ x ∣₂)
  → transport (cong (P ∘ SetTrunc.∣_∣₂) p) u ≡ u
pullback-loop-trivial P p u =
  transport-loop SetTrunc.squash₂ P (cong SetTrunc.∣_∣₂ p) u

LoopTrivial : {H : Type ℓ} → (H → Type ℓ') → Type (ℓ-max ℓ ℓ')
LoopTrivial {H = H} F =
  (x : H) (p : x ≡ x) (u : F x) → transport (cong F p) u ≡ u

pullback-loops-trivial
  : {H : Type ℓ}
  → (P : SetTrunc.∥ H ∥₂ → Type ℓ')
  → LoopTrivial (P ∘ SetTrunc.∣_∣₂)
pullback-loops-trivial P x p = pullback-loop-trivial P p

no-preserved-descent
  : Σ[ P ∈ (SetTrunc.∥ HigherExpr ∥₂ → Type₀) ]
      ((P ∘ SetTrunc.∣_∣₂) ≡ Certificate)
    → ⊥
no-preserved-descent (P , family-path) =
  transport-κ-nontrivial
    (subst LoopTrivial family-path (pullback-loops-trivial P)
      baseExpr κ witness)

-- Target 4: an ACI-invariant Boolean summary. ACI is needed to respect the
-- relation generators. Set-valuedness of Bool is what supplies factorization
-- through zero truncation.
data MergeExpr : Type₀ where
  leaf : Bool → MergeExpr
  _◇_ : MergeExpr → MergeExpr → MergeExpr

infixr 20 _◇_

data ACI : MergeExpr → MergeExpr → Type₀ where
  assoc : (x y z : MergeExpr) → ACI ((x ◇ y) ◇ z) (x ◇ (y ◇ z))
  commute : (x y : MergeExpr) → ACI (x ◇ y) (y ◇ x)
  idem : (x : MergeExpr) → ACI (x ◇ x) x

fold : MergeExpr → Bool
fold (leaf value) = value
fold (left ◇ right) = fold left or fold right

fold-respects : (x y : MergeExpr) → ACI x y → fold x ≡ fold y
fold-respects .((_ ◇ _) ◇ _) .(_ ◇ (_ ◇ _)) (assoc x y z) =
  sym (or-assoc (fold x) (fold y) (fold z))
fold-respects .(_ ◇ _) .(_ ◇ _) (commute x y) = or-comm (fold x) (fold y)
fold-respects .(_ ◇ _) ._ (idem x) = or-idem (fold x)

HigherACI : Type₀
HigherACI = MergeExpr TypeQuot./ₜ ACI

summary : HigherACI → Bool
summary = TypeQuotProperties.rec fold fold-respects

SetACI : Type₀
SetACI = SetTrunc.∥ HigherACI ∥₂

summary-set : SetACI → Bool
summary-set = SetTruncProperties.rec isSetBool summary

summary-factors : (x : HigherACI) → summary x ≡ summary-set SetTrunc.∣ x ∣₂
summary-factors x = refl
