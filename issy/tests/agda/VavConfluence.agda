{-# OPTIONS --safe --cubical #-}

module VavConfluence where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Vav.Target using (Term)
open import Cubical.Transport using (refl; compose; inverse)
open import VavRewriteSpec
open import VavTermination
open import VavResiduals

private
  absurd : {A : Set} → Empty → A
  absurd ()

  bounded : {n : Nat} → (fuel : Nat) → {a b c : Term n} → size a < fuel →
    Sequence a b → Sequence a c → Join b c
  bounded zero () p q
  bounded (suc fuel) bound done q = joined _ q done
  bounded (suc fuel) bound p done = joined _ done p
  bounded (suc fuel) {a} (bound) (next {middle = b} r p) (next {middle = c} s q) =
    let
      peak = local-confluence r s
      b-bound = ≤-trans (suc (size b)) (size a) fuel (step-decreases r) bound
      c-bound = ≤-trans (suc (size c)) (size a) fuel (step-decreases s) bound
      left-join = bounded fuel b-bound p (left peak)
      right-join = bounded fuel c-bound q (right peak)
      peak-bound = ≤-trans (suc (size (common peak))) (suc (size b)) fuel
        (sequence-nonincreasing (left peak)) b-bound
      final = bounded fuel peak-bound (right left-join) (right right-join)
    in joined (common final) (append (left left-join) (left final)) (append (left right-join) (right final))

confluence : {n : Nat} {a b c : Term n} → Sequence a b → Sequence a c → Join b c
confluence {a = a} = bounded (suc (size a)) (≤-refl (size a))

Normal : {n : Nat} → Term n → Set
Normal {n} a = {b : Term n} → Step a b → Empty

normal-path : {n : Nat} {a b : Term n} → Normal a → Sequence a b → a ≡ b
normal-path normal done = refl
normal-path normal (next r p) = absurd (normal r)

normal-unique : {n : Nat} {a b c : Term n} → Sequence a b → Sequence a c → Normal b → Normal c → b ≡ c
normal-unique p q normal-b normal-c =
  let j = confluence p q in compose (normal-path normal-b (left j)) (inverse (normal-path normal-c (right j)))

-- This preserves an existing join; substitution may introduce other redexes.
substitute-join : {m n : Nat} → (σ : Substitution m n) → {a b : Term n} → Join a b →
  Join (substitute σ a) (substitute σ b)
substitute-join σ (joined c p q) = joined (substitute σ c) (substitute-sequence σ p) (substitute-sequence σ q)
