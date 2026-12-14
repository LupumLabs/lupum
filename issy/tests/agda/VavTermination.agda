{-# OPTIONS --safe --cubical #-}

module VavTermination where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Unit using (⊤; tt)
open import Vav.Target using (Term; lit; param; branch)
open import VavRewriteSpec

infix 4 _≤_ _<_
_≤_ : Nat → Nat → Set
zero ≤ n = ⊤
suc m ≤ zero = Empty
suc m ≤ suc n = m ≤ n

_<_ : Nat → Nat → Set
m < n = suc m ≤ n

≤-refl : (n : Nat) → n ≤ n
≤-refl zero = tt
≤-refl (suc n) = ≤-refl n

≤-step : (m n : Nat) → m ≤ n → m ≤ suc n
≤-step zero n p = tt
≤-step (suc m) zero ()
≤-step (suc m) (suc n) p = ≤-step m n p

≤-trans : (l m n : Nat) → l ≤ m → m ≤ n → l ≤ n
≤-trans zero m n p q = tt
≤-trans (suc l) zero n () q
≤-trans (suc l) (suc m) zero p ()
≤-trans (suc l) (suc m) (suc n) p q = ≤-trans l m n p q

<-weak : (m n : Nat) → m < n → m ≤ n
<-weak zero n p = tt
<-weak (suc m) zero ()
<-weak (suc m) (suc n) p = <-weak m n p

≤-sum-left : (m n : Nat) → m ≤ m + n
≤-sum-left zero n = tt
≤-sum-left (suc m) n = ≤-sum-left m n

≤-sum-right : (m n : Nat) → n ≤ m + n
≤-sum-right zero n = ≤-refl n
≤-sum-right (suc m) n = ≤-step n (m + n) (≤-sum-right m n)

<-add-left : (k m n : Nat) → m < n → k + m < k + n
<-add-left zero m n p = p
<-add-left (suc k) m n p = <-add-left k m n p

<-add-right : (m n k : Nat) → m < n → m + k < n + k
<-add-right m zero k ()
<-add-right zero (suc n) k p = ≤-sum-right n k
<-add-right (suc m) (suc n) k p = <-add-right m n k p

size : {n : Nat} → Term n → Nat
size (lit b) = 1
size (param x) = 1
size (branch c t u) = suc (size c + (size t + size u))

step-decreases : {n : Nat} {a b : Term n} → Step a b → size b < size a
step-decreases (select-true t u) = ≤-step (size t) (size t + size u) (≤-sum-left (size t) (size u))
step-decreases (select-false t u) = ≤-step (size u) (size t + size u) (≤-sum-right (size t) (size u))
step-decreases (same-branches c t) = ≤-trans (size t) (size t + size t)
  (size c + (size t + size t)) (≤-sum-left (size t) (size t)) (≤-sum-right (size c) (size t + size t))
step-decreases (in-condition {c} {c′} t u r) =
  <-add-right (size c′) (size c) (size t + size u) (step-decreases r)
step-decreases (in-yes {t} {t′} c u r) =
  <-add-left (size c) (size t′ + size u) (size t + size u)
    (<-add-right (size t′) (size t) (size u) (step-decreases r))
step-decreases (in-no {t} {t′} c u r) =
  <-add-left (size c) (size u + size t′) (size u + size t)
    (<-add-left (size u) (size t′) (size t) (step-decreases r))

sequence-nonincreasing : {n : Nat} {a b : Term n} → Sequence a b → size b ≤ size a
sequence-nonincreasing {a = a} done = ≤-refl (size a)
sequence-nonincreasing {a = a} {b = b} (next {middle = c} r p) =
  ≤-trans (size b) (size c) (size a) (sequence-nonincreasing p) (<-weak (size c) (size a) (step-decreases r))

length : {n : Nat} {a b : Term n} → Sequence a b → Nat
length done = zero
length (next r p) = suc (length p)

length-bound : {n : Nat} {a b : Term n} → (p : Sequence a b) → length p ≤ size a
length-bound done = tt
length-bound {a = a} (next {middle = b} r p) =
  ≤-trans (suc (length p)) (suc (size b)) (size a) (length-bound p) (step-decreases r)

data Accessible {n : Nat} (a : Term n) : Set where
  accessible : ({b : Term n} → Step a b → Accessible b) → Accessible a

private
  within : {n : Nat} → (fuel : Nat) → (a : Term n) → size a < fuel → Accessible a
  within zero a ()
  within (suc fuel) a bound = accessible (λ {b} r → within fuel b
    (≤-trans (suc (size b)) (size a) fuel (step-decreases r) bound))

terminating : {n : Nat} → (a : Term n) → Accessible a
terminating a = within (suc (size a)) a (≤-refl (size a))
