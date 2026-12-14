{-# OPTIONS --safe --cubical #-}

module VavResiduals where

open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Builtin.Unit using (⊤; tt)
open import Vav.Target using (Term; lit; param; branch)
open import Vav.Boolean using (Bool; true; false)
open import Cubical.Transport using (refl; along; inverse; compose)
open import VavRewriteSpec

record Join {n : Nat} (a b : Term n) : Set where
  constructor joined
  field
    common : Term n
    left : Sequence a common
    right : Sequence b common
open Join public

single-step : {n : Nat} {a b : Term n} → Step a b → Sequence a b
single-step step = next step done

swap : {n : Nat} {a b : Term n} → Join a b → Join b a
swap (joined c p q) = joined c q p

reindex : {n : Nat} {a a′ b b′ : Term n} → a ≡ a′ → b ≡ b′ → Join a′ b′ → Join a b
reindex {a = a} {b = b} p q (joined c left right) = joined c
  (along (λ x → Sequence x c) (inverse p) left)
  (along (λ x → Sequence x c) (inverse q) right)

equal : {n : Nat} {a b : Term n} → a ≡ b → Join a b
equal {b = b} p = reindex p refl (joined b done done)

under-join : {n : Nat} {a b : Term n} → (k : Context n) → Join a b → Join (plug k a) (plug k b)
under-join k (joined c p q) = joined (plug k c) (under-sequence k p) (under-sequence k q)

keep-true : {n : Nat} {t t′ : Term n} → (u : Term n) → Step t t′ → Join t (branch (lit true) t′ u)
keep-true {t′ = t′} u r = joined t′ (single-step r) (single-step (select-true t′ u))

keep-false : {n : Nat} {u u′ : Term n} → (t : Term n) → Step u u′ → Join u (branch (lit false) t u′)
keep-false {u′ = u′} t r = joined u′ (single-step r) (single-step (select-false t u′))

erase-true : {n : Nat} {u u′ : Term n} → (t : Term n) → Step u u′ → Join t (branch (lit true) t u′)
erase-true {u′ = u′} t r = joined t done (single-step (select-true t u′))

erase-false : {n : Nat} {t t′ : Term n} → (u : Term n) → Step t t′ → Join u (branch (lit false) t′ u)
erase-false {t′ = t′} u r = joined u done (single-step (select-false t′ u))

erase-condition : {n : Nat} {c c′ : Term n} → (t : Term n) → Step c c′ → Join t (branch c′ t t)
erase-condition {c′ = c′} t r = joined t done (single-step (same-branches c′ t))

duplicate-yes : {n : Nat} {t t′ : Term n} → (c : Term n) → Step t t′ → Join t (branch c t′ t)
duplicate-yes {t′ = t′} c r = joined t′ (single-step r)
  (next (in-no c t′ r) (single-step (same-branches c t′)))

duplicate-no : {n : Nat} {t t′ : Term n} → (c : Term n) → Step t t′ → Join t (branch c t t′)
duplicate-no {t′ = t′} c r = joined t′ (single-step r)
  (next (in-yes c t′ r) (single-step (same-branches c t′)))

exchange-condition-yes : {n : Nat} {c c′ t t′ : Term n} → (u : Term n) →
  Step c c′ → Step t t′ → Join (branch c′ t u) (branch c t′ u)
exchange-condition-yes {c′ = c′} {t′ = t′} u r s = joined (branch c′ t′ u)
  (single-step (in-yes c′ u s)) (single-step (in-condition t′ u r))

exchange-condition-no : {n : Nat} {c c′ u u′ : Term n} → (t : Term n) →
  Step c c′ → Step u u′ → Join (branch c′ t u) (branch c t u′)
exchange-condition-no {c′ = c′} {u′ = u′} t r s = joined (branch c′ t u′)
  (single-step (in-no c′ t s)) (single-step (in-condition t u′ r))

exchange-yes-no : {n : Nat} {t t′ u u′ : Term n} → (c : Term n) →
  Step t t′ → Step u u′ → Join (branch c t′ u) (branch c t u′)
exchange-yes-no {t′ = t′} {u′ = u′} c r s = joined (branch c t′ u′)
  (single-step (in-no c t′ s)) (single-step (in-yes c u′ r))

private
  absurd : {A : Set} → Empty → A
  absurd ()

  condition yes-part no-part : {n : Nat} → Term n → Term n
  condition (branch c t u) = c
  condition t = t
  yes-part (branch c t u) = t
  yes-part t = t
  no-part (branch c t u) = u
  no-part t = t

  is-branch : {n : Nat} → Term n → Set
  is-branch (branch c t u) = ⊤
  is-branch (lit b) = Empty
  is-branch (param x) = Empty

  step-source : {n : Nat} {a b : Term n} → Step a b → is-branch a
  step-source (select-true t u) = tt
  step-source (select-false t u) = tt
  step-source (same-branches c t) = tt
  step-source (in-condition t u r) = tt
  step-source (in-yes c u r) = tt
  step-source (in-no c t r) = tt

  no-literal : {n : Nat} {a b : Term n} → Step a b → {bit : Bool} → a ≡ lit bit → Empty
  no-literal r p = along is-branch p (step-source r)

  truth : {n : Nat} → Term n → Set
  truth (lit true) = ⊤
  truth (lit false) = Empty
  truth (param x) = Empty
  truth (branch c t u) = Empty

  incompatible : {n : Nat} → lit {n} true ≡ lit false → Empty
  incompatible p = along truth p tt

  true-peak : {n : Nat} → (t u : Term n) → {a b : Term n} →
    Step a b → branch (lit true) t u ≡ a → Join t b
  true-peak t u (select-true v w) p = equal (λ i → yes-part (p i))
  true-peak t u (select-false v w) p = absurd (incompatible (λ i → condition (p i)))
  true-peak t u (same-branches c v) p = equal (λ i → yes-part (p i))
  true-peak t u (in-condition v w r) p = absurd (no-literal r (λ i → condition (inverse p i)))
  true-peak t u (in-yes {t′ = v′} c w r) p = reindex (λ i → yes-part (p i))
    (λ i → branch (condition (inverse p i)) v′ w) (keep-true w r)
  true-peak t u (in-no {t′ = w′} c v r) p = reindex (λ i → yes-part (p i))
    (λ i → branch (condition (inverse p i)) v w′) (erase-true v r)

  false-peak : {n : Nat} → (t u : Term n) → {a b : Term n} →
    Step a b → branch (lit false) t u ≡ a → Join u b
  false-peak t u (select-true v w) p = absurd (incompatible (λ i → condition (inverse p i)))
  false-peak t u (select-false v w) p = equal (λ i → no-part (p i))
  false-peak t u (same-branches c v) p = equal (λ i → no-part (p i))
  false-peak t u (in-condition v w r) p = absurd (no-literal r (λ i → condition (inverse p i)))
  false-peak t u (in-yes {t′ = v′} c w r) p = reindex (λ i → no-part (p i))
    (λ i → branch (condition (inverse p i)) v′ w) (erase-false w r)
  false-peak t u (in-no {t′ = w′} c v r) p = reindex (λ i → no-part (p i))
    (λ i → branch (condition (inverse p i)) v w′) (keep-false v r)

  same-peak : {n : Nat} → (c t : Term n) → {a b : Term n} →
    Step a b → branch c t t ≡ a → Join t b
  same-peak c t (select-true v w) p = equal (λ i → yes-part (p i))
  same-peak c t (select-false v w) p = equal (λ i → no-part (p i))
  same-peak c t (same-branches d v) p = equal (λ i → yes-part (p i))
  same-peak c t (in-condition {c′ = d′} v w r) p = reindex refl
    (λ i → branch d′ (yes-part (inverse p i)) (no-part (inverse p i))) (erase-condition t r)
  same-peak c t (in-yes {t = v} {t′ = v′} d w r) p = reindex (λ i → yes-part (p i))
    (λ i → branch d v′ (compose (λ j → no-part (inverse p j)) (λ j → yes-part (p j)) i))
    (duplicate-yes d r)
  same-peak c t (in-no {t = w} {t′ = w′} d v r) p = reindex (λ i → no-part (p i))
    (λ i → branch d (compose (λ j → yes-part (inverse p j)) (λ j → no-part (p j)) i) w′)
    (duplicate-no d r)

-- Independent source indices avoid unsupported cubical indexed matching.
local-over : {n : Nat} {a a′ b b′ : Term n} → Step a a′ → Step b b′ → a ≡ b → Join a′ b′
local-over (select-true t u) s p = true-peak t u s p
local-over (select-false t u) s p = false-peak t u s p
local-over (same-branches c t) s p = same-peak c t s p
local-over r@(in-condition t u s) (select-true v w) p = swap (true-peak v w r (inverse p))
local-over r@(in-condition t u s) (select-false v w) p = swap (false-peak v w r (inverse p))
local-over r@(in-condition t u s) (same-branches d v) p = swap (same-peak d v r (inverse p))
local-over r@(in-yes c u s) (select-true v w) p = swap (true-peak v w r (inverse p))
local-over r@(in-yes c u s) (select-false v w) p = swap (false-peak v w r (inverse p))
local-over r@(in-yes c u s) (same-branches d v) p = swap (same-peak d v r (inverse p))
local-over r@(in-no c t s) (select-true v w) p = swap (true-peak v w r (inverse p))
local-over r@(in-no c t s) (select-false v w) p = swap (false-peak v w r (inverse p))
local-over r@(in-no c t s) (same-branches d v) p = swap (same-peak d v r (inverse p))
local-over (in-condition t u r) (in-condition {c′ = d′} v w s) p = reindex refl
  (λ i → branch d′ (yes-part (inverse p i)) (no-part (inverse p i)))
  (under-join (condition-context hole t u) (local-over r s (λ i → condition (p i))))
local-over (in-yes c u r) (in-yes {t′ = v′} d w s) p = reindex refl
  (λ i → branch (condition (inverse p i)) v′ (no-part (inverse p i)))
  (under-join (yes-context c hole u) (local-over r s (λ i → yes-part (p i))))
local-over (in-no c t r) (in-no {t′ = w′} d v s) p = reindex refl
  (λ i → branch (condition (inverse p i)) (yes-part (inverse p i)) w′)
  (under-join (no-context c t hole) (local-over r s (λ i → no-part (p i))))
local-over (in-condition {c = c} {c′ = c′} t u r) (in-yes {t′ = v′} d w s) p = reindex
  (λ i → branch c′ (yes-part (p i)) (no-part (p i)))
  (λ i → branch (condition (inverse p i)) v′ w) (exchange-condition-yes w r s)
local-over (in-condition {c = c} {c′ = c′} t u r) (in-no {t′ = w′} d v s) p = reindex
  (λ i → branch c′ (yes-part (p i)) (no-part (p i)))
  (λ i → branch (condition (inverse p i)) v w′) (exchange-condition-no v r s)
local-over (in-yes {t′ = t′} c u r) (in-condition {c′ = d′} v w s) p = reindex
  (λ i → branch (condition (p i)) t′ (no-part (p i)))
  (λ i → branch d′ (yes-part (inverse p i)) w) (swap (exchange-condition-yes w s r))
local-over (in-no {t′ = u′} c t r) (in-condition {c′ = d′} v w s) p = reindex
  (λ i → branch (condition (p i)) (yes-part (p i)) u′)
  (λ i → branch d′ v (no-part (inverse p i))) (swap (exchange-condition-no v s r))
local-over (in-yes {t′ = t′} c u r) (in-no {t′ = w′} d v s) p = reindex
  (λ i → branch c t′ (no-part (p i)))
  (λ i → branch (condition (inverse p i)) (yes-part (inverse p i)) w′) (exchange-yes-no c r s)
local-over (in-no {t′ = u′} c t r) (in-yes {t′ = v′} d w s) p = reindex
  (λ i → branch c (yes-part (p i)) u′)
  (λ i → branch (condition (inverse p i)) v′ (no-part (inverse p i))) (swap (exchange-yes-no c s r))

local-confluence : {n : Nat} {a b c : Term n} → Step a b → Step a c → Join b c
local-confluence r s = local-over r s refl
