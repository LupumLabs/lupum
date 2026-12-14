{-# OPTIONS --safe --cubical #-}

module VavComparisonTarget where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Vav.Target using (Term; lit; branch)
open import Vav.Boolean using (true)
open import Cubical.Transport using (refl; compose; inverse)
open import VavRewriteSpec
open import VavComparisonSpec
import VavComparisonEquations as Equations

-- Targets interpret labelled atoms; action functors require additional laws.
record Target : Set₁ where
  field
    vertical : {n : Nat} → (a b : Term n) → Vertical (Sequence a b)
    on-atom : {n : Nat} {a b : Term n} {p q : Sequence a b} →
      Atom p q → Vertical.Hom (vertical a b) p q

module Interpret (target : Target) where
  open Target target

  module Fold {n : Nat} {a b : Term n} = Interpretation (vertical a b) on-atom

  run : {n : Nat} {a b : Term n} {p q : Sequence a b} →
    Chain p q → Vertical.Hom (vertical a b) p q
  run = Fold.fold

  raw : {n : Nat} {a b : Term n} {p q : Sequence a b} →
    Comparison p q → Vertical.Hom (vertical a b) p q
  raw witness = run (normalize witness)

  respects : {n : Nat} {a b : Term n} {p q : Sequence a b} {u v : Comparison p q} →
    Equations.Equation u v → raw u ≡ raw v
  respects proof i = run (Equations.normalize-respects proof i)

  decoded : {n : Nat} {a b : Term n} {p q : Sequence a b} →
    (path : Chain p q) → raw (decode path) ≡ run path
  decoded path i = run (normalize-decode path i)

  -- An equality of interpreted segments survives a supplied vertical context.
  sandwich : {n : Nat} {a b : Term n} {p q r s : Sequence a b} →
    (prefix : Chain p q) → {u v : Chain q r} → (suffix : Chain r s) →
    run u ≡ run v → run (join prefix (join u suffix)) ≡ run (join prefix (join v suffix))
  sandwich {a = a} {b} prefix {u} {v} suffix equal = compose (Fold.fold-join prefix (join u suffix))
    (compose (λ i → Vertical.then (vertical a b) (run prefix) (Fold.fold-join u suffix i))
      (compose (λ i → Vertical.then (vertical a b) (run prefix)
        (Vertical.then (vertical a b) (equal i) (run suffix)))
        (compose (λ i → Vertical.then (vertical a b) (run prefix) (inverse (Fold.fold-join v suffix) i))
          (inverse (Fold.fold-join prefix (join v suffix))))))

AtomicSquare : (target : Target) → {n : Nat} {a b c : Term n}
  {p q : Sequence a b} {r s : Sequence b c} → Atom p q → Atom r s → Set
AtomicSquare target u v =
  Interpret.run target (horizontal-left u v) ≡ Interpret.run target (horizontal-right u v)

-- This capability compares target values, never the retained source chains.
record AtomicInterchange (target : Target) : Set where
  field
    commute : {n : Nat} {a b c : Term n} {p q : Sequence a b} {r s : Sequence b c} →
      (u : Atom p q) → (v : Atom r s) → AtomicSquare target u v

module Interchange (target : Target) (capability : AtomicInterchange target) where
  open Interpret target

  raw-commute : {n : Nat} {a b c : Term n} {p q : Sequence a b} {r s : Sequence b c} →
    (u : Atom p q) → (v : Atom r s) →
    raw (decode (horizontal-left u v)) ≡ raw (decode (horizontal-right u v))
  raw-commute u v = compose (decoded (horizontal-left u v))
    (compose (AtomicInterchange.commute capability u v) (inverse (decoded (horizontal-right u v))))

  contextual-commute : {n : Nat} {a b c : Term n} {p q : Sequence a b} {r s : Sequence b c}
    {start finish : Sequence a c} → (u : Atom p q) → (v : Atom r s) →
    (prefix : Chain start (append p r)) → (suffix : Chain (append q s) finish) →
    run (join prefix (join (horizontal-left u v) suffix)) ≡
      run (join prefix (join (horizontal-right u v) suffix))
  contextual-commute u v prefix suffix = sandwich prefix suffix (AtomicInterchange.commute capability u v)

retained : Target
Target.vertical retained = chain-algebra
Target.on-atom retained = single

retained-run : {n : Nat} {a b : Term n} {p q : Sequence a b} →
  (path : Chain p q) → Interpret.run retained path ≡ path
retained-run stop = refl
retained-run (link atom rest) i = link atom (retained-run rest i)

retained-reflects : {n : Nat} {a b : Term n} {p q : Sequence a b} →
  (u v : Comparison p q) → Interpret.raw retained u ≡ Interpret.raw retained v → Equations.Equation u v
retained-reflects u v equal = Equations.normal-complete u v
  (compose (inverse (retained-run (normalize u))) (compose equal (retained-run (normalize v))))

retained-no-interchange : AtomicInterchange retained → Empty
retained-no-interchange capability = horizontal-orders-distinct u v
  (compose (inverse (retained-run (horizontal-left u v)))
    (compose (AtomicInterchange.commute capability u v) (retained-run (horizontal-right u v))))
  where
    term : Term zero
    term = lit true
    u = root (branch (lit true) term term)
    v = root term

private
  plus-zero : (n : Nat) → n + zero ≡ n
  plus-zero zero = refl
  plus-zero (suc n) i = suc (plus-zero n i)

  plus-assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
  plus-assoc zero b c = refl
  plus-assoc (suc a) b c i = suc (plus-assoc a b c i)

-- Counts retain multiplicity but deliberately forget atomic labels and order.
counting : Target
Target.vertical counting a b = record
  { Hom = λ _ _ → Nat
  ; unit = zero
  ; then = _+_
  ; left-unit = λ _ → refl
  ; right-unit = plus-zero
  ; assoc = plus-assoc
  }
Target.on-atom counting _ = suc zero

counting-interchange : AtomicInterchange counting
AtomicInterchange.commute counting-interchange u v = refl

counting-loses-label : {n : Nat} → (term : Term n) →
  Interpret.raw counting (true-same term) ≡ Interpret.raw counting (under hole (true-same term))
counting-loses-label term = refl

counting-not-reflecting :
  ({n : Nat} {a b : Term n} {p q : Sequence a b} {u v : Comparison p q} →
    Interpret.raw counting u ≡ Interpret.raw counting v → Equations.Equation u v) → Empty
counting-not-reflecting reflects = Equations.labels-not-related (lit true)
  (reflects {n = zero} (counting-loses-label {n = zero} (lit true)))
