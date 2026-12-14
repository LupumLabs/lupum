{-# OPTIONS --safe --cubical #-}

module VavSquareCoherence where

open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Builtin.Unit using (⊤; tt)
open import Cubical.Transport using (refl; inverse; compose; along; along-refl)
open import Vav.Target using (Term; param; lit; branch)
open import Vav.Boolean using (Bool; true; false)
open import VavRewriteSpec
open import VavComparisonSpec
open import VavComparisonTarget using (Target; module Interpret; AtomicSquare; AtomicInterchange; retained; retained-run; counting; counting-interchange)
open import VavComparisonAction using (Actions; counting-actions; module TransportedInterchange; module TransportedSquare)

-- Reindex both sequence endpoints before comparing target values.
reindex : {A : Set} → (Hom : A → A → Set) → {p p′ q q′ : A} →
  p ≡ p′ → q ≡ q′ → Hom p q → Hom p′ q′
reindex {A} Hom left right = along (λ (ends : Σ A (λ _ → A)) → Hom (fst ends) (snd ends))
  (λ i → left i , right i)

reindex-refl : {A : Set} → (Hom : A → A → Set) → {p q : A} → (value : Hom p q) →
  reindex Hom refl refl value ≡ value
reindex-refl {A} Hom = along-refl (λ (ends : Σ A (λ _ → A)) → Hom (fst ends) (snd ends))

record Alignment {A B : Set} (map : A → B) (left right : A) (left′ right′ : B) : Set where
  field
    first : map left ≡ left′
    last : map right ≡ right′

module Aligned {A B : Set} {map : A → B} {left right : A} {left′ right′ : B}
  (alignment : Alignment map left right left′ right′) where
  open Alignment alignment

  path : left ≡ right → left′ ≡ right′
  path witness = compose (inverse first) (compose (λ i → map (witness i)) last)

  Coherent : left ≡ right → left′ ≡ right′ → Set
  Coherent witness chosen = path witness ≡ chosen

  from-unique : ((p q : left′ ≡ right′) → p ≡ q) →
    (witness : left ≡ right) → (chosen : left′ ≡ right′) → Coherent witness chosen
  from-unique unique witness chosen = unique (path witness) chosen

module Square (target : Target) where
  open Target target
  open Interpret target

  substitution : {source destination : Nat} → (σ : Substitution source destination) →
    {a b c : Term destination} {p q : Sequence a b} {r s : Sequence b c} →
    (u : Atom p q) → (v : Atom r s) → Set
  substitution σ {a} {b} {c} {p} {q} {r} {s} u v = Alignment
    (reindex (Vertical.Hom (vertical (substitute σ a) (substitute σ c)))
      (substitute-append σ p r) (substitute-append σ q s))
    (run (substitute-chain σ (horizontal-left u v))) (run (substitute-chain σ (horizontal-right u v)))
    (run (horizontal-left (substituted-atom σ u) (substituted-atom σ v)))
    (run (horizontal-right (substituted-atom σ u) (substituted-atom σ v)))

  context : {n : Nat} → (k : Context n) →
    {a b c : Term n} {p q : Sequence a b} {r s : Sequence b c} →
    (u : Atom p q) → (v : Atom r s) → Set
  context k {a} {b} {c} {p} {q} {r} {s} u v = Alignment
    (reindex (Vertical.Hom (vertical (plug k a) (plug k c))) (under-append k p r) (under-append k q s))
    (run (under-chain k (horizontal-left u v))) (run (under-chain k (horizontal-right u v)))
    (run (horizontal-left (under-atom k u) (under-atom k v)))
    (run (horizontal-right (under-atom k u) (under-atom k v)))

  prefix : {n : Nat} {a b c d : Term n} → (t : Sequence a b) →
    {p q : Sequence b c} {r s : Sequence c d} → (u : Atom p q) → (v : Atom r s) → Set
  prefix {a = a} {b} {c} {d} t {p} {q} {r} {s} u v = Alignment
    (reindex (Vertical.Hom (vertical a d)) (inverse (append-assoc t p r)) (inverse (append-assoc t q s)))
    (run (before-chain t (horizontal-left u v))) (run (before-chain t (horizontal-right u v)))
    (run (horizontal-left (before-atom t u) v)) (run (horizontal-right (before-atom t u) v))

  suffix : {n : Nat} {a b c d : Term n} → (t : Sequence c d) →
    {p q : Sequence a b} {r s : Sequence b c} → (u : Atom p q) → (v : Atom r s) → Set
  suffix {a = a} {b} {c} {d} t {p} {q} {r} {s} u v = Alignment
    (reindex (Vertical.Hom (vertical a d)) (append-assoc p r t) (append-assoc q s t))
    (run (after-chain t (horizontal-left u v))) (run (after-chain t (horizontal-right u v)))
    (run (horizontal-left u (after-atom v t))) (run (horizontal-right u (after-atom v t)))

record Alignments (target : Target) : Set where
  field
    substitution : {source destination : Nat} → (σ : Substitution source destination) →
      {a b c : Term destination} {p q : Sequence a b} {r s : Sequence b c} →
      (u : Atom p q) → (v : Atom r s) → Square.substitution target σ u v
    context : {n : Nat} → (k : Context n) →
      {a b c : Term n} {p q : Sequence a b} {r s : Sequence b c} →
      (u : Atom p q) → (v : Atom r s) → Square.context target k u v
    prefix : {n : Nat} {a b c d : Term n} → (t : Sequence a b) →
      {p q : Sequence b c} {r s : Sequence c d} → (u : Atom p q) → (v : Atom r s) → Square.prefix target t u v
    suffix : {n : Nat} {a b c d : Term n} → (t : Sequence c d) →
      {p q : Sequence a b} {r s : Sequence b c} → (u : Atom p q) → (v : Atom r s) → Square.suffix target t u v

module LocalCoherence (target : Target) (actions : Actions target) where
  module Mapped = TransportedSquare target actions

  substitution : {source destination : Nat} → (σ : Substitution source destination) →
    {a b c : Term destination} {p q : Sequence a b} {r s : Sequence b c} →
    (u : Atom p q) → (v : Atom r s) → Square.substitution target σ u v →
    AtomicSquare target u v → AtomicSquare target (substituted-atom σ u) (substituted-atom σ v) → Set
  substitution σ u v alignment witness chosen = Aligned.Coherent alignment (Mapped.substitution σ u v witness) chosen

  context : {n : Nat} → (k : Context n) →
    {a b c : Term n} {p q : Sequence a b} {r s : Sequence b c} →
    (u : Atom p q) → (v : Atom r s) → Square.context target k u v →
    AtomicSquare target u v → AtomicSquare target (under-atom k u) (under-atom k v) → Set
  context k u v alignment witness chosen = Aligned.Coherent alignment (Mapped.context k u v witness) chosen

  prefix : {n : Nat} {a b c d : Term n} → (t : Sequence a b) →
    {p q : Sequence b c} {r s : Sequence c d} → (u : Atom p q) → (v : Atom r s) →
    Square.prefix target t u v → AtomicSquare target u v → AtomicSquare target (before-atom t u) v → Set
  prefix t u v alignment witness chosen = Aligned.Coherent alignment (Mapped.prefix t u v witness) chosen

  suffix : {n : Nat} {a b c d : Term n} → (t : Sequence c d) →
    {p q : Sequence a b} {r s : Sequence b c} → (u : Atom p q) → (v : Atom r s) →
    Square.suffix target t u v → AtomicSquare target u v → AtomicSquare target u (after-atom v t) → Set
  suffix t u v alignment witness chosen = Aligned.Coherent alignment (Mapped.suffix t u v witness) chosen

-- Equality of selected square witnesses is evidence beyond endpoint alignment.
record Coherence (target : Target) (actions : Actions target) (interchange : AtomicInterchange target)
  (alignments : Alignments target) : Set where
  module Local = LocalCoherence target actions
  field
    substitution : {source destination : Nat} → (σ : Substitution source destination) →
      {a b c : Term destination} {p q : Sequence a b} {r s : Sequence b c} →
      (u : Atom p q) → (v : Atom r s) →
      Local.substitution σ u v (Alignments.substitution alignments σ u v)
        (AtomicInterchange.commute interchange u v)
        (AtomicInterchange.commute interchange (substituted-atom σ u) (substituted-atom σ v))
    context : {n : Nat} → (k : Context n) →
      {a b c : Term n} {p q : Sequence a b} {r s : Sequence b c} →
      (u : Atom p q) → (v : Atom r s) →
      Local.context k u v (Alignments.context alignments k u v)
        (AtomicInterchange.commute interchange u v)
        (AtomicInterchange.commute interchange (under-atom k u) (under-atom k v))
    prefix : {n : Nat} {a b c d : Term n} → (t : Sequence a b) →
      {p q : Sequence b c} {r s : Sequence c d} → (u : Atom p q) → (v : Atom r s) →
      Local.prefix t u v (Alignments.prefix alignments t u v)
        (AtomicInterchange.commute interchange u v)
        (AtomicInterchange.commute interchange (before-atom t u) v)
    suffix : {n : Nat} {a b c d : Term n} → (t : Sequence c d) →
      {p q : Sequence a b} {r s : Sequence b c} → (u : Atom p q) → (v : Atom r s) →
      Local.suffix t u v (Alignments.suffix alignments t u v)
        (AtomicInterchange.commute interchange u v)
        (AtomicInterchange.commute interchange u (after-atom v t))

counting-alignments : Alignments counting
Alignment.first (Alignments.substitution counting-alignments σ u v) = refl
Alignment.last (Alignments.substitution counting-alignments σ u v) = refl
Alignment.first (Alignments.context counting-alignments k u v) = refl
Alignment.last (Alignments.context counting-alignments k u v) = refl
Alignment.first (Alignments.prefix counting-alignments t u v) = refl
Alignment.last (Alignments.prefix counting-alignments t u v) = refl
Alignment.first (Alignments.suffix counting-alignments t u v) = refl
Alignment.last (Alignments.suffix counting-alignments t u v) = refl

counting-coherence : Coherence counting counting-actions counting-interchange counting-alignments
Coherence.substitution counting-coherence σ u v = refl
Coherence.context counting-coherence k u v = refl
Coherence.prefix counting-coherence t u v = refl
Coherence.suffix counting-coherence t u v = refl

private
  is-substituted : {n : Nat} {a b : Term n} {p q : Sequence a b} → Atom p q → Bool
  is-substituted (root term) = false
  is-substituted (duplicate c step) = false
  is-substituted (erase-condition t step) = false
  is-substituted (exchange c left right) = false
  is-substituted (substituted-atom σ atom) = true
  is-substituted (under-atom k atom) = false
  is-substituted (before-atom r atom) = false
  is-substituted (after-atom atom r) = false

  first-substituted : {n : Nat} {a b : Term n} {p q : Sequence a b} → Chain p q → Bool
  first-substituted stop = false
  first-substituted (link atom rest) = is-substituted atom

  distinguish : Bool → Set
  distinguish true = ⊤
  distinguish false = Empty

  term : Term zero
  term = lit true

  left-atom : Atom (true-route (branch (lit true) term term)) (same-route (branch (lit true) term term))
  left-atom = root (branch (lit true) term term)

  right-atom : Atom (true-route term) (same-route term)
  right-atom = root term

retained-substitution-unaligned : Square.substitution retained param left-atom right-atom → Empty
retained-substitution-unaligned alignment = along distinguish
  (λ i → first-substituted (equal i)) tt
  where
    source = substitute-chain param (horizontal-left left-atom right-atom)
    destination = horizontal-left (substituted-atom param left-atom) (substituted-atom param right-atom)
    equal : source ≡ destination
    equal = compose (inverse (retained-run source))
      (compose (inverse (reindex-refl (Vertical.Hom (Target.vertical retained _ _)) (Interpret.run retained source)))
        (compose (Alignment.first alignment) (retained-run destination)))

retained-no-alignments : Alignments retained → Empty
retained-no-alignments alignments = retained-substitution-unaligned
  (Alignments.substitution alignments param left-atom right-atom)
