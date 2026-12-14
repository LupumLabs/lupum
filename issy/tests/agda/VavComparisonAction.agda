{-# OPTIONS --safe --cubical #-}

module VavComparisonAction where

open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Vav.Target using (Term)
open import Cubical.Transport using (refl; compose; inverse)
open import VavRewriteSpec
open import VavComparisonSpec
import VavComparisonEquations as Equations
open import VavComparisonTarget using (Target; module Interpret; AtomicSquare; AtomicInterchange; retained; retained-no-interchange; retained-reflects; counting)

record VerticalMap {A B : Set} (C : Vertical A) (D : Vertical B) (objects : A → B) : Set where
  field
    map : {a b : A} → Vertical.Hom C a b → Vertical.Hom D (objects a) (objects b)
    on-unit : {a : A} → map (Vertical.unit C {a}) ≡ Vertical.unit D
    on-paste : {a b c : A} → (u : Vertical.Hom C a b) → (v : Vertical.Hom C b c) →
      map (Vertical.then C u v) ≡ Vertical.then D (map u) (map v)

record Lift {A B : Set} {E : A → A → Set} {F : B → B → Set}
  (C : Vertical A) (D : Vertical B) (objects : A → B)
  (edges : {a b : A} → E a b → F (objects a) (objects b))
  (source : {a b : A} → E a b → Vertical.Hom C a b)
  (target : {a b : B} → F a b → Vertical.Hom D a b) : Set where
  field
    action : VerticalMap C D objects
    on-atom : {a b : A} → (edge : E a b) → VerticalMap.map action (source edge) ≡ target (edges edge)

identity-map : {A : Set} → (C : Vertical A) → VerticalMap C C (λ a → a)
VerticalMap.map (identity-map C) value = value
VerticalMap.on-unit (identity-map C) = refl
VerticalMap.on-paste (identity-map C) u v = refl

compose-map : {A B K : Set} {C : Vertical A} {D : Vertical B} {H : Vertical K}
  {f : A → B} {g : B → K} → VerticalMap C D f → VerticalMap D H g → VerticalMap C H (λ a → g (f a))
VerticalMap.map (compose-map left right) value = VerticalMap.map right (VerticalMap.map left value)
VerticalMap.on-unit (compose-map left right) = compose
  (λ i → VerticalMap.map right (VerticalMap.on-unit left i)) (VerticalMap.on-unit right)
VerticalMap.on-paste (compose-map left right) u v = compose
  (λ i → VerticalMap.map right (VerticalMap.on-paste left u v i))
  (VerticalMap.on-paste right (VerticalMap.map left u) (VerticalMap.map left v))

identity-lift : {A : Set} {E : A → A → Set} → (C : Vertical A) →
  (generator : {a b : A} → E a b → Vertical.Hom C a b) →
  Lift C C (λ a → a) (λ edge → edge) generator generator
Lift.action (identity-lift C generator) = identity-map C
Lift.on-atom (identity-lift C generator) edge = refl

-- Composition retains the nested edge labels supplied by the two lifts.
compose-lift : {A B K : Set} {E : A → A → Set} {F : B → B → Set} {G : K → K → Set}
  {C : Vertical A} {D : Vertical B} {H : Vertical K} {f : A → B} {g : B → K}
  {ef : {a b : A} → E a b → F (f a) (f b)}
  {fg : {a b : B} → F a b → G (g a) (g b)}
  {source : {a b : A} → E a b → Vertical.Hom C a b}
  {middle : {a b : B} → F a b → Vertical.Hom D a b}
  {target : {a b : K} → G a b → Vertical.Hom H a b} →
  Lift C D f ef source middle → Lift D H g fg middle target →
  Lift C H (λ a → g (f a)) (λ edge → fg (ef edge)) source target
Lift.action (compose-lift left right) = compose-map (Lift.action left) (Lift.action right)
Lift.on-atom (compose-lift {ef = ef} left right) edge = compose
  (λ i → VerticalMap.map (Lift.action right) (Lift.on-atom left edge i)) (Lift.on-atom right (ef edge))

module Lifted {A B : Set} {E : A → A → Set} {F : B → B → Set}
  {C : Vertical A} {D : Vertical B} {objects : A → B}
  {edges : {a b : A} → E a b → F (objects a) (objects b)}
  {source : {a b : A} → E a b → Vertical.Hom C a b}
  {target : {a b : B} → F a b → Vertical.Hom D a b}
  (lift : Lift C D objects edges source target) where
  open Lift lift
  open VerticalMap action
  module Source = Interpretation C source
  module Destination = Interpretation D target

  equivariant : {a b : A} → (path : Route E a b) →
    map (Source.fold path) ≡ Destination.fold (map-route objects edges path)
  equivariant stop = on-unit
  equivariant (link edge rest) = compose (on-paste (source edge) (Source.fold rest))
    (λ i → Vertical.then D (on-atom edge i) (equivariant rest i))

  respects : {a b : A} → (u v : Route E a b) → Source.fold u ≡ Source.fold v →
    Destination.fold (map-route objects edges u) ≡ Destination.fold (map-route objects edges v)
  respects u v equal = compose (inverse (equivariant u))
    (compose (λ i → map (equal i)) (equivariant v))

-- Each action is lawful separately. No equations between action labels are imposed.
record Actions (target : Target) : Set where
  open Target target
  field
    substitution : {source destination : Nat} → (σ : Substitution source destination) → {a b : Term destination} →
      Lift (vertical a b) (vertical (substitute σ a) (substitute σ b))
        (substitute-sequence σ) (substituted-atom σ) on-atom on-atom
    context : {n : Nat} → (c : Context n) → {a b : Term n} →
      Lift (vertical a b) (vertical (plug c a) (plug c b))
        (under-sequence c) (under-atom c) on-atom on-atom
    prefix : {n : Nat} {a b c : Term n} → (r : Sequence a b) →
      Lift (vertical b c) (vertical a c) (append r) (before-atom r) on-atom on-atom
    suffix : {n : Nat} {a b c : Term n} → (r : Sequence b c) →
      Lift (vertical a b) (vertical a c) (λ p → append p r) (λ atom → after-atom atom r) on-atom on-atom

module Equivariance (target : Target) (actions : Actions target) where
  open Actions actions
  open Interpret target

  module SubstitutionLift {source destination : Nat} (σ : Substitution source destination) {a b : Term destination} =
    Lifted (substitution σ {a} {b})
  module ContextLift {n : Nat} (c : Context n) {a b : Term n} = Lifted (context c {a} {b})
  module PrefixLift {n : Nat} {a b c : Term n} (r : Sequence a b) = Lifted (prefix {c = c} r)
  module SuffixLift {n : Nat} {a b c : Term n} (r : Sequence b c) = Lifted (suffix {a = a} r)

  raw-substitution : {source destination : Nat} → (σ : Substitution source destination) →
    {a b : Term destination} {p q : Sequence a b} → (w : Comparison p q) →
    VerticalMap.map (Lift.action (substitution σ)) (raw w) ≡ raw (substituted σ w)
  raw-substitution σ w = SubstitutionLift.equivariant σ (normalize w)

  raw-context : {n : Nat} → (c : VavRewriteSpec.Context n) →
    {a b : Term n} {p q : Sequence a b} → (w : Comparison p q) →
    VerticalMap.map (Lift.action (context c)) (raw w) ≡ raw (under c w)
  raw-context c w = ContextLift.equivariant c (normalize w)

  raw-prefix : {n : Nat} {a b c : Term n} → (r : Sequence a b) →
    {p q : Sequence b c} → (w : Comparison p q) →
    VerticalMap.map (Lift.action (prefix r)) (raw w) ≡ raw (before r w)
  raw-prefix r w = PrefixLift.equivariant r (normalize w)

  raw-suffix : {n : Nat} {a b c : Term n} → (r : Sequence b c) →
    {p q : Sequence a b} → (w : Comparison p q) →
    VerticalMap.map (Lift.action (suffix r)) (raw w) ≡ raw (after w r)
  raw-suffix r w = SuffixLift.equivariant r (normalize w)

retained-actions : Actions retained
VerticalMap.map (Lift.action (Actions.substitution retained-actions σ)) = substitute-chain σ
VerticalMap.on-unit (Lift.action (Actions.substitution retained-actions σ)) = refl
VerticalMap.on-paste (Lift.action (Actions.substitution retained-actions σ)) = substitute-join σ
Lift.on-atom (Actions.substitution retained-actions σ) atom = refl
VerticalMap.map (Lift.action (Actions.context retained-actions c)) = under-chain c
VerticalMap.on-unit (Lift.action (Actions.context retained-actions c)) = refl
VerticalMap.on-paste (Lift.action (Actions.context retained-actions c)) = under-join c
Lift.on-atom (Actions.context retained-actions c) atom = refl
VerticalMap.map (Lift.action (Actions.prefix retained-actions r)) = before-chain r
VerticalMap.on-unit (Lift.action (Actions.prefix retained-actions r)) = refl
VerticalMap.on-paste (Lift.action (Actions.prefix retained-actions r)) = before-join r
Lift.on-atom (Actions.prefix retained-actions r) atom = refl
VerticalMap.map (Lift.action (Actions.suffix retained-actions r)) = after-chain r
VerticalMap.on-unit (Lift.action (Actions.suffix retained-actions r)) = refl
VerticalMap.on-paste (Lift.action (Actions.suffix retained-actions r)) = after-join r
Lift.on-atom (Actions.suffix retained-actions r) atom = refl

counting-actions : Actions counting
VerticalMap.map (Lift.action (Actions.substitution counting-actions σ)) n = n
VerticalMap.on-unit (Lift.action (Actions.substitution counting-actions σ)) = refl
VerticalMap.on-paste (Lift.action (Actions.substitution counting-actions σ)) u v = refl
Lift.on-atom (Actions.substitution counting-actions σ) atom = refl
VerticalMap.map (Lift.action (Actions.context counting-actions c)) n = n
VerticalMap.on-unit (Lift.action (Actions.context counting-actions c)) = refl
VerticalMap.on-paste (Lift.action (Actions.context counting-actions c)) u v = refl
Lift.on-atom (Actions.context counting-actions c) atom = refl
VerticalMap.map (Lift.action (Actions.prefix counting-actions r)) n = n
VerticalMap.on-unit (Lift.action (Actions.prefix counting-actions r)) = refl
VerticalMap.on-paste (Lift.action (Actions.prefix counting-actions r)) u v = refl
Lift.on-atom (Actions.prefix counting-actions r) atom = refl
VerticalMap.map (Lift.action (Actions.suffix counting-actions r)) n = n
VerticalMap.on-unit (Lift.action (Actions.suffix counting-actions r)) = refl
VerticalMap.on-paste (Lift.action (Actions.suffix counting-actions r)) u v = refl
Lift.on-atom (Actions.suffix counting-actions r) atom = refl

-- Lawful actions do not provide an interchange capability.
actions-do-not-imply-interchange : ((target : Target) → Actions target → AtomicInterchange target) → Empty
actions-do-not-imply-interchange supply = retained-no-interchange (supply retained retained-actions)

retained-hole-nonidentity : {n : Nat} → (term : Term n) →
  VerticalMap.map (Lift.action (Actions.context retained-actions hole))
    (Interpret.raw retained (true-same term)) ≡ Interpret.raw retained (true-same term) → Empty
retained-hole-nonidentity term equal = Equations.labels-not-related term
  (retained-reflects (true-same term) (under hole (true-same term))
    (compose (inverse equal) (Equivariance.raw-context retained retained-actions hole (true-same term))))

-- Transporting a local witness does not supply canonical endpoint alignment.
module TransportedSquare (target : Target) (actions : Actions target) where
  open Interpret target
  module E = Equivariance target actions

  substitution : {source destination : Nat} → (σ : Substitution source destination) →
    {a b c : Term destination} {p q : Sequence a b} {r s : Sequence b c} →
    (u : Atom p q) → (v : Atom r s) → AtomicSquare target u v →
    run (substitute-chain σ (horizontal-left u v)) ≡ run (substitute-chain σ (horizontal-right u v))
  substitution σ u v witness = E.SubstitutionLift.respects σ (horizontal-left u v) (horizontal-right u v) witness

  context : {n : Nat} → (c : Context n) →
    {a b d : Term n} {p q : Sequence a b} {r s : Sequence b d} →
    (u : Atom p q) → (v : Atom r s) → AtomicSquare target u v →
    run (under-chain c (horizontal-left u v)) ≡ run (under-chain c (horizontal-right u v))
  context c u v witness = E.ContextLift.respects c (horizontal-left u v) (horizontal-right u v) witness

  prefix : {n : Nat} {a b c d : Term n} → (path : Sequence a b) →
    {p q : Sequence b c} {r s : Sequence c d} → (u : Atom p q) → (v : Atom r s) → AtomicSquare target u v →
    run (before-chain path (horizontal-left u v)) ≡ run (before-chain path (horizontal-right u v))
  prefix path u v witness = E.PrefixLift.respects path (horizontal-left u v) (horizontal-right u v) witness

  suffix : {n : Nat} {a b c d : Term n} → (path : Sequence c d) →
    {p q : Sequence a b} {r s : Sequence b c} → (u : Atom p q) → (v : Atom r s) → AtomicSquare target u v →
    run (after-chain path (horizontal-left u v)) ≡ run (after-chain path (horizontal-right u v))
  suffix path u v witness = E.SuffixLift.respects path (horizontal-left u v) (horizontal-right u v) witness

module TransportedInterchange (target : Target) (actions : Actions target)
  (capability : AtomicInterchange target) where
  open Interpret target
  module Mapped = TransportedSquare target actions

  substitution : {source destination : Nat} → (σ : Substitution source destination) →
    {a b c : Term destination} {p q : Sequence a b} {r s : Sequence b c} →
    (u : Atom p q) → (v : Atom r s) →
    run (substitute-chain σ (horizontal-left u v)) ≡ run (substitute-chain σ (horizontal-right u v))
  substitution σ u v = Mapped.substitution σ u v (AtomicInterchange.commute capability u v)

  context : {n : Nat} → (c : Context n) →
    {a b d : Term n} {p q : Sequence a b} {r s : Sequence b d} →
    (u : Atom p q) → (v : Atom r s) →
    run (under-chain c (horizontal-left u v)) ≡ run (under-chain c (horizontal-right u v))
  context c u v = Mapped.context c u v (AtomicInterchange.commute capability u v)

  prefix : {n : Nat} {a b c d : Term n} → (path : Sequence a b) →
    {p q : Sequence b c} {r s : Sequence c d} → (u : Atom p q) → (v : Atom r s) →
    run (before-chain path (horizontal-left u v)) ≡ run (before-chain path (horizontal-right u v))
  prefix path u v = Mapped.prefix path u v (AtomicInterchange.commute capability u v)

  suffix : {n : Nat} {a b c d : Term n} → (path : Sequence c d) →
    {p q : Sequence a b} {r s : Sequence b c} → (u : Atom p q) → (v : Atom r s) →
    run (after-chain path (horizontal-left u v)) ≡ run (after-chain path (horizontal-right u v))
  suffix path u v = Mapped.suffix path u v (AtomicInterchange.commute capability u v)
