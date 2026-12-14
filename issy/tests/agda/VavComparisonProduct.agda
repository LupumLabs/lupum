{-# OPTIONS --safe --cubical #-}

module VavComparisonProduct where

open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Cubical.Transport using (refl; compose)
open import Vav.Target using (Term)
open import VavRewriteSpec
open import VavComparisonSpec
open import VavComparisonTarget using (Target; module Interpret; AtomicInterchange)
open import VavComparisonAction using (Actions; VerticalMap; Lift; module Equivariance)
open import VavSquareCoherence using (Alignment; Alignments; Coherence)

data Side : Set where
  left right : Side

module Product (L R : Target) where
  component : Side → Target
  component left = L
  component right = R

  -- A finite dependent family makes path transport componentwise.
  target : Target
  Vertical.Hom (Target.vertical target a b) p q = (s : Side) → Vertical.Hom (Target.vertical (component s) a b) p q
  Vertical.unit (Target.vertical target a b) s = Vertical.unit (Target.vertical (component s) a b)
  Vertical.then (Target.vertical target a b) u v s = Vertical.then (Target.vertical (component s) a b) (u s) (v s)
  Vertical.left-unit (Target.vertical target a b) u i s = Vertical.left-unit (Target.vertical (component s) a b) (u s) i
  Vertical.right-unit (Target.vertical target a b) u i s = Vertical.right-unit (Target.vertical (component s) a b) (u s) i
  Vertical.assoc (Target.vertical target a b) u v w i s = Vertical.assoc (Target.vertical (component s) a b) (u s) (v s) (w s) i
  Target.on-atom target atom s = Target.on-atom (component s) atom

  run-component : {n : Nat} {a b : Term n} {p q : Sequence a b} → (s : Side) → (w : Chain p q) →
    Interpret.run target w s ≡ Interpret.run (component s) w
  run-component s stop = refl
  run-component {a = a} {b} s (link atom rest) i =
    Vertical.then (Target.vertical (component s) a b) (Target.on-atom (component s) atom) (run-component s rest i)

  raw-component : {n : Nat} {a b : Term n} {p q : Sequence a b} → (s : Side) → (w : Comparison p q) →
    Interpret.raw target w s ≡ Interpret.raw (component s) w
  raw-component s w = run-component s (normalize w)

  projection : {n : Nat} {a b : Term n} → (s : Side) →
    Lift (Target.vertical target a b) (Target.vertical (component s) a b)
      (λ p → p) (λ (atom : Atom _ _) → atom) (Target.on-atom target) (Target.on-atom (component s))
  VerticalMap.map (Lift.action (projection s)) w = w s
  VerticalMap.on-unit (Lift.action (projection s)) = refl
  VerticalMap.on-paste (Lift.action (projection s)) u v = refl
  Lift.on-atom (projection s) atom = refl

  component-actions : Actions L → Actions R → (s : Side) → Actions (component s)
  component-actions A B left = A
  component-actions A B right = B

  actions : Actions L → Actions R → Actions target
  VerticalMap.map (Lift.action (Actions.substitution (actions A B) σ)) w s =
    VerticalMap.map (Lift.action (Actions.substitution (component-actions A B s) σ)) (w s)
  VerticalMap.on-unit (Lift.action (Actions.substitution (actions A B) σ)) i s =
    VerticalMap.on-unit (Lift.action (Actions.substitution (component-actions A B s) σ)) i
  VerticalMap.on-paste (Lift.action (Actions.substitution (actions A B) σ)) u v i s =
    VerticalMap.on-paste (Lift.action (Actions.substitution (component-actions A B s) σ)) (u s) (v s) i
  Lift.on-atom (Actions.substitution (actions A B) σ) atom i s =
    Lift.on-atom (Actions.substitution (component-actions A B s) σ) atom i
  VerticalMap.map (Lift.action (Actions.context (actions A B) k)) w s =
    VerticalMap.map (Lift.action (Actions.context (component-actions A B s) k)) (w s)
  VerticalMap.on-unit (Lift.action (Actions.context (actions A B) k)) i s =
    VerticalMap.on-unit (Lift.action (Actions.context (component-actions A B s) k)) i
  VerticalMap.on-paste (Lift.action (Actions.context (actions A B) k)) u v i s =
    VerticalMap.on-paste (Lift.action (Actions.context (component-actions A B s) k)) (u s) (v s) i
  Lift.on-atom (Actions.context (actions A B) k) atom i s =
    Lift.on-atom (Actions.context (component-actions A B s) k) atom i
  VerticalMap.map (Lift.action (Actions.prefix (actions A B) r)) w s =
    VerticalMap.map (Lift.action (Actions.prefix (component-actions A B s) r)) (w s)
  VerticalMap.on-unit (Lift.action (Actions.prefix (actions A B) r)) i s =
    VerticalMap.on-unit (Lift.action (Actions.prefix (component-actions A B s) r)) i
  VerticalMap.on-paste (Lift.action (Actions.prefix (actions A B) r)) u v i s =
    VerticalMap.on-paste (Lift.action (Actions.prefix (component-actions A B s) r)) (u s) (v s) i
  Lift.on-atom (Actions.prefix (actions A B) r) atom i s =
    Lift.on-atom (Actions.prefix (component-actions A B s) r) atom i
  VerticalMap.map (Lift.action (Actions.suffix (actions A B) r)) w s =
    VerticalMap.map (Lift.action (Actions.suffix (component-actions A B s) r)) (w s)
  VerticalMap.on-unit (Lift.action (Actions.suffix (actions A B) r)) i s =
    VerticalMap.on-unit (Lift.action (Actions.suffix (component-actions A B s) r)) i
  VerticalMap.on-paste (Lift.action (Actions.suffix (actions A B) r)) u v i s =
    VerticalMap.on-paste (Lift.action (Actions.suffix (component-actions A B s) r)) (u s) (v s) i
  Lift.on-atom (Actions.suffix (actions A B) r) atom i s =
    Lift.on-atom (Actions.suffix (component-actions A B s) r) atom i

  component-interchange : AtomicInterchange L → AtomicInterchange R → (s : Side) → AtomicInterchange (component s)
  component-interchange I J left = I
  component-interchange I J right = J

  interchange : AtomicInterchange L → AtomicInterchange R → AtomicInterchange target
  AtomicInterchange.commute (interchange I J) u v i s =
    AtomicInterchange.commute (component-interchange I J s) u v i

  project-interchange : AtomicInterchange target → (s : Side) → AtomicInterchange (component s)
  AtomicInterchange.commute (project-interchange I s) u v i = AtomicInterchange.commute I u v i s

  component-alignments : Alignments L → Alignments R → (s : Side) → Alignments (component s)
  component-alignments X Y left = X
  component-alignments X Y right = Y

  alignments : Alignments L → Alignments R → Alignments target
  Alignment.first (Alignments.substitution (alignments X Y) σ u v) i s = Alignment.first (Alignments.substitution (component-alignments X Y s) σ u v) i
  Alignment.last (Alignments.substitution (alignments X Y) σ u v) i s = Alignment.last (Alignments.substitution (component-alignments X Y s) σ u v) i
  Alignment.first (Alignments.context (alignments X Y) k u v) i s = Alignment.first (Alignments.context (component-alignments X Y s) k u v) i
  Alignment.last (Alignments.context (alignments X Y) k u v) i s = Alignment.last (Alignments.context (component-alignments X Y s) k u v) i
  Alignment.first (Alignments.prefix (alignments X Y) t u v) i s = Alignment.first (Alignments.prefix (component-alignments X Y s) t u v) i
  Alignment.last (Alignments.prefix (alignments X Y) t u v) i s = Alignment.last (Alignments.prefix (component-alignments X Y s) t u v) i
  Alignment.first (Alignments.suffix (alignments X Y) t u v) i s = Alignment.first (Alignments.suffix (component-alignments X Y s) t u v) i
  Alignment.last (Alignments.suffix (alignments X Y) t u v) i s = Alignment.last (Alignments.suffix (component-alignments X Y s) t u v) i

  project-alignments : Alignments target → (s : Side) → Alignments (component s)
  Alignment.first (Alignments.substitution (project-alignments X s) σ u v) i = Alignment.first (Alignments.substitution X σ u v) i s
  Alignment.last (Alignments.substitution (project-alignments X s) σ u v) i = Alignment.last (Alignments.substitution X σ u v) i s
  Alignment.first (Alignments.context (project-alignments X s) k u v) i = Alignment.first (Alignments.context X k u v) i s
  Alignment.last (Alignments.context (project-alignments X s) k u v) i = Alignment.last (Alignments.context X k u v) i s
  Alignment.first (Alignments.prefix (project-alignments X s) t u v) i = Alignment.first (Alignments.prefix X t u v) i s
  Alignment.last (Alignments.prefix (project-alignments X s) t u v) i = Alignment.last (Alignments.prefix X t u v) i s
  Alignment.first (Alignments.suffix (project-alignments X s) t u v) i = Alignment.first (Alignments.suffix X t u v) i s
  Alignment.last (Alignments.suffix (project-alignments X s) t u v) i = Alignment.last (Alignments.suffix X t u v) i s

  module Compatible (A : Actions L) (B : Actions R) (I : AtomicInterchange L) (J : AtomicInterchange R)
    (X : Alignments L) (Y : Alignments R) where
    component-coherence : Coherence L A I X → Coherence R B J Y → (s : Side) →
      Coherence (component s) (component-actions A B s) (component-interchange I J s) (component-alignments X Y s)
    component-coherence C D left = C
    component-coherence C D right = D

    combine : Coherence L A I X → Coherence R B J Y →
      Coherence target (actions A B) (interchange I J) (alignments X Y)
    Coherence.substitution (combine C D) σ u v i j s = Coherence.substitution (component-coherence C D s) σ u v i j
    Coherence.context (combine C D) k u v i j s = Coherence.context (component-coherence C D s) k u v i j
    Coherence.prefix (combine C D) t u v i j s = Coherence.prefix (component-coherence C D s) t u v i j
    Coherence.suffix (combine C D) t u v i j s = Coherence.suffix (component-coherence C D s) t u v i j

    project : Coherence target (actions A B) (interchange I J) (alignments X Y) → (s : Side) →
      Coherence (component s) (component-actions A B s) (component-interchange I J s) (component-alignments X Y s)
    Coherence.substitution (project C s) σ u v i j = Coherence.substitution C σ u v i j s
    Coherence.context (project C s) k u v i j = Coherence.context C k u v i j s
    Coherence.prefix (project C s) t u v i j = Coherence.prefix C t u v i j s
    Coherence.suffix (project C s) t u v i j = Coherence.suffix C t u v i j s

  module ActionProjection (A : Actions L) (B : Actions R) where
    module E = Equivariance target (actions A B)

    substitution : {source destination : Nat} → (σ : Substitution source destination) →
      {a b : Term destination} {p q : Sequence a b} → (w : Comparison p q) → (s : Side) →
      VerticalMap.map (Lift.action (Actions.substitution (actions A B) σ)) (Interpret.raw target w) s ≡
      Interpret.raw (component s) (substituted σ w)
    substitution σ w s = compose (λ i → E.raw-substitution σ w i s) (raw-component s (substituted σ w))

    context : {n : Nat} → (c : Context n) → {a b : Term n} {p q : Sequence a b} →
      (w : Comparison p q) → (s : Side) →
      VerticalMap.map (Lift.action (Actions.context (actions A B) c)) (Interpret.raw target w) s ≡
      Interpret.raw (component s) (under c w)
    context c w s = compose (λ i → E.raw-context c w i s) (raw-component s (under c w))

    prefix : {n : Nat} {a b c : Term n} → (r : Sequence a b) → {p q : Sequence b c} →
      (w : Comparison p q) → (s : Side) →
      VerticalMap.map (Lift.action (Actions.prefix (actions A B) r)) (Interpret.raw target w) s ≡
      Interpret.raw (component s) (before r w)
    prefix r w s = compose (λ i → E.raw-prefix r w i s) (raw-component s (before r w))

    suffix : {n : Nat} {a b c : Term n} → (r : Sequence b c) → {p q : Sequence a b} →
      (w : Comparison p q) → (s : Side) →
      VerticalMap.map (Lift.action (Actions.suffix (actions A B) r)) (Interpret.raw target w) s ≡
      Interpret.raw (component s) (after w r)
    suffix r w s = compose (λ i → E.raw-suffix r w i s) (raw-component s (after w r))
