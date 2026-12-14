{-# OPTIONS --safe --cubical #-}

module VavCanonicalSquare where

open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Cubical.Transport using (inverse)
open import Vav.Target using (Term)
open import VavRewriteSpec
open import VavComparisonSpec
open import VavComparisonTarget using (Target; AtomicSquare; module Interpret)
open import VavComparisonAction using (Actions; VerticalMap; Lift; module Equivariance; module TransportedSquare)
open import VavSquareCoherence using (Alignment; Alignments; module Aligned; reindex)
open import VavFramedMap using (Frame; Map; then; then-apply)

frame : (target : Target) → {n : Nat} {a b c : Term n} {p q : Sequence a b} {r s : Sequence b c} →
  Atom p q → Atom r s → Frame
Frame.Carrier (frame target {a = a} {c = c} {p} {q} {r} {s} u v) =
  Vertical.Hom (Target.vertical target a c) (append p r) (append q s)
Frame.first (frame target u v) = Interpret.run target (horizontal-left u v)
Frame.last (frame target u v) = Interpret.run target (horizontal-right u v)

module Canonical (target : Target) (actions : Actions target) (alignments : Alignments target) where
  open Target target
  open Interpret target
  module E = Equivariance target actions
  module Mapped = TransportedSquare target actions

  module Substitution {l n : Nat} (σ : Substitution l n)
    {a b c : Term n} {p q : Sequence a b} {r s : Sequence b c} (u : Atom p q) (v : Atom r s) where
    private
      mapped : Frame
      Frame.Carrier mapped = Vertical.Hom (vertical (substitute σ a) (substitute σ c)) (substitute-sequence σ (append p r)) (substitute-sequence σ (append q s))
      Frame.first mapped = run ((substitute-chain σ) (horizontal-left u v))
      Frame.last mapped = run ((substitute-chain σ) (horizontal-right u v))

      fold-map : Map (frame target u v) mapped
      Map.function fold-map = VerticalMap.map (Lift.action (Actions.substitution actions σ))
      Alignment.first (Map.alignment fold-map) = E.SubstitutionLift.equivariant σ (horizontal-left u v)
      Alignment.last (Map.alignment fold-map) = E.SubstitutionLift.equivariant σ (horizontal-right u v)

      boundary : Map mapped (frame target (substituted-atom σ u) (substituted-atom σ v))
      Map.function boundary = reindex (Vertical.Hom (vertical (substitute σ a) (substitute σ c))) (substitute-append σ p r) (substitute-append σ q s)
      Map.alignment boundary = Alignments.substitution alignments σ u v

    map : Map (frame target u v) (frame target (substituted-atom σ u) (substituted-atom σ v))
    map = then fold-map boundary

    -- This is LocalCoherence's aligned source path; no chosen destination witness is supplied.
    apply : (w : AtomicSquare target u v) → Map.apply map w ≡
      Aligned.path (Alignments.substitution alignments σ u v) (Mapped.substitution σ u v w)
    apply w = inverse (then-apply fold-map boundary w)

  module Under {n : Nat} (k : Context n)
    {a b c : Term n} {p q : Sequence a b} {r s : Sequence b c} (u : Atom p q) (v : Atom r s) where
    private
      mapped : Frame
      Frame.Carrier mapped = Vertical.Hom (vertical (plug k a) (plug k c)) (under-sequence k (append p r)) (under-sequence k (append q s))
      Frame.first mapped = run ((under-chain k) (horizontal-left u v))
      Frame.last mapped = run ((under-chain k) (horizontal-right u v))

      fold-map : Map (frame target u v) mapped
      Map.function fold-map = VerticalMap.map (Lift.action (Actions.context actions k))
      Alignment.first (Map.alignment fold-map) = E.ContextLift.equivariant k (horizontal-left u v)
      Alignment.last (Map.alignment fold-map) = E.ContextLift.equivariant k (horizontal-right u v)

      boundary : Map mapped (frame target (under-atom k u) (under-atom k v))
      Map.function boundary = reindex (Vertical.Hom (vertical (plug k a) (plug k c))) (under-append k p r) (under-append k q s)
      Map.alignment boundary = Alignments.context alignments k u v

    map : Map (frame target u v) (frame target (under-atom k u) (under-atom k v))
    map = then fold-map boundary

    -- This is LocalCoherence's aligned source path; no chosen destination witness is supplied.
    apply : (w : AtomicSquare target u v) → Map.apply map w ≡
      Aligned.path (Alignments.context alignments k u v) (Mapped.context k u v w)
    apply w = inverse (then-apply fold-map boundary w)

  module Prefix {n : Nat} {d a b c : Term n} (t : Sequence d a)
    {p q : Sequence a b} {r s : Sequence b c} (u : Atom p q) (v : Atom r s) where
    private
      mapped : Frame
      Frame.Carrier mapped = Vertical.Hom (vertical (d) (c)) (append t (append p r)) (append t (append q s))
      Frame.first mapped = run ((before-chain t) (horizontal-left u v))
      Frame.last mapped = run ((before-chain t) (horizontal-right u v))

      fold-map : Map (frame target u v) mapped
      Map.function fold-map = VerticalMap.map (Lift.action (Actions.prefix actions t))
      Alignment.first (Map.alignment fold-map) = E.PrefixLift.equivariant t (horizontal-left u v)
      Alignment.last (Map.alignment fold-map) = E.PrefixLift.equivariant t (horizontal-right u v)

      boundary : Map mapped (frame target (before-atom t u) (v))
      Map.function boundary = reindex (Vertical.Hom (vertical (d) (c))) (inverse (append-assoc t p r)) (inverse (append-assoc t q s))
      Map.alignment boundary = Alignments.prefix alignments t u v

    map : Map (frame target u v) (frame target (before-atom t u) (v))
    map = then fold-map boundary

    -- This is LocalCoherence's aligned source path; no chosen destination witness is supplied.
    apply : (w : AtomicSquare target u v) → Map.apply map w ≡
      Aligned.path (Alignments.prefix alignments t u v) (Mapped.prefix t u v w)
    apply w = inverse (then-apply fold-map boundary w)

  module Suffix {n : Nat} {a b c d : Term n} (t : Sequence c d)
    {p q : Sequence a b} {r s : Sequence b c} (u : Atom p q) (v : Atom r s) where
    private
      mapped : Frame
      Frame.Carrier mapped = Vertical.Hom (vertical (a) (d)) (append (append p r) t) (append (append q s) t)
      Frame.first mapped = run ((after-chain t) (horizontal-left u v))
      Frame.last mapped = run ((after-chain t) (horizontal-right u v))

      fold-map : Map (frame target u v) mapped
      Map.function fold-map = VerticalMap.map (Lift.action (Actions.suffix actions t))
      Alignment.first (Map.alignment fold-map) = E.SuffixLift.equivariant t (horizontal-left u v)
      Alignment.last (Map.alignment fold-map) = E.SuffixLift.equivariant t (horizontal-right u v)

      boundary : Map mapped (frame target (u) (after-atom v t))
      Map.function boundary = reindex (Vertical.Hom (vertical (a) (d))) (append-assoc p r t) (append-assoc q s t)
      Map.alignment boundary = Alignments.suffix alignments t u v

    map : Map (frame target u v) (frame target (u) (after-atom v t))
    map = then fold-map boundary

    -- This is LocalCoherence's aligned source path; no chosen destination witness is supplied.
    apply : (w : AtomicSquare target u v) → Map.apply map w ≡
      Aligned.path (Alignments.suffix alignments t u v) (Mapped.suffix t u v w)
    apply w = inverse (then-apply fold-map boundary w)
