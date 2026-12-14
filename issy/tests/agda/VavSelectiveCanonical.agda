{-# OPTIONS --safe --cubical #-}

module VavSelectiveCanonical where

open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Cubical.Transport using (refl; compose; inverse)
open import Vav.Target using (Term; param)
open import VavRewriteSpec
open import VavComparisonSpec using (Atom; substituted-atom; under-atom; before-atom; after-atom)
open import VavComparisonProduct using (Side; left; right)
open import VavSquareCoherence using (Alignment)
open import VavFramedMap using (Frame; Map; Compatible; then; then-apply) renaming (identity to frame-identity)
open import VavWitnessCircle using (base)
import VavCanonicalSquare as Canonical
import VavSelectiveSquare as Selective
import VavHigherWitness as Higher
import VavWordTransport as WordTransport
import VavAlignedTransport as Transport

Observation : Side → Set
Observation left = Selective.Word
Observation right = Higher.Word

-- This common carrier retains both components, including the complete higher path.
frame : Selective.Kind → Selective.Kind → Frame
Frame.Carrier (frame a b) = (side : Side) → Observation side
Frame.first (frame a b) left = a ∷ b ∷ []
Frame.first (frame a b) right = base ∷ base ∷ []
Frame.last (frame a b) left = b ∷ a ∷ []
Frame.last (frame a b) right = base ∷ base ∷ []

module At {n : Nat} {a b c : Term n} {p q : Sequence a b} {r s : Sequence b c}
  (u : Atom p q) (v : Atom r s) where

  source = Canonical.frame Selective.Combined.target u v
  observed = frame (Selective.kind u) (Selective.kind v)

  encode : Frame.Carrier source → Frame.Carrier observed
  encode value left = value left
  encode value right = value right

  decode : Frame.Carrier observed → Frame.Carrier source
  decode value left = value left
  decode value right = value right

  decode-encode : (value : Frame.Carrier source) → decode (encode value) ≡ value
  decode-encode value i left = value left
  decode-encode value i right = value right

  encode-decode : (value : Frame.Carrier observed) → encode (decode value) ≡ value
  encode-decode value i left = value left
  encode-decode value i right = value right

  encode-witness : Frame.Witness source → Frame.Witness observed
  encode-witness w i left = w i left
  encode-witness w i right = w i right

  reflect-witness : (w z : Frame.Witness source) → encode-witness w ≡ encode-witness z → w ≡ z
  reflect-witness w z equal i j left = equal i j left
  reflect-witness w z equal i j right = equal i j right

  module C = Canonical.Canonical Selective.Combined.target Selective.combined-actions Selective.combined-alignments

  module Substitution {m : Nat} (σ : Substitution m n) where
    module Actual = C.Substitution σ u v

    map : Map observed observed
    Map.function map value left = Map.function Actual.map (decode value) left
    Map.function map value right = Map.function Actual.map (decode value) right
    Alignment.first (Map.alignment map) i left = Alignment.first (Map.alignment Actual.map) i left
    Alignment.first (Map.alignment map) i right = Alignment.first (Map.alignment Actual.map) i right
    Alignment.last (Map.alignment map) i left = Alignment.last (Map.alignment Actual.map) i left
    Alignment.last (Map.alignment map) i right = Alignment.last (Map.alignment Actual.map) i right

    homotopy : (value : Frame.Carrier observed) → Map.function map value ≡ value
    homotopy value i left = WordTransport.unshift (value left) i
    homotopy value i right = WordTransport.unshift (value right) i

    compatible : Compatible map (frame-identity observed) homotopy
    Compatible.first compatible i j left = compose
      (λ k → WordTransport.shift (WordTransport.two-loop-null (Selective.kind u) (Selective.kind v) i k)) refl j
    Compatible.first compatible i j right = compose
      (λ k → WordTransport.shift (WordTransport.two-loop-null base base i k)) refl j
    Compatible.last compatible i j left = compose
      (λ k → WordTransport.shift (WordTransport.two-loop-null (Selective.kind v) (Selective.kind u) i k)) refl j
    Compatible.last compatible i j right = compose
      (λ k → WordTransport.shift (WordTransport.two-loop-null base base i k)) refl j

    canonical : Frame.Witness source → Frame.Witness observed
    canonical w i left = Map.apply Actual.map w i left
    canonical w i right = Map.apply Actual.map w i right

    realizes : (w : Frame.Witness source) → Map.apply map (encode-witness w) ≡ canonical w
    realizes w i j left = Map.apply Actual.map w j left
    realizes w i j right = Map.apply Actual.map w j right

    preserves : (w : Frame.Witness source) → canonical w ≡ encode-witness w
    preserves w = compose (inverse (realizes w))
      (compose (Compatible.witness compatible (encode-witness w)) (Transport.identity-path (encode-witness w)))

  module Under (k : Context n) where
    module Actual = C.Under k u v

    map : Map observed observed
    Map.function map value left = Map.function Actual.map (decode value) left
    Map.function map value right = Map.function Actual.map (decode value) right
    Alignment.first (Map.alignment map) i left = Alignment.first (Map.alignment Actual.map) i left
    Alignment.first (Map.alignment map) i right = Alignment.first (Map.alignment Actual.map) i right
    Alignment.last (Map.alignment map) i left = Alignment.last (Map.alignment Actual.map) i left
    Alignment.last (Map.alignment map) i right = Alignment.last (Map.alignment Actual.map) i right

    homotopy : (value : Frame.Carrier observed) → Map.function map value ≡ value
    homotopy value i left = WordTransport.unshift (value left) i
    homotopy value i right = WordTransport.unshift (value right) i

    compatible : Compatible map (frame-identity observed) homotopy
    Compatible.first compatible i j left = compose
      (λ k → WordTransport.shift (WordTransport.two-loop-null (Selective.kind u) (Selective.kind v) i k)) refl j
    Compatible.first compatible i j right = compose
      (λ k → WordTransport.shift (WordTransport.two-loop-null base base i k)) refl j
    Compatible.last compatible i j left = compose
      (λ k → WordTransport.shift (WordTransport.two-loop-null (Selective.kind v) (Selective.kind u) i k)) refl j
    Compatible.last compatible i j right = compose
      (λ k → WordTransport.shift (WordTransport.two-loop-null base base i k)) refl j

    canonical : Frame.Witness source → Frame.Witness observed
    canonical w i left = Map.apply Actual.map w i left
    canonical w i right = Map.apply Actual.map w i right

    realizes : (w : Frame.Witness source) → Map.apply map (encode-witness w) ≡ canonical w
    realizes w i j left = Map.apply Actual.map w j left
    realizes w i j right = Map.apply Actual.map w j right

    preserves : (w : Frame.Witness source) → canonical w ≡ encode-witness w
    preserves w = compose (inverse (realizes w))
      (compose (Compatible.witness compatible (encode-witness w)) (Transport.identity-path (encode-witness w)))

  module Prefix {d : Term n} (t : Sequence d a) where
    module Actual = C.Prefix t u v

    map : Map observed observed
    Map.function map value left = Map.function Actual.map (decode value) left
    Map.function map value right = Map.function Actual.map (decode value) right
    Alignment.first (Map.alignment map) i left = Alignment.first (Map.alignment Actual.map) i left
    Alignment.first (Map.alignment map) i right = Alignment.first (Map.alignment Actual.map) i right
    Alignment.last (Map.alignment map) i left = Alignment.last (Map.alignment Actual.map) i left
    Alignment.last (Map.alignment map) i right = Alignment.last (Map.alignment Actual.map) i right

    homotopy : (value : Frame.Carrier observed) → Map.function map value ≡ value
    homotopy value i left = WordTransport.unshift (value left) i
    homotopy value i right = WordTransport.unshift (value right) i

    compatible : Compatible map (frame-identity observed) homotopy
    Compatible.first compatible i j left = compose
      (λ k → WordTransport.shift (WordTransport.two-loop-null (Selective.kind u) (Selective.kind v) i k)) refl j
    Compatible.first compatible i j right = compose
      (λ k → WordTransport.shift (WordTransport.two-loop-null base base i k)) refl j
    Compatible.last compatible i j left = compose
      (λ k → WordTransport.shift (WordTransport.two-loop-null (Selective.kind v) (Selective.kind u) i k)) refl j
    Compatible.last compatible i j right = compose
      (λ k → WordTransport.shift (WordTransport.two-loop-null base base i k)) refl j

    canonical : Frame.Witness source → Frame.Witness observed
    canonical w i left = Map.apply Actual.map w i left
    canonical w i right = Map.apply Actual.map w i right

    realizes : (w : Frame.Witness source) → Map.apply map (encode-witness w) ≡ canonical w
    realizes w i j left = Map.apply Actual.map w j left
    realizes w i j right = Map.apply Actual.map w j right

    preserves : (w : Frame.Witness source) → canonical w ≡ encode-witness w
    preserves w = compose (inverse (realizes w))
      (compose (Compatible.witness compatible (encode-witness w)) (Transport.identity-path (encode-witness w)))

  module Suffix {d : Term n} (t : Sequence c d) where
    module Actual = C.Suffix t u v

    map : Map observed observed
    Map.function map value left = Map.function Actual.map (decode value) left
    Map.function map value right = Map.function Actual.map (decode value) right
    Alignment.first (Map.alignment map) i left = Alignment.first (Map.alignment Actual.map) i left
    Alignment.first (Map.alignment map) i right = Alignment.first (Map.alignment Actual.map) i right
    Alignment.last (Map.alignment map) i left = Alignment.last (Map.alignment Actual.map) i left
    Alignment.last (Map.alignment map) i right = Alignment.last (Map.alignment Actual.map) i right

    homotopy : (value : Frame.Carrier observed) → Map.function map value ≡ value
    homotopy value i left = WordTransport.unshift (value left) i
    homotopy value i right = WordTransport.unshift (value right) i

    compatible : Compatible map (frame-identity observed) homotopy
    Compatible.first compatible i j left = compose
      (λ k → WordTransport.shift (WordTransport.two-loop-null (Selective.kind u) (Selective.kind v) i k)) refl j
    Compatible.first compatible i j right = compose
      (λ k → WordTransport.shift (WordTransport.two-loop-null base base i k)) refl j
    Compatible.last compatible i j left = compose
      (λ k → WordTransport.shift (WordTransport.two-loop-null (Selective.kind v) (Selective.kind u) i k)) refl j
    Compatible.last compatible i j right = compose
      (λ k → WordTransport.shift (WordTransport.two-loop-null base base i k)) refl j

    canonical : Frame.Witness source → Frame.Witness observed
    canonical w i left = Map.apply Actual.map w i left
    canonical w i right = Map.apply Actual.map w i right

    realizes : (w : Frame.Witness source) → Map.apply map (encode-witness w) ≡ canonical w
    realizes w i j left = Map.apply Actual.map w j left
    realizes w i j right = Map.apply Actual.map w j right

    preserves : (w : Frame.Witness source) → canonical w ≡ encode-witness w
    preserves w = compose (inverse (realizes w))
      (compose (Compatible.witness compatible (encode-witness w)) (Transport.identity-path (encode-witness w)))

-- Compare actual successive transports in the faithful common carrier. This does
-- not identify the differently labelled destination atoms or their proof pastings.
module Laws {n : Nat} {a b c : Term n} {p q : Sequence a b} {r s : Sequence b c}
  (u : Atom p q) (v : Atom r s) where

  module Source = At u v

  substitution-identity : (w : Frame.Witness Source.source) →
    Source.Substitution.canonical param w ≡ Source.encode-witness w
  substitution-identity = Source.Substitution.preserves param

  context-identity : (w : Frame.Witness Source.source) →
    Source.Under.canonical hole w ≡ Source.encode-witness w
  context-identity = Source.Under.preserves hole

  prefix-identity : (w : Frame.Witness Source.source) →
    Source.Prefix.canonical done w ≡ Source.encode-witness w
  prefix-identity = Source.Prefix.preserves done

  suffix-identity : (w : Frame.Witness Source.source) →
    Source.Suffix.canonical done w ≡ Source.encode-witness w
  suffix-identity = Source.Suffix.preserves done

  module Substitution {m l : Nat} (σ : Substitution m n) (τ : Substitution l m) where
    module First = Source.Substitution σ
    module Destination = At (substituted-atom σ u) (substituted-atom σ v)
    module Second = Destination.Substitution τ
    module Combined = Source.Substitution (λ x → substitute τ (σ x))

    intermediate : (w : Frame.Witness Source.source) →
      Destination.encode-witness (Map.apply First.Actual.map w) ≡ First.canonical w
    intermediate w i j left = Map.apply First.Actual.map w j left
    intermediate w i j right = Map.apply First.Actual.map w j right

    composition : (w : Frame.Witness Source.source) →
      Second.canonical (Map.apply First.Actual.map w) ≡ Combined.canonical w
    composition w = compose (Second.preserves (Map.apply First.Actual.map w))
      (compose (intermediate w) (compose (First.preserves w) (inverse (Combined.preserves w))))

  module Under (k h : Context n) where
    module First = Source.Under k
    module Destination = At (under-atom k u) (under-atom k v)
    module Second = Destination.Under h
    module Combined = Source.Under (compose-context h k)

    intermediate : (w : Frame.Witness Source.source) →
      Destination.encode-witness (Map.apply First.Actual.map w) ≡ First.canonical w
    intermediate w i j left = Map.apply First.Actual.map w j left
    intermediate w i j right = Map.apply First.Actual.map w j right

    composition : (w : Frame.Witness Source.source) →
      Second.canonical (Map.apply First.Actual.map w) ≡ Combined.canonical w
    composition w = compose (Second.preserves (Map.apply First.Actual.map w))
      (compose (intermediate w) (compose (First.preserves w) (inverse (Combined.preserves w))))

  module Prefix {d e : Term n} (inner : Sequence d a) (outer : Sequence e d) where
    module First = Source.Prefix inner
    module Destination = At (before-atom inner u) v
    module Second = Destination.Prefix outer
    module Combined = Source.Prefix (append outer inner)

    intermediate : (w : Frame.Witness Source.source) →
      Destination.encode-witness (Map.apply First.Actual.map w) ≡ First.canonical w
    intermediate w i j left = Map.apply First.Actual.map w j left
    intermediate w i j right = Map.apply First.Actual.map w j right

    composition : (w : Frame.Witness Source.source) →
      Second.canonical (Map.apply First.Actual.map w) ≡ Combined.canonical w
    composition w = compose (Second.preserves (Map.apply First.Actual.map w))
      (compose (intermediate w) (compose (First.preserves w) (inverse (Combined.preserves w))))

  module Suffix {d e : Term n} (inner : Sequence c d) (outer : Sequence d e) where
    module First = Source.Suffix inner
    module Destination = At u (after-atom v inner)
    module Second = Destination.Suffix outer
    module Combined = Source.Suffix (append inner outer)

    intermediate : (w : Frame.Witness Source.source) →
      Destination.encode-witness (Map.apply First.Actual.map w) ≡ First.canonical w
    intermediate w i j left = Map.apply First.Actual.map w j left
    intermediate w i j right = Map.apply First.Actual.map w j right

    composition : (w : Frame.Witness Source.source) →
      Second.canonical (Map.apply First.Actual.map w) ≡ Combined.canonical w
    composition w = compose (Second.preserves (Map.apply First.Actual.map w))
      (compose (intermediate w) (compose (First.preserves w) (inverse (Combined.preserves w))))
