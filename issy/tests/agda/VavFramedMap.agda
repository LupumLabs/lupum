{-# OPTIONS --safe --cubical #-}

module VavFramedMap where

open import Agda.Builtin.Cubical.Path using (_≡_)
open import Cubical.Transport using (refl; compose; inverse)
open import VavSquareCoherence using (Alignment; module Aligned)
import VavAlignedTransport as Transport

record Frame : Set₁ where
  field
    Carrier : Set
    first last : Carrier

  Witness : Set
  Witness = first ≡ last

record Map (source destination : Frame) : Set where
  field
    function : Frame.Carrier source → Frame.Carrier destination
    alignment : Alignment function (Frame.first source) (Frame.last source)
      (Frame.first destination) (Frame.last destination)

  apply : Frame.Witness source → Frame.Witness destination
  apply = Aligned.path alignment

identity : (frame : Frame) → Map frame frame
Map.function (identity frame) value = value
Map.alignment (identity frame) = Transport.identity-alignment _ _

then : {A B C : Frame} → Map A B → Map B C → Map A C
Map.function (then f g) value = Map.function g (Map.function f value)
Map.alignment (then f g) = Transport.compose-alignment (Map.alignment f) (Map.alignment g)

then-apply : {A B C : Frame} → (f : Map A B) → (g : Map B C) → (w : Frame.Witness A) →
  Map.apply g (Map.apply f w) ≡ Map.apply (then f g) w
then-apply f g w = Transport.Composition.coherent (Map.function f) (Map.function g) w
  (Map.alignment f) (Map.alignment g)

-- The endpoint triangles are evidence, even when the underlying maps agree.
record Compatible {A B : Frame} (f g : Map A B)
  (homotopy : (x : Frame.Carrier A) → Map.function f x ≡ Map.function g x) : Set where
  field
    first : Alignment.first (Map.alignment f) ≡
      compose (homotopy (Frame.first A)) (Alignment.first (Map.alignment g))
    last : Alignment.last (Map.alignment f) ≡
      compose (homotopy (Frame.last A)) (Alignment.last (Map.alignment g))

  private
    endpoint : Alignment (λ x → x) (Map.function g (Frame.first A)) (Map.function g (Frame.last A))
      (Frame.first B) (Frame.last B)
    Alignment.first endpoint = Alignment.first (Map.alignment g)
    Alignment.last endpoint = Alignment.last (Map.alignment g)

    bridge = Transport.homotopy-alignment (Map.function f) (Map.function g) homotopy (Frame.first A) (Frame.last A)

    alignment-path : Map.alignment f ≡ Transport.compose-alignment bridge endpoint
    Alignment.first (alignment-path i) = first i
    Alignment.last (alignment-path i) = last i

  witness : (w : Frame.Witness A) → Map.apply f w ≡ Map.apply g w
  witness w = compose (λ i → Aligned.path (alignment-path i) w)
    (compose (inverse (Transport.Composition.coherent (Map.function f) (λ x → x) w bridge endpoint))
      (λ i → Aligned.path endpoint (Transport.homotopy-path (Map.function f) (Map.function g) homotopy w i)))

  preserves : {w : Frame.Witness A} {chosen : Frame.Witness B} →
    Map.apply f w ≡ chosen → Map.apply g w ≡ chosen
  preserves {w} chosen = compose (inverse (witness w)) chosen
