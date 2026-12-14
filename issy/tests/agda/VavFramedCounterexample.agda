{-# OPTIONS --safe --cubical #-}

module VavFramedCounterexample where

open import Agda.Builtin.Cubical.Path using (_≡_)
open import Cubical.Transport using (refl; compose; inverse)
open import VavRewriteSpec using (Empty)
open import VavSquareCoherence using (Alignment)
open import VavFramedMap
open import VavWitnessCircle using (Circle; base; turn; turn-distinct)
import VavAlignedTransport as Transport

circle : Frame
Frame.Carrier circle = Circle
Frame.first circle = base
Frame.last circle = base

-- Identical carrier maps can carry incompatible endpoint evidence.
winding : Map circle circle
Map.function winding x = x
Alignment.first (Map.alignment winding) = refl
Alignment.last (Map.alignment winding) = turn

same-map : (x : Circle) → Map.function winding x ≡ Map.function (identity circle) x
same-map x = refl

no-compatible : Compatible winding (identity circle) same-map → Empty
no-compatible supplied = turn-distinct
  (compose (Compatible.last supplied) (Transport.compose-left-unit refl))

winding-reflexivity : Map.apply winding refl ≡ turn
winding-reflexivity = compose (Transport.compose-left-unit (compose refl turn))
  (Transport.compose-left-unit turn)

no-witness-agreement : Map.apply winding refl ≡ Map.apply (identity circle) refl → Empty
no-witness-agreement equal = turn-distinct
  (compose (inverse winding-reflexivity) (compose equal (Transport.identity-path refl)))
