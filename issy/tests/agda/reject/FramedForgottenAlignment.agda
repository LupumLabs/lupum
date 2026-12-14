{-# OPTIONS --safe --cubical #-}
module FramedForgottenAlignment where
open import Cubical.Transport using (refl; inverse)
open import VavFramedMap
open import VavFramedCounterexample
import VavAlignedTransport as Transport

-- Pointwise identity does not discharge the endpoint triangles.
bad : Compatible winding (identity circle) same-map
Compatible.first bad = inverse (Transport.compose-left-unit refl)
Compatible.last bad = inverse (Transport.compose-left-unit refl)
