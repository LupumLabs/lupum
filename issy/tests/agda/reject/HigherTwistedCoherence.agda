{-# OPTIONS --safe --cubical #-}
module HigherTwistedCoherence where

open import VavSquareCoherence using (Coherence)
open import VavHigherWitness using (target; actions; twisted; alignments; plain-coherent)

bad : Coherence target actions twisted alignments
bad = plain-coherent
