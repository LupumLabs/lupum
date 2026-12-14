{-# OPTIONS --safe --cubical #-}
module ProductTwistedCoherence where

open import VavSquareCoherence using (Coherence)
open import VavObservedWitness using (module Counted; counted-actions; twisted; counted-alignments; plain-coherent)

bad : Coherence Counted.target counted-actions twisted counted-alignments
bad = plain-coherent
