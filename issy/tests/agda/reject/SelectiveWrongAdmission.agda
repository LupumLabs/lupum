{-# OPTIONS --safe --cubical #-}
module SelectiveWrongAdmission where

open import Cubical.Transport using (refl)
open import Vav.Target using (Term; lit)
open import Vav.Boolean using (true)
open import VavComparisonTarget using (AtomicSquare)
open import VavSelectiveSquare using (module MixedKinds; module Combined; choose)
import VavHigherWitness as Higher

private
  term : Term 0
  term = lit true
  module Mixed = MixedKinds term

bad : AtomicSquare Combined.target Mixed.first Mixed.second
bad = choose Higher.winding Mixed.first Mixed.second refl
