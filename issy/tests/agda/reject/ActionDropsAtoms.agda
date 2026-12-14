{-# OPTIONS --safe --cubical #-}

module ActionDropsAtoms where

open import Agda.Builtin.Nat using (zero)
open import Cubical.Transport using (refl)
open import VavComparisonTarget using (counting)
open import VavComparisonAction

bad : Actions counting
Actions.substitution bad = Actions.substitution counting-actions
Actions.prefix bad = Actions.prefix counting-actions
Actions.suffix bad = Actions.suffix counting-actions
VerticalMap.map (Lift.action (Actions.context bad c)) _ = zero
VerticalMap.on-unit (Lift.action (Actions.context bad c)) = refl
VerticalMap.on-paste (Lift.action (Actions.context bad c)) u v = refl
Lift.on-atom (Actions.context bad c) atom = refl
