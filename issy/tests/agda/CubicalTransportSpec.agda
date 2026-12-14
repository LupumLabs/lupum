{-# OPTIONS --safe --cubical #-}

module CubicalTransportSpec where

open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Vav.Boolean using (Bool; true; false)
open import Vav.Function using (Function; curry)
open import Vav.Target using (eval)
open import Vav.Encoding using (numbered-function)
open import Cubical.Transport using
  (refl; inverse; compose; along; along-refl; along-compose;
   along-inverse-left; along-inverse-right; along-reindex; along-map)
open import Cubical.Contract using
  (to-target; to-numbered; numbered-roundtrip; target-roundtrip; along-independent; along-loop)
open import VavBoolSpec using (Meet; meet; meet-contract)
open import VavFunctionSpec using (numbered-meet; target-meet; encoding; swapped; swapped-path)

Tagged : Function 2 → Set
Tagged function = Σ Bool (λ _ → Meet function)

original : Tagged meet
original = true , meet-contract

tagged-target : Tagged (curry (eval target-meet))
tagged-target = to-target Tagged encoding original

tagged-numbered : Tagged (numbered-function {2} numbered-meet)
tagged-numbered = to-numbered Tagged encoding tagged-target

recover-numbered : tagged-numbered ≡ original
recover-numbered = numbered-roundtrip Tagged encoding original

recover-target : to-target Tagged encoding tagged-numbered ≡ tagged-target
recover-target = target-roundtrip Tagged encoding tagged-target

recover-tag : fst tagged-numbered ≡ true
recover-tag i = fst (recover-numbered i)

identity-witness : along Tagged refl original ≡ original
identity-witness = along-refl Tagged original

swapped-witness : Tagged swapped
swapped-witness = along Tagged swapped-path original

recover-swapped : along Tagged (inverse swapped-path) swapped-witness ≡ original
recover-swapped = along-inverse-left Tagged swapped-path original

recover-swapped-target :
  along Tagged swapped-path (along Tagged (inverse swapped-path) swapped-witness) ≡ swapped-witness
recover-swapped-target = along-inverse-right Tagged swapped-path swapped-witness

composed-witness :
  along Tagged (compose swapped-path (inverse swapped-path)) original ≡
    along Tagged (inverse swapped-path) swapped-witness
composed-witness = along-compose Tagged swapped-path (inverse swapped-path) original

route-independent : along Tagged swapped-path original ≡
  along Tagged (compose refl swapped-path) original
route-independent = along-independent Tagged swapped-path (compose refl swapped-path) original

loop-witness : along Tagged (compose swapped-path (inverse swapped-path)) original ≡ original
loop-witness = along-loop Tagged (compose swapped-path (inverse swapped-path)) original

forget-tag : snd swapped-witness ≡ along Meet swapped-path (snd original)
forget-tag = along-map Tagged Meet (λ _ → snd) swapped-path original

swapped-model : Function 2 → Function 2
swapped-model function x y = function y x

reindexed-witness :
  along (λ function → Tagged (swapped-model function)) swapped-path swapped-witness ≡
    along Tagged (λ i → swapped-model (swapped-path i)) swapped-witness
reindexed-witness = along-reindex swapped-model Tagged swapped-path swapped-witness

-- The retained carrier and its value make this a Set₁-valued contract.
Packed : Function 2 → Set₁
Packed function = Σ Set (λ Carrier → Σ Carrier (λ _ → Meet function))

packed : Packed meet
packed = Bool , false , meet-contract

recover-packed : to-numbered Packed encoding (to-target Packed encoding packed) ≡ packed
recover-packed = numbered-roundtrip Packed encoding packed
