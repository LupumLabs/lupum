{-# OPTIONS --safe --cubical #-}

module Cubical.Contract where

open import Agda.Primitive using (Level)
open import Agda.Primitive.Cubical using (primINeg)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Vav.Target using (Term; eval)
open import Vav.Function using (Function; curry; paths-equal)
open import Vav.Encoding using (Numbered; Encodes; numbered-function; function-corresponds)
import Cubical.Transport as Transport

along : {ℓ : Level} {n : Nat} → (Contract : Function n → Set ℓ) →
  {left right : Function n} → left ≡ right → Contract left → Contract right
along Contract path witness = Transport.along Contract path witness

along-independent : {ℓ : Level} {n : Nat} → (Contract : Function n → Set ℓ) →
  {left right : Function n} → (first second : left ≡ right) → (witness : Contract left) →
  along Contract first witness ≡ along Contract second witness
along-independent Contract first second witness =
  Transport.along-cong Contract (paths-equal first second) witness

along-loop : {ℓ : Level} {n : Nat} → (Contract : Function n → Set ℓ) →
  {function : Function n} → (path : function ≡ function) → (witness : Contract function) →
  along Contract path witness ≡ witness
along-loop Contract path witness = Transport.compose
  (along-independent Contract path Transport.refl witness)
  (Transport.along-refl Contract witness)

to-target : {ℓ : Level} {n : Nat} → (Contract : Function n → Set ℓ) →
  {numbered : Numbered} {term : Term n} → Encodes numbered term →
  Contract (numbered-function {n} numbered) → Contract (curry (eval term))
to-target Contract encoding = along Contract (function-corresponds encoding)

to-numbered : {ℓ : Level} {n : Nat} → (Contract : Function n → Set ℓ) →
  {numbered : Numbered} {term : Term n} → Encodes numbered term →
  Contract (curry (eval term)) → Contract (numbered-function {n} numbered)
to-numbered Contract encoding = along Contract (λ i → function-corresponds encoding (primINeg i))

numbered-roundtrip : {ℓ : Level} {n : Nat} → (Contract : Function n → Set ℓ) →
  {numbered : Numbered} {term : Term n} → (encoding : Encodes numbered term) →
  (witness : Contract (numbered-function {n} numbered)) →
  to-numbered Contract encoding (to-target Contract encoding witness) ≡ witness
numbered-roundtrip Contract encoding =
  Transport.along-inverse-left Contract (function-corresponds encoding)

target-roundtrip : {ℓ : Level} {n : Nat} → (Contract : Function n → Set ℓ) →
  {numbered : Numbered} {term : Term n} → (encoding : Encodes numbered term) →
  (witness : Contract (curry (eval term))) →
  to-target Contract encoding (to-numbered Contract encoding witness) ≡ witness
target-roundtrip Contract encoding =
  Transport.along-inverse-right Contract (function-corresponds encoding)
