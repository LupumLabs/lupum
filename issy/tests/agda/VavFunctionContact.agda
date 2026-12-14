{-# OPTIONS --safe --cubical #-}

module VavFunctionContact where

open import Agda.Primitive using (Level)
open import Agda.Primitive.Cubical using (primINeg)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Vav.Target using (Term; eval)
open import Vav.Function using (Function; curry)
open import Vav.Encoding using (Encodes; erase; erase-encodes; numbered-function)
open import Vav.Scope using (ofScoped; erase-scoped; ofScoped-erase; encodes-unique)
open import Cubical.Contract using
  (along; to-target; to-numbered; target-roundtrip; along-independent)
import Cubical.Transport as Transport
import VavGenerated as Generated
import VavSelectedSpec as Selected

private
  arity : {n : Nat} → Term n → Nat
  arity {n} term = n

-- Replay checks the emitted binders, including the nullary case.
wrapper-path : Generated.implementation ≡ curry (eval Generated.term)
wrapper-path i = Generated.implementation

from-numbered : {ℓ : Level} → (Contract : Function (arity Generated.term) → Set ℓ) →
  Contract (numbered-function (erase Generated.term)) → Contract Generated.implementation
from-numbered Contract witness =
  along Contract (λ i → wrapper-path (primINeg i))
    (to-target Contract (erase-encodes Generated.term) witness)

from-wrapper : {ℓ : Level} → (Contract : Function (arity Generated.term) → Set ℓ) →
  Contract Generated.implementation → Contract (numbered-function (erase Generated.term))
from-wrapper Contract witness =
  to-numbered Contract (erase-encodes Generated.term) (along Contract wrapper-path witness)

numbered-contract : Selected.Contract (numbered-function (erase Generated.term))
numbered-contract = from-wrapper Selected.Contract Generated.obligation

wrapper-contract : Selected.Contract Generated.implementation
wrapper-contract = from-numbered Selected.Contract numbered-contract

-- Each replay keeps the actual named proof through both representation steps.
wrapper-roundtrip : wrapper-contract ≡ Generated.obligation
wrapper-roundtrip = Transport.compose
  (λ i → along Selected.Contract (λ j → wrapper-path (primINeg j))
    (target-roundtrip Selected.Contract (erase-encodes Generated.term)
      (along Selected.Contract wrapper-path Generated.obligation) i))
  (Transport.along-inverse-left Selected.Contract wrapper-path Generated.obligation)

wrapper-path-independent : (path : Generated.implementation ≡ curry (eval Generated.term)) →
  along Selected.Contract path Generated.obligation ≡
    along Selected.Contract wrapper-path Generated.obligation
wrapper-path-independent path =
  along-independent Selected.Contract path wrapper-path Generated.obligation

syntax-roundtrip : ofScoped (erase Generated.term) (erase-scoped Generated.term) ≡ Generated.term
syntax-roundtrip = ofScoped-erase Generated.term

syntax-unique : (candidate : Term (arity Generated.term)) →
  Encodes (erase Generated.term) candidate → candidate ≡ Generated.term
syntax-unique candidate encoding = encodes-unique encoding (erase-encodes Generated.term)
