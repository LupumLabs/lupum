{-# OPTIONS --safe --cubical #-}

module Vav.Scope where

open import Agda.Primitive.Cubical using (i0; i1; primTransp; primHComp)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Vav.Target using (Fin; fzero; fsuc; Term; lit; param; branch)
open import Vav.Encoding using
  (Numbered; literal; parameter; conditional; index; erase; Encodes;
   literal-code; parameter-code; conditional-code; erase-encodes)

private
  data Empty : Set where

Below : Nat → Nat → Set
Below position zero = Empty
Below zero (suc arity) = ⊤
Below (suc position) (suc arity) = Below position arity

Scoped : Nat → Numbered → Set
Scoped arity (literal value) = ⊤
Scoped arity (parameter position) = Below position arity
Scoped arity (conditional condition yes no) =
  Σ (Scoped arity condition) (λ _ → Σ (Scoped arity yes) (λ _ → Scoped arity no))

private
  slot : (position arity : Nat) → Below position arity → Fin arity
  slot position zero ()
  slot zero (suc arity) bound = fzero
  slot (suc position) (suc arity) bound = fsuc (slot position arity bound)

  slot-index : (position arity : Nat) (bound : Below position arity) →
    index (slot position arity bound) ≡ position
  slot-index position zero ()
  slot-index zero (suc arity) bound i = zero
  slot-index (suc position) (suc arity) bound i = suc (slot-index position arity bound i)

  index-bound : {arity : Nat} → (position : Fin arity) → Below (index position) arity
  index-bound fzero = tt
  index-bound (fsuc position) = index-bound position

  slot-roundtrip : {arity : Nat} → (position : Fin arity) →
    slot (index position) arity (index-bound position) ≡ position
  slot-roundtrip fzero i = fzero
  slot-roundtrip (fsuc position) i = fsuc (slot-roundtrip position i)

  slot-independent : (position arity : Nat) (first second : Below position arity) →
    slot position arity first ≡ slot position arity second
  slot-independent position zero ()
  slot-independent zero (suc arity) first second i = fzero
  slot-independent (suc position) (suc arity) first second i =
    fsuc (slot-independent position arity first second i)

ofScoped : {arity : Nat} → (numbered : Numbered) → Scoped arity numbered → Term arity
ofScoped (literal value) scope = lit value
ofScoped {arity} (parameter position) scope = param (slot position arity scope)
ofScoped (conditional condition yes no) scope =
  branch (ofScoped condition (fst scope))
    (ofScoped yes (fst (snd scope))) (ofScoped no (snd (snd scope)))

ofScoped-independent : {arity : Nat} → (numbered : Numbered) →
  (first second : Scoped arity numbered) → ofScoped numbered first ≡ ofScoped numbered second
ofScoped-independent (literal value) first second i = lit value
ofScoped-independent {arity} (parameter position) first second i =
  param (slot-independent position arity first second i)
ofScoped-independent (conditional condition yes no) first second i =
  branch (ofScoped-independent condition (fst first) (fst second) i)
    (ofScoped-independent yes (fst (snd first)) (fst (snd second)) i)
    (ofScoped-independent no (snd (snd first)) (snd (snd second)) i)

ofScoped-encodes : {arity : Nat} → (numbered : Numbered) → (scope : Scoped arity numbered) →
  Encodes numbered (ofScoped numbered scope)
ofScoped-encodes (literal value) scope = literal-code
ofScoped-encodes {arity} (parameter position) scope =
  primTransp (λ i → Encodes (parameter (slot-index position arity scope i))
    (param (slot position arity scope))) i0 parameter-code
ofScoped-encodes (conditional condition yes no) scope =
  conditional-code (ofScoped-encodes condition (fst scope))
    (ofScoped-encodes yes (fst (snd scope))) (ofScoped-encodes no (snd (snd scope)))

encodes-scoped : {arity : Nat} {numbered : Numbered} {term : Term arity} →
  Encodes numbered term → Scoped arity numbered
encodes-scoped literal-code = tt
encodes-scoped (parameter-code {position}) = index-bound position
encodes-scoped (conditional-code condition yes no) =
  encodes-scoped condition , encodes-scoped yes , encodes-scoped no

encodes-canonical : {arity : Nat} {numbered : Numbered} {term : Term arity} →
  (encoding : Encodes numbered term) → ofScoped numbered (encodes-scoped encoding) ≡ term
encodes-canonical (literal-code {value}) i = lit value
encodes-canonical (parameter-code {position}) i = param (slot-roundtrip position i)
encodes-canonical (conditional-code condition yes no) i =
  branch (encodes-canonical condition i) (encodes-canonical yes i) (encodes-canonical no i)

encodes-unique : {arity : Nat} {numbered : Numbered} {left right : Term arity} →
  Encodes numbered left → Encodes numbered right → left ≡ right
encodes-unique {numbered = numbered} first second i =
  primHComp (λ j → λ { (i = i0) → encodes-canonical first j
                     ; (i = i1) → encodes-canonical second j })
    (ofScoped-independent numbered (encodes-scoped first) (encodes-scoped second) i)

erase-ofScoped : {arity : Nat} → (numbered : Numbered) → (scope : Scoped arity numbered) →
  erase (ofScoped numbered scope) ≡ numbered
erase-ofScoped (literal value) scope i = literal value
erase-ofScoped {arity} (parameter position) scope i =
  parameter (slot-index position arity scope i)
erase-ofScoped (conditional condition yes no) scope i =
  conditional (erase-ofScoped condition (fst scope) i)
    (erase-ofScoped yes (fst (snd scope)) i) (erase-ofScoped no (snd (snd scope)) i)

erase-scoped : {arity : Nat} → (term : Term arity) → Scoped arity (erase term)
erase-scoped term = encodes-scoped (erase-encodes term)

ofScoped-erase : {arity : Nat} → (term : Term arity) →
  ofScoped (erase term) (erase-scoped term) ≡ term
ofScoped-erase term = encodes-canonical (erase-encodes term)
