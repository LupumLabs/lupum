{-# OPTIONS --safe --cubical #-}

module Vav.Encoding where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Sigma using (fst; snd)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Vav.Boolean using (Bool; false; choose)
open import Vav.Target using (Fin; fzero; fsuc; Env; lookup; Term; lit; param; branch; eval)
open import Vav.Function using (Function; curry; curry-cong)

-- This mathematical carrier mirrors Lean's target after projecting usize.val.
data Numbered : Set where
  literal : Bool → Numbered
  parameter : Nat → Numbered
  conditional : Numbered → Numbered → Numbered → Numbered

meaning : Numbered → (Nat → Bool) → Bool
meaning (literal value) inputs = value
meaning (parameter index) inputs = inputs index
meaning (conditional condition yes no) inputs =
  choose (meaning condition inputs) (meaning yes inputs) (meaning no inputs)

index : {n : Nat} → Fin n → Nat
index fzero = zero
index (fsuc slot) = suc (index slot)

data Encodes {n : Nat} : Numbered → Term n → Set where
  literal-code : {value : Bool} → Encodes (literal value) (lit value)
  parameter-code : {slot : Fin n} → Encodes (parameter (index slot)) (param slot)
  conditional-code : {c y z : Numbered} {c′ y′ z′ : Term n} →
    Encodes c c′ → Encodes y y′ → Encodes z z′ →
    Encodes (conditional c y z) (branch c′ y′ z′)

InputsAgree : {n : Nat} → (Nat → Bool) → Env n → Set
InputsAgree {n} numbered inputs = (slot : Fin n) → numbered (index slot) ≡ lookup slot inputs

meaning-corresponds : {n : Nat} {numbered : Numbered} {term : Term n}
  {numbered-inputs : Nat → Bool} {inputs : Env n} →
  Encodes numbered term → InputsAgree numbered-inputs inputs →
  meaning numbered numbered-inputs ≡ eval term inputs
meaning-corresponds (literal-code {value}) agree i = value
meaning-corresponds (parameter-code {slot}) agree = agree slot
meaning-corresponds {numbered-inputs = numbered-inputs}
  (conditional-code condition yes no) agree i =
  choose (meaning-corresponds {numbered-inputs = numbered-inputs} condition agree i)
         (meaning-corresponds {numbered-inputs = numbered-inputs} yes agree i)
         (meaning-corresponds {numbered-inputs = numbered-inputs} no agree i)

erase : {n : Nat} → Term n → Numbered
erase (lit value) = literal value
erase (param slot) = parameter (index slot)
erase (branch condition yes no) = conditional (erase condition) (erase yes) (erase no)

-- Witnesses concern these values, not the Rust printer that may have emitted them.
erase-encodes : {n : Nat} → (term : Term n) → Encodes (erase term) term
erase-encodes (lit value) = literal-code
erase-encodes (param slot) = parameter-code
erase-encodes (branch condition yes no) =
  conditional-code (erase-encodes condition) (erase-encodes yes) (erase-encodes no)

-- Encoded terms cannot observe the extension outside the finite environment.
numbered-inputs : {n : Nat} → Env n → Nat → Bool
numbered-inputs {zero} inputs position = false
numbered-inputs {suc n} inputs zero = fst inputs
numbered-inputs {suc n} inputs (suc position) = numbered-inputs {n} (snd inputs) position

numbered-agrees : {n : Nat} → (inputs : Env n) → InputsAgree (numbered-inputs inputs) inputs
numbered-agrees inputs fzero i = fst inputs
numbered-agrees inputs (fsuc slot) = numbered-agrees (snd inputs) slot

numbered-function : {n : Nat} → Numbered → Function n
numbered-function {n} numbered = curry {n} (λ inputs → meaning numbered (numbered-inputs inputs))

function-corresponds : {n : Nat} {numbered : Numbered} {term : Term n} →
  Encodes numbered term → numbered-function {n} numbered ≡ curry (eval term)
function-corresponds encoding =
  curry-cong (λ inputs → meaning-corresponds encoding (numbered-agrees inputs))
