{-# OPTIONS --safe --cubical #-}

module Reservation where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (Nat; zero; suc; _<_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Cubical.Path using (_≡_)

refl : {A : Set} {x : A} → x ≡ x
refl {x = x} i = x

length : {A : Set} → List A → Nat
length [] = zero
length (_ ∷ xs) = suc (length xs)

record State : Set where
  constructor state
  field
    occupied : List Bool
    attempts : Nat
open State

-- These bounds describe admitted inputs, not native resource consumption.
record Admitted (s : State) : Set where
  constructor admitted
  field
    slots-bounded : (length (occupied s) < 1025) ≡ true
    counter-bounded : (attempts s < 256) ≡ true

data Domain : Set where
  allocated : Nat → Domain
  full : Nat → Nat → Domain

data Outcome : Set where
  returned : Domain → State → Outcome
  panic : Outcome

data FirstFree : List Bool → Nat → List Bool → Set where
  here : {xs : List Bool} → FirstFree (false ∷ xs) zero (true ∷ xs)
  skip : {xs ys : List Bool} {index : Nat} → FirstFree xs index ys →
    FirstFree (true ∷ xs) (suc index) (true ∷ ys)

data AllOccupied : List Bool → Set where
  empty : AllOccupied []
  cons : {xs : List Bool} → AllOccupied xs → AllOccupied (true ∷ xs)

data Search (before : List Bool) : Set where
  found : (index : Nat) (after : List Bool) → FirstFree before index after → Search before
  exhausted : AllOccupied before → Search before

search : (before : List Bool) → Search before
search [] = exhausted empty
search (false ∷ xs) = found zero (true ∷ xs) here
search (true ∷ xs) with search xs
... | found index after first = found (suc index) (true ∷ after) (skip first)
... | exhausted all = exhausted (cons all)

finish : (s : State) → Search (occupied s) → Outcome
finish s (found index after _) = returned (allocated index) (state after (suc (attempts s)))
finish s (exhausted _) =
  returned (full (length (occupied s)) (suc (attempts s)))
    (state (occupied s) (suc (attempts s)))

reserve-when : State → Bool → Outcome
reserve-when s true = finish s (search (occupied s))
reserve-when s false = panic

reserve : State → Outcome
reserve s = reserve-when s (attempts s < 255)

-- The contract states first-free selection and the exact update independently.
data Contract : State → Outcome → Set where
  allocation : {before after : List Bool} {attempt index : Nat} →
    (route : Bool) → FirstFree before index after → (attempt < 255) ≡ true →
    Contract (state before attempt) (returned (allocated index) (state after (suc attempt)))
  refusal : {before : List Bool} {attempt : Nat} →
    AllOccupied before → (attempt < 255) ≡ true →
    Contract (state before attempt)
      (returned (full (length before) (suc attempt)) (state before (suc attempt)))
  overflow : {s : State} → (attempts s < 255) ≡ false →
    (attempts s < 256) ≡ true → Contract s panic

finish-contract : (s : State) (run : Search (occupied s)) →
  (attempts s < 255) ≡ true → Contract s (finish s run)
finish-contract (state before attempt) (found index after first) bounded =
  allocation false first bounded
finish-contract (state before attempt) (exhausted all) bounded = refusal all bounded

record CheckedRun (input : State) : Set where
  constructor checked
  field
    admission : Admitted input
    outcome : Outcome
    execution : reserve input ≡ outcome
    witness : Contract input outcome

reserve-when-contract : (s : State) → Admitted s →
  (b : Bool) → (attempts s < 255) ≡ b → Contract s (reserve-when s b)
reserve-when-contract s valid true bounded = finish-contract s (search (occupied s)) bounded
reserve-when-contract s valid false overflowed = overflow overflowed (Admitted.counter-bounded valid)

reserve-contract : (s : State) → Admitted s → Contract s (reserve s)
reserve-contract s valid = reserve-when-contract s valid (attempts s < 255) refl

check-reserve : (s : State) → Admitted s → CheckedRun s
check-reserve s valid = checked valid (reserve s) refl (reserve-contract s valid)

-- A later call consumes the complete preceding return, including its state.
chain : Outcome → (Nat → State → Outcome) → Outcome
chain (returned (allocated index) s) next = next index s
chain (returned (full capacity attempt) s) next = returned (full capacity attempt) s
chain panic next = panic

first : State
first = state (true ∷ false ∷ true ∷ []) 254

filled : State
filled = state (true ∷ true ∷ true ∷ []) 255

allocation-run : CheckedRun first
allocation-run = checked (admitted refl refl)
  (returned (allocated 1) filled) refl (allocation false (skip here) refl)

refusal-run : CheckedRun (state (true ∷ true ∷ []) 7)
refusal-run = checked (admitted refl refl)
  (returned (full 2 8) (state (true ∷ true ∷ []) 8)) refl
  (refusal (cons (cons empty)) refl)

overflow-run : CheckedRun filled
overflow-run = checked (admitted refl refl) panic refl (overflow refl refl)

empty-run : CheckedRun (state [] 0)
empty-run = checked (admitted refl refl)
  (returned (full 0 1) (state [] 1)) refl (refusal empty refl)

second-overflows : chain (reserve first) (λ _ s → reserve s) ≡ panic
second-overflows = refl

refusal-short-circuits :
  chain (reserve (state (true ∷ true ∷ []) 7)) (λ _ s → reserve s) ≡
    returned (full 2 8) (state (true ∷ true ∷ []) 8)
refusal-short-circuits = refl

alternative-route : Contract first (returned (allocated 1) filled)
alternative-route = allocation true (skip here) refl
