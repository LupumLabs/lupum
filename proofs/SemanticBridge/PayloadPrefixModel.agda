{-# OPTIONS --safe --cubical #-}

module PayloadPrefixModel where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Payload using (length; Region; Operands; Seal; Error; Outcome; _and_; _or_)
import Payload as P

-- An invalid name is checked only after its own charge has succeeded.
data Summary (A : Set) : Set where
  complete : Nat → A → Summary A
  rejected : Nat → Summary A
  invalid : (preceding name : Nat) → Summary A

stamp : {A : Set} → Nat → Summary A → Summary A
stamp cost (complete rest value) = complete (cost + rest) value
stamp cost (rejected rest) = rejected (cost + rest)
stamp cost (invalid preceding name) = invalid (cost + preceding) name

bind : {A B : Set} → Summary A → (A → Summary B) → Summary B
bind (complete cost value) next = stamp cost (next value)
bind (rejected cost) next = rejected cost
bind (invalid preceding name) next = invalid preceding name

map : {A B : Set} → (A → B) → Summary A → Summary B
map f (complete cost value) = complete cost (f value)
map f (rejected cost) = rejected cost
map f (invalid preceding name) = invalid preceding name

data Result (A : Set) : Set where
  value : A → Nat → Result A
  failure : Error → Nat → Result A

resume : {A B : Set} → Result A → (A → Nat → Result B) → Result B
resume (value result rest) next = next result rest
resume (failure error rest) next = failure error rest

mapResult : {A B : Set} → (A → B) → Result A → Result B
mapResult f (value result rest) = value (f result) rest
mapResult f (failure error rest) = failure error rest

pay : Nat → Nat → Maybe Nat
pay zero budget = just budget
pay (suc cost) zero = nothing
pay (suc cost) (suc budget) = pay cost budget

paid : {A : Set} → (Nat → Result A) → Maybe Nat → Result A
paid finish nothing = failure P.work-budget 0
paid finish (just rest) = finish rest

dispatch : {A : Set} → Summary A → Nat → Result A
dispatch (complete cost result) budget = paid (value result) (pay cost budget)
dispatch (rejected cost) budget = paid (failure P.not-admitted) (pay cost budget)
dispatch (invalid preceding name) budget = paid (failure (P.name name)) (pay (suc preceding) budget)

clauseSummary : List Bool → List Nat → Summary Bool
clauseSummary world [] = complete 0 true
clauseSummary world (atom ∷ rest) with P.lookup world atom
... | nothing = invalid 0 atom
... | just (bit , _) = stamp 1 (map (λ value → bit and value) (clauseSummary world rest))

regionSummary : List Bool → Region → Summary Bool
regionSummary world [] = complete 0 false
regionSummary world (atoms ∷ rest) = stamp 1 (bind (clauseSummary world atoms)
  (λ head → map (λ tail → head or tail) (regionSummary world rest)))

chooseSummary : List Bool → Bool → Bool → Bool → Summary Seal
chooseSummary [] l e i = complete 0 P.empty-seal
chooseSummary (_ ∷ _) true e i = complete 0 P.lower-seal
chooseSummary (_ ∷ _) false true true = complete 0 P.upper-input-seal
chooseSummary (_ ∷ _) false false i = rejected 0
chooseSummary (_ ∷ _) false true false = rejected 0

packSummary : Operands → Summary Seal
packSummary subject = stamp 1 (bind (regionSummary world (Operands.lower subject)) λ l →
  bind (regionSummary world (Operands.extension subject)) λ e →
    bind (regionSummary world (Operands.input subject)) λ i →
      stamp 1 (chooseSummary (Operands.bits subject) l e i))
  where world = Operands.world subject

outcome : Operands → Result Seal → Outcome
outcome subject (value tag rest) = P.returned (P.record-value subject tag) rest
outcome subject (failure error rest) = P.refused error rest

normalForm : Operands → Nat → Outcome
normalForm subject budget = outcome subject (dispatch (packSummary subject) budget)

-- Clear records complete syntactic work; blocked records charges preceding the bad name.
data Prefix : Set where
  clear : Nat → Prefix
  blocked : (preceding name : Nat) → Prefix

advance : Nat → Prefix → Prefix
advance cost (clear rest) = clear (cost + rest)
advance cost (blocked preceding name) = blocked (cost + preceding) name

join : Prefix → Prefix → Prefix
join (clear cost) next = advance cost next
join (blocked preceding name) next = blocked preceding name

shape : {A : Set} → Summary A → Prefix
shape (complete cost _) = clear cost
shape (rejected cost) = clear cost
shape (invalid preceding name) = blocked preceding name

data Event : Set where
  tick : Event
  test : Nat → Event

infixr 5 _++_
_++_ : {A : Set} → List A → List A → List A
[] ++ right = right
(head ∷ tail) ++ right = head ∷ (tail ++ right)

inside : Nat → Nat → Bool
inside zero name = false
inside (suc size) zero = true
inside (suc size) (suc name) = inside size name

check : Bool → Nat → Prefix → Prefix
check false name tail = blocked 0 name
check true name tail = advance 1 tail

scan : Nat → List Event → Prefix
scan size [] = clear 0
scan size (tick ∷ tail) = advance 1 (scan size tail)
scan size (test name ∷ tail) = check (inside size name) name (scan size tail)

clauseEvents : List Nat → List Event
clauseEvents [] = []
clauseEvents (atom ∷ atoms) = test atom ∷ clauseEvents atoms

regionEvents : Region → List Event
regionEvents [] = []
regionEvents (atoms ∷ rest) = tick ∷ (clauseEvents atoms ++ regionEvents rest)

events : Operands → List Event
events subject = tick ∷ (regionEvents (Operands.lower subject) ++
  (regionEvents (Operands.extension subject) ++ (regionEvents (Operands.input subject) ++ (tick ∷ []))))

firstBad : Operands → Prefix
firstBad subject = scan (length (Operands.world subject)) (events subject)

Names : Nat → List Event → Set
Names size [] = ⊤
Names size (tick ∷ tail) = Names size tail
Names size (test name ∷ tail) = Σ (inside size name ≡ true) (λ _ → Names size tail)

FirstInvalid : Nat → List Event → Nat → Nat → Set
FirstInvalid size [] preceding name = P.Empty
FirstInvalid size (tick ∷ tail) zero name = P.Empty
FirstInvalid size (tick ∷ tail) (suc preceding) name = FirstInvalid size tail preceding name
FirstInvalid size (test head ∷ tail) zero name = Σ (head ≡ name) (λ _ → inside size head ≡ false)
FirstInvalid size (test head ∷ tail) (suc preceding) name =
  Σ (inside size head ≡ true) (λ _ → FirstInvalid size tail preceding name)

ScanFacts : Nat → List Event → Prefix → Set
ScanFacts size events (clear cost) = Σ (length events ≡ cost) (λ _ → Names size events)
ScanFacts size events (blocked preceding name) = FirstInvalid size events preceding name
