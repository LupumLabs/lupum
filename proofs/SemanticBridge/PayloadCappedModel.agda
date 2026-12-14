{-# OPTIONS --safe --cubical #-}

module PayloadCappedModel where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (nothing; just)
open import Agda.Builtin.Sigma using (_,_)
open import Payload using (Operands; Region; Seal; Outcome; _and_; _or_; length)
import Payload as P
import PayloadPrefixModel as Exact
import CappedWork as Work

data Summary (maximum : Nat) (A : Set) : Set where
  complete : Work.Count maximum → A → Summary maximum A
  rejected : Work.Count maximum → Summary maximum A
  invalid : (preceding : Work.Count maximum) → (name : Nat) → Summary maximum A

zero : {maximum : Nat} → Work.Count maximum
zero {maximum} = Work.cap maximum 0

one : {maximum : Nat} → Work.Count maximum
one = Work.increment zero

stamp : {maximum : Nat} {A : Set} → Work.Count maximum → Summary maximum A → Summary maximum A
stamp cost (complete rest value) = complete (Work.add cost rest) value
stamp cost (rejected rest) = rejected (Work.add cost rest)
stamp cost (invalid preceding name) = invalid (Work.add cost preceding) name

bind : {maximum : Nat} {A B : Set} → Summary maximum A → (A → Summary maximum B) → Summary maximum B
bind (complete cost value) next = stamp cost (next value)
bind (rejected cost) next = rejected cost
bind (invalid preceding name) next = invalid preceding name

map : {maximum : Nat} {A B : Set} → (A → B) → Summary maximum A → Summary maximum B
map f (complete cost value) = complete cost (f value)
map f (rejected cost) = rejected cost
map f (invalid preceding name) = invalid preceding name

abstractSummary : (maximum : Nat) → {A : Set} → Exact.Summary A → Summary maximum A
abstractSummary maximum (Exact.complete cost value) = complete (Work.cap maximum cost) value
abstractSummary maximum (Exact.rejected cost) = rejected (Work.cap maximum cost)
abstractSummary maximum (Exact.invalid preceding name) = invalid (Work.cap maximum preceding) name

dispatch : {maximum : Nat} {A : Set} → Summary maximum A → Work.Bounded maximum → Exact.Result A
dispatch (complete cost value) budget = Exact.paid (Exact.value value) (Work.remaining (Work.pay cost budget))
dispatch (rejected cost) budget = Exact.paid (Exact.failure P.not-admitted) (Work.remaining (Work.pay cost budget))
dispatch (invalid preceding name) budget =
  Exact.paid (Exact.failure (P.name name)) (Work.remaining (Work.pay (Work.increment preceding) budget))

clauseSummary : (maximum : Nat) → List Bool → List Nat → Summary maximum Bool
clauseSummary maximum world [] = complete zero true
clauseSummary maximum world (atom ∷ rest) with P.lookup world atom
... | nothing = invalid zero atom
... | just (bit , _) = stamp one (map (λ value → bit and value) (clauseSummary maximum world rest))

regionSummary : (maximum : Nat) → List Bool → Region → Summary maximum Bool
regionSummary maximum world [] = complete zero false
regionSummary maximum world (atoms ∷ rest) = stamp one (bind (clauseSummary maximum world atoms)
  (λ head → map (λ tail → head or tail) (regionSummary maximum world rest)))

chooseSummary : (maximum : Nat) → List Bool → Bool → Bool → Bool → Summary maximum Seal
chooseSummary maximum [] l e i = complete zero P.empty-seal
chooseSummary maximum (_ ∷ _) true e i = complete zero P.lower-seal
chooseSummary maximum (_ ∷ _) false true true = complete zero P.upper-input-seal
chooseSummary maximum (_ ∷ _) false false i = rejected zero
chooseSummary maximum (_ ∷ _) false true false = rejected zero

packSummary : (maximum : Nat) → Operands → Summary maximum Seal
packSummary maximum subject = stamp one (bind (regionSummary maximum world (Operands.lower subject)) λ l →
  bind (regionSummary maximum world (Operands.extension subject)) λ e →
    bind (regionSummary maximum world (Operands.input subject)) λ i →
      stamp one (chooseSummary maximum (Operands.bits subject) l e i))
  where world = Operands.world subject

normalForm : (maximum : Nat) → Operands → Work.Bounded maximum → Outcome
normalForm maximum subject budget = Exact.outcome subject (dispatch (packSummary maximum subject) budget)

data Prefix (maximum : Nat) : Set where
  clear : Work.Count maximum → Prefix maximum
  blocked : (preceding : Work.Count maximum) → (name : Nat) → Prefix maximum

abstractPrefix : (maximum : Nat) → Exact.Prefix → Prefix maximum
abstractPrefix maximum (Exact.clear cost) = clear (Work.cap maximum cost)
abstractPrefix maximum (Exact.blocked preceding name) = blocked (Work.cap maximum preceding) name

advance : {maximum : Nat} → Work.Count maximum → Prefix maximum → Prefix maximum
advance cost (clear rest) = clear (Work.add cost rest)
advance cost (blocked preceding name) = blocked (Work.add cost preceding) name

join : {maximum : Nat} → Prefix maximum → Prefix maximum → Prefix maximum
join (clear cost) next = advance cost next
join (blocked preceding name) next = blocked preceding name

shape : {maximum : Nat} {A : Set} → Summary maximum A → Prefix maximum
shape (complete cost _) = clear cost
shape (rejected cost) = clear cost
shape (invalid preceding name) = blocked preceding name

check : {maximum : Nat} → Bool → Nat → Prefix maximum → Prefix maximum
check false name tail = blocked zero name
check true name tail = advance one tail

scan : (maximum size : Nat) → List Exact.Event → Prefix maximum
scan maximum size [] = clear zero
scan maximum size (Exact.tick ∷ tail) = advance one (scan maximum size tail)
scan maximum size (Exact.test name ∷ tail) = check (Exact.inside size name) name (scan maximum size tail)

firstBad : (maximum : Nat) → Operands → Prefix maximum
firstBad maximum subject = scan maximum (length (Operands.world subject)) (Exact.events subject)
