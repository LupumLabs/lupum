{-# OPTIONS --safe --cubical #-}

module Payload where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Primitive.Cubical using (primTransp; primINeg; i0)

refl : {A : Set} {x : A} → x ≡ x
refl {x = x} i = x

infix 4 _≤_
data Empty : Set where

absurd : {A : Set} → Empty → A
absurd ()

_≤_ : Nat → Nat → Set
zero ≤ _ = ⊤
suc _ ≤ zero = Empty
suc m ≤ suc n = m ≤ n

≤refl : (n : Nat) → n ≤ n
≤refl zero = tt
≤refl (suc n) = ≤refl n

≤step : {m n : Nat} → m ≤ n → m ≤ suc n
≤step {zero} p = tt
≤step {suc m} {zero} p = absurd p
≤step {suc m} {suc n} p = ≤step {m} {n} p

≤next : (n : Nat) → n ≤ suc n
≤next n = ≤step {n} {n} (≤refl n)

≤trans : {a b c : Nat} → a ≤ b → b ≤ c → a ≤ c
≤trans {zero} p q = tt
≤trans {suc a} {zero} p q = absurd p
≤trans {suc a} {suc b} {zero} p q = absurd q
≤trans {suc a} {suc b} {suc c} p q = ≤trans {a} {b} {c} p q

_and_ : Bool → Bool → Bool
false and _ = false
true and b = b

_or_ : Bool → Bool → Bool
false or b = b
true or _ = true

Region = List (List Nat)

record Operands : Set where
  constructor operands
  field
    world : List Bool
    lower extension input : Region
    bits : List Bool
open Operands

data Seal : Set where
  empty-seal lower-seal upper-input-seal : Seal

data Error : Set where
  work-budget : Error
  name : Nat → Error
  not-admitted : Error

-- A return carries both its semantic evidence and its remaining-work bound.
data Step {A : Set} (P : A → Set) (budget : Nat) : Set where
  done : (value : A) → P value → (remaining : Nat) → remaining ≤ budget → Step P budget
  failed : Error → (remaining : Nat) → remaining ≤ budget → Step P budget

widen : {A : Set} {P : A → Set} {before after : Nat} →
  after ≤ before → Step P after → Step P before
widen {before = before} {after} bound (done value proof remaining kept) =
  done value proof remaining (≤trans {remaining} {after} {before} kept bound)
widen {before = before} {after} bound (failed error remaining kept) =
  failed error remaining (≤trans {remaining} {after} {before} kept bound)

next : {A B : Set} {P : A → Set} {Q : B → Set} {budget : Nat} →
  Step P budget → ((value : A) → P value → (remaining : Nat) → Step Q remaining) → Step Q budget
next (done value proof remaining kept) k = widen kept (k value proof remaining)
next (failed error remaining kept) _ = failed error remaining kept

mapStep : {A B : Set} {P : A → Set} {Q : B → Set} {budget : Nat} →
  Step P budget → ((value : A) → P value → Σ B Q) → Step Q budget
mapStep run f = next run λ value proof remaining →
  let result , evidence = f value proof in done result evidence remaining (≤refl remaining)

charge : (budget : Nat) → Step (λ (_ : ⊤) → ⊤) budget
charge zero = failed work-budget zero tt
charge (suc remaining) = done tt tt remaining (≤next remaining)

data At : List Bool → Nat → Bool → Set where
  here : {bit : Bool} {rest : List Bool} → At (bit ∷ rest) zero bit
  there : {bit value : Bool} {rest : List Bool} {index : Nat} →
    At rest index value → At (bit ∷ rest) (suc index) value

lookup : (world : List Bool) → (index : Nat) → Maybe (Σ Bool (At world index))
lookup [] _ = nothing
lookup (bit ∷ _) zero = just (bit , here)
lookup (_ ∷ rest) (suc index) with lookup rest index
... | nothing = nothing
... | just (bit , proof) = just (bit , there proof)

data ClauseValue (world : List Bool) : List Nat → Bool → Set where
  empty : ClauseValue world [] true
  cons : {atom : Nat} {atoms : List Nat} {bit value : Bool} →
    At world atom bit → ClauseValue world atoms value →
    ClauseValue world (atom ∷ atoms) (bit and value)

data RegionValue (world : List Bool) : Region → Bool → Set where
  empty : RegionValue world [] false
  cons : {clause : List Nat} {rest : Region} {head tail : Bool} →
    ClauseValue world clause head → RegionValue world rest tail →
    RegionValue world (clause ∷ rest) (head or tail)

clause : (world : List Bool) → (atoms : List Nat) → (budget : Nat) →
  Step (ClauseValue world atoms) budget
clause world [] budget = done true empty budget (≤refl budget)
clause world (_ ∷ _) zero = failed work-budget zero tt
clause world (atom ∷ atoms) (suc budget) with lookup world atom
... | nothing = failed (name atom) budget (≤next budget)
... | just (bit , found) = widen (≤next budget)
  (mapStep (clause world atoms budget) λ value proof → bit and value , cons found proof)

region : (world : List Bool) → (clauses : Region) → (budget : Nat) →
  Step (RegionValue world clauses) budget
region world [] budget = done false empty budget (≤refl budget)
region world (_ ∷ _) zero = failed work-budget zero tt
region world (atoms ∷ rest) (suc budget) = widen (≤next budget)
  (next (clause world atoms budget) λ head first after-clause →
    mapStep (region world rest after-clause) λ tail last → head or tail , cons first last)

record Validation (subject : Operands) : Set where
  constructor validation
  field
    lower-value extension-value input-value : Bool
    lower-proof : RegionValue (world subject) (lower subject) lower-value
    extension-proof : RegionValue (world subject) (extension subject) extension-value
    input-proof : RegionValue (world subject) (input subject) input-value
open Validation

data Selection : List Bool → Bool → Bool → Bool → Seal → Set where
  empty : {l e i : Bool} → Selection [] l e i empty-seal
  from-lower : {bit : Bool} {bits : List Bool} {e i : Bool} →
    Selection (bit ∷ bits) true e i lower-seal
  upper-input : {bit : Bool} {bits : List Bool} →
    Selection (bit ∷ bits) false true true upper-input-seal

record Sealed (subject : Operands) (tag : Seal) : Set where
  constructor sealed
  field
    validated : Validation subject
    selected : Selection (bits subject) (lower-value validated)
      (extension-value validated) (input-value validated) tag

choose : (bits : List Bool) → (l e i : Bool) → (budget : Nat) →
  Step (Selection bits l e i) budget
choose [] l e i budget = done empty-seal empty budget (≤refl budget)
choose (_ ∷ _) true e i budget = done lower-seal from-lower budget (≤refl budget)
choose (_ ∷ _) false true true budget = done upper-input-seal upper-input budget (≤refl budget)
choose (_ ∷ _) false false i budget = failed not-admitted budget (≤refl budget)
choose (_ ∷ _) false true false budget = failed not-admitted budget (≤refl budget)

pack : (subject : Operands) → (budget : Nat) → Step (Sealed subject) budget
pack subject budget = next (charge budget) λ _ _ first →
  next (region (world subject) (lower subject) first) λ l lp second →
  next (region (world subject) (extension subject) second) λ e ep third →
  next (region (world subject) (input subject) third) λ i ip fourth →
  next (charge fourth) λ _ _ fifth →
  mapStep (choose (bits subject) l e i fifth) λ tag choice →
    tag , sealed (validation l e i lp ep ip) choice

SuccessfulCost : {A : Set} {P : A → Set} {budget : Nat} → Nat → Step P budget → Set
SuccessfulCost {budget = budget} cost (done _ _ remaining _) = budget ≡ cost + remaining
SuccessfulCost cost (failed _ _ _) = ⊤

private
  sym : {A : Set} {x y : A} → x ≡ y → y ≡ x
  sym p i = p (primINeg i)

  trans : {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
  trans {x = x} p q = primTransp (λ i → x ≡ q i) i0 p

  +-assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
  +-assoc zero b c = refl
  +-assoc (suc a) b c i = suc (+-assoc a b c i)

  prefix-cost : {A : Set} {P : A → Set} {before after : Nat} →
    (used cost : Nat) → before ≡ used + after → (bound : after ≤ before) →
    (run : Step P after) → SuccessfulCost cost run → SuccessfulCost (used + cost) (widen bound run)
  prefix-cost used cost charged bound (done _ _ remaining _) local =
    trans charged (trans (λ i → used + local i) (sym (+-assoc used cost remaining)))
  prefix-cost used cost charged bound (failed _ _ _) _ = tt

  next-cost : {A B : Set} {P : A → Set} {Q : B → Set} {budget : Nat} →
    (first last : Nat) → (run : Step P budget) → SuccessfulCost first run →
    (k : (value : A) → P value → (remaining : Nat) → Step Q remaining) →
    ((value : A) → (proof : P value) → (remaining : Nat) → SuccessfulCost last (k value proof remaining)) →
    SuccessfulCost (first + last) (next run k)
  next-cost first last (done value proof remaining kept) charged k costs =
    prefix-cost first last charged kept (k value proof remaining) (costs value proof remaining)
  next-cost first last (failed _ _ _) _ k costs = tt

  map-cost : {A B : Set} {P : A → Set} {Q : B → Set} {budget : Nat} →
    (cost : Nat) → (run : Step P budget) → SuccessfulCost cost run →
    (f : (value : A) → P value → Σ B Q) → SuccessfulCost cost (mapStep run f)
  map-cost cost (done value proof remaining _) charged f with f value proof
  ... | result , evidence = charged
  map-cost cost (failed _ _ _) _ f = tt

  charge-cost : (budget : Nat) → SuccessfulCost 1 (charge budget)
  charge-cost zero = tt
  charge-cost (suc budget) = refl

length : {A : Set} → List A → Nat
length [] = zero
length (_ ∷ rest) = suc (length rest)

regionWork : Region → Nat
regionWork [] = zero
regionWork (atoms ∷ rest) = suc (length atoms + regionWork rest)

work : Operands → Nat
work subject = suc (regionWork (lower subject) +
  (regionWork (extension subject) + (regionWork (input subject) + 1)))

clause-cost : (world : List Bool) → (atoms : List Nat) → (budget : Nat) →
  SuccessfulCost (length atoms) (clause world atoms budget)
clause-cost world [] budget = refl
clause-cost world (_ ∷ _) zero = tt
clause-cost world (atom ∷ atoms) (suc budget) with lookup world atom
... | nothing = tt
... | just (bit , found) = prefix-cost 1 (length atoms) refl (≤next budget) _
  (map-cost (length atoms) (clause world atoms budget) (clause-cost world atoms budget)
    (λ value proof → bit and value , cons found proof))

region-cost : (world : List Bool) → (clauses : Region) → (budget : Nat) →
  SuccessfulCost (regionWork clauses) (region world clauses budget)
region-cost world [] budget = refl
region-cost world (_ ∷ _) zero = tt
region-cost world (atoms ∷ rest) (suc budget) =
  prefix-cost 1 (length atoms + regionWork rest) refl (≤next budget) _
    (next-cost (length atoms) (regionWork rest) (clause world atoms budget) (clause-cost world atoms budget)
      (λ head first after-clause → mapStep (region world rest after-clause) λ tail last →
        head or tail , cons first last)
      (λ head first after-clause → map-cost (regionWork rest) (region world rest after-clause)
        (region-cost world rest after-clause) (λ tail last → head or tail , cons first last)))

private
  choose-cost : (bits : List Bool) → (l e i : Bool) → (budget : Nat) →
    SuccessfulCost 0 (choose bits l e i budget)
  choose-cost [] l e i budget = refl
  choose-cost (_ ∷ _) true e i budget = refl
  choose-cost (_ ∷ _) false true true budget = refl
  choose-cost (_ ∷ _) false false i budget = tt
  choose-cost (_ ∷ _) false true false budget = tt

pack-cost : (subject : Operands) → (budget : Nat) → SuccessfulCost (work subject) (pack subject budget)
pack-cost subject budget = next-cost 1 _ (charge budget) (charge-cost budget) _ λ _ _ first →
  next-cost (regionWork (lower subject)) _ (region (world subject) (lower subject) first)
    (region-cost (world subject) (lower subject) first) _ λ l lp second →
  next-cost (regionWork (extension subject)) _ (region (world subject) (extension subject) second)
    (region-cost (world subject) (extension subject) second) _ λ e ep third →
  next-cost (regionWork (input subject)) _ (region (world subject) (input subject) third)
    (region-cost (world subject) (input subject) third) _ λ i ip fourth →
  next-cost 1 0 (charge fourth) (charge-cost fourth) _ λ _ _ fifth →
  map-cost 0 (choose (bits subject) l e i fifth) (choose-cost (bits subject) l e i fifth)
    (λ tag choice → tag , sealed (validation l e i lp ep ip) choice)

record Record : Set where
  constructor record-value
  field
    subject : Operands
    tag : Seal

data Outcome : Set where
  returned : Record → Nat → Outcome
  refused : Error → Nat → Outcome

erase : {subject : Operands} {budget : Nat} → Step (Sealed subject) budget → Outcome
erase {subject} (done tag _ remaining _) = returned (record-value subject tag) remaining
erase (failed error remaining _) = refused error remaining

remaining : Outcome → Nat
remaining (returned _ work) = work
remaining (refused _ work) = work

remaining-bounded : {subject : Operands} {budget : Nat} →
  (run : Step (Sealed subject) budget) → remaining (erase run) ≤ budget
remaining-bounded (done _ _ _ bound) = bound
remaining-bounded (failed _ _ bound) = bound

data Admission (subject : Operands) : Outcome → Set where
  returned : {tag : Seal} {remaining : Nat} → Sealed subject tag →
    Admission subject (returned (record-value subject tag) remaining)
  refused : {error : Error} {remaining : Nat} → Admission subject (refused error remaining)

admit-step : {subject : Operands} {budget : Nat} →
  (run : Step (Sealed subject) budget) → Admission subject (erase run)
admit-step (done _ proof _ _) = returned proof
admit-step (failed _ _ _) = refused

ReturnedCost : Nat → Nat → Outcome → Set
ReturnedCost budget cost (returned _ remaining) = budget ≡ cost + remaining
ReturnedCost budget cost (refused _ _) = ⊤

private
  erased-cost : {subject : Operands} {budget : Nat} → (cost : Nat) →
    (run : Step (Sealed subject) budget) → SuccessfulCost cost run → ReturnedCost budget cost (erase run)
  erased-cost cost (done _ _ _ _) charged = charged
  erased-cost cost (failed _ _ _) charged = charged

record Contract (subject : Operands) (budget : Nat) (outcome : Outcome) : Set where
  constructor contract
  field
    execution : erase (pack subject budget) ≡ outcome
    admission : Admission subject outcome
    remaining-bound : remaining outcome ≤ budget
    successful-work : ReturnedCost budget (work subject) outcome

pack-contract : (subject : Operands) → (budget : Nat) → Contract subject budget (erase (pack subject budget))
pack-contract subject budget = contract refl (admit-step (pack subject budget))
  (remaining-bounded (pack subject budget)) (erased-cost (work subject) (pack subject budget) (pack-cost subject budget))
