{-# OPTIONS --safe --cubical #-}

module PayloadPrefix where

open import PayloadPrefixModel public

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _-_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Primitive.Cubical using (primTransp; i0)
open import Payload using (refl; length; Region; Operands; Seal; Error; Outcome; _and_; _or_; _≤_)
import Payload as P
open import PayloadEncoding using (trans; sym; Packet; CheckedCall; accepted-outcome; decodeOutcome)


private
  +suc : (a b : Nat) → a + suc b ≡ suc (a + b)
  +suc zero b = refl
  +suc (suc a) b i = suc (+suc a b i)

  paid-add : {A : Set} → (finish : Nat → Result A) → (first second budget : Nat) →
    paid finish (pay (first + second) budget) ≡
      resume (paid (value tt) (pay first budget)) (λ _ rest → paid finish (pay second rest))
  paid-add finish zero second budget = refl
  paid-add finish (suc first) second zero = refl
  paid-add finish (suc first) second (suc budget) = paid-add finish first second budget


private
  dispatch-stamp : {A : Set} → (cost : Nat) → (summary : Summary A) → (budget : Nat) →
    dispatch (stamp cost summary) budget ≡
      resume (paid (value tt) (pay cost budget)) (λ _ rest → dispatch summary rest)
  dispatch-stamp cost (complete rest result) budget = paid-add (value result) cost rest budget
  dispatch-stamp cost (rejected rest) budget = paid-add (failure P.not-admitted) cost rest budget
  dispatch-stamp cost (invalid preceding name) budget = trans
    (λ i → paid (failure (P.name name)) (pay (sym (+suc cost preceding) i) budget))
    (paid-add (failure (P.name name)) cost (suc preceding) budget)

  paid-resume : {A B : Set} → (result : A) → (remaining : Maybe Nat) → (next : A → Nat → Result B) →
    resume (paid (value tt) remaining) (λ _ rest → next result rest) ≡
      resume (paid (value result) remaining) next
  paid-resume result nothing next = refl
  paid-resume result (just rest) next = refl

  failure-resume : {A B : Set} → (error : Error) → (remaining : Maybe Nat) → (next : A → Nat → Result B) →
    paid (failure error) remaining ≡ resume (paid (failure error) remaining) next
  failure-resume error nothing next = refl
  failure-resume error (just rest) next = refl

  dispatch-bind : {A B : Set} → (summary : Summary A) → (next : A → Summary B) → (budget : Nat) →
    dispatch (bind summary next) budget ≡ resume (dispatch summary budget) (λ value rest → dispatch (next value) rest)
  dispatch-bind (complete cost result) next budget = trans (dispatch-stamp cost (next result) budget)
    (paid-resume result (pay cost budget) (λ value rest → dispatch (next value) rest))
  dispatch-bind (rejected cost) next budget = failure-resume P.not-admitted (pay cost budget) _
  dispatch-bind (invalid preceding name) next budget = failure-resume (P.name name) (pay (suc preceding) budget) _

  map-paid : {A B : Set} → (f : A → B) → (finish : Nat → Result A) → (remaining : Maybe Nat) →
    mapResult f (paid finish remaining) ≡ paid (λ rest → mapResult f (finish rest)) remaining
  map-paid f finish nothing = refl
  map-paid f finish (just rest) = refl

  dispatch-map : {A B : Set} → (f : A → B) → (summary : Summary A) → (budget : Nat) →
    mapResult f (dispatch summary budget) ≡ dispatch (map f summary) budget
  dispatch-map f (complete cost result) budget = map-paid f (value result) (pay cost budget)
  dispatch-map f (rejected cost) budget = map-paid f (failure P.not-admitted) (pay cost budget)
  dispatch-map f (invalid preceding name) budget = map-paid f (failure (P.name name)) (pay (suc preceding) budget)

eraseStep : {A : Set} {E : A → Set} {budget : Nat} → P.Step E budget → Result A
eraseStep (P.done result proof rest bound) = value result rest
eraseStep (P.failed error rest bound) = failure error rest

private
  erase-widen : {A : Set} {E : A → Set} {before after : Nat} → (bound : after ≤ before) →
    (out : P.Step E after) → eraseStep (P.widen bound out) ≡ eraseStep out
  erase-widen bound (P.done _ _ _ _) = refl
  erase-widen bound (P.failed _ _ _) = refl

  erase-next : {A B : Set} {E : A → Set} {F : B → Set} {budget : Nat} →
    (out : P.Step E budget) → (next : (a : A) → E a → (rest : Nat) → P.Step F rest) →
    (summaries : A → Summary B) →
    ((a : A) → (proof : E a) → (rest : Nat) → eraseStep (next a proof rest) ≡ dispatch (summaries a) rest) →
    eraseStep (P.next out next) ≡ resume (eraseStep out) (λ a rest → dispatch (summaries a) rest)
  erase-next (P.failed _ _ _) next summaries laws = refl
  erase-next (P.done a proof rest bound) next summaries laws =
    trans (erase-widen bound (next a proof rest)) (laws a proof rest)

  next-normal : {A B : Set} {E : A → Set} {F : B → Set} {budget : Nat} →
    (summary : Summary A) → (out : P.Step E budget) → eraseStep out ≡ dispatch summary budget →
    (next : (a : A) → E a → (rest : Nat) → P.Step F rest) → (summaries : A → Summary B) →
    ((a : A) → (proof : E a) → (rest : Nat) → eraseStep (next a proof rest) ≡ dispatch (summaries a) rest) →
    eraseStep (P.next out next) ≡ dispatch (bind summary summaries) budget
  next-normal {budget = budget} summary out law next summaries laws = trans (erase-next out next summaries laws)
    (trans (λ i → resume (law i) (λ a rest → dispatch (summaries a) rest)) (sym (dispatch-bind summary summaries budget)))

  erase-map : {A B : Set} {E : A → Set} {F : B → Set} {budget : Nat} →
    (out : P.Step E budget) → (f : A → B) → (evidence : (a : A) → E a → F (f a)) →
    eraseStep (P.mapStep {Q = F} out (λ a proof → f a , evidence a proof)) ≡ mapResult f (eraseStep out)
  erase-map (P.failed _ _ _) f evidence = refl
  erase-map (P.done _ _ _ _) f evidence = refl

  map-normal : {A B : Set} {E : A → Set} {F : B → Set} {budget : Nat} →
    (summary : Summary A) → (out : P.Step E budget) → eraseStep out ≡ dispatch summary budget →
    (f : A → B) → (evidence : (a : A) → E a → F (f a)) →
    eraseStep (P.mapStep {Q = F} out (λ a proof → f a , evidence a proof)) ≡ dispatch (map f summary) budget
  map-normal {F = F} {budget = budget} summary out law f evidence = trans (erase-map {F = F} out f evidence)
    (trans (λ i → mapResult f (law i)) (dispatch-map f summary budget))

  charge-normal : (budget : Nat) → eraseStep (P.charge budget) ≡ dispatch (complete 1 tt) budget
  charge-normal zero = refl
  charge-normal (suc budget) = refl

clause-normal : (world : List Bool) → (atoms : List Nat) → (budget : Nat) →
  eraseStep (P.clause world atoms budget) ≡ dispatch (clauseSummary world atoms) budget
clause-normal world [] budget = refl
clause-normal world (atom ∷ atoms) zero with P.lookup world atom
... | nothing = refl
... | just (bit , found) = sym (dispatch-stamp 1 (map (λ value → bit and value) (clauseSummary world atoms)) 0)
clause-normal world (atom ∷ atoms) (suc budget) with P.lookup world atom
... | nothing = refl
... | just (bit , found) =
  trans (erase-widen (P.≤next budget) _)
    (trans (map-normal {F = P.ClauseValue world (atom ∷ atoms)} (clauseSummary world atoms) (P.clause world atoms budget) (clause-normal world atoms budget)
      (λ value → bit and value) (λ _ proof → P.cons found proof))
      (sym (dispatch-stamp 1 (map (λ value → bit and value) (clauseSummary world atoms)) (suc budget))))

region-normal : (world : List Bool) → (clauses : Region) → (budget : Nat) →
  eraseStep (P.region world clauses budget) ≡ dispatch (regionSummary world clauses) budget
region-normal world [] budget = refl
region-normal world (atoms ∷ rest) zero = sym (dispatch-stamp 1
  (bind (clauseSummary world atoms) (λ head → map (λ tail → head or tail) (regionSummary world rest))) 0)
region-normal world (atoms ∷ rest) (suc budget) = trans (erase-widen (P.≤next budget) _)
  (trans (next-normal (clauseSummary world atoms) (P.clause world atoms budget) (clause-normal world atoms budget)
    (λ head first remaining → P.mapStep (P.region world rest remaining) λ tail last → head or tail , P.cons first last)
    (λ head → map (λ tail → head or tail) (regionSummary world rest))
    (λ head first remaining → map-normal {F = P.RegionValue world (atoms ∷ rest)} (regionSummary world rest) (P.region world rest remaining)
      (region-normal world rest remaining) (λ tail → head or tail) (λ _ last → P.cons first last)))
    (sym (dispatch-stamp 1
      (bind (clauseSummary world atoms) (λ head → map (λ tail → head or tail) (regionSummary world rest))) (suc budget))))

private
  choose-normal : (bits : List Bool) → (l e i : Bool) → (budget : Nat) →
    eraseStep (P.choose bits l e i budget) ≡ dispatch (chooseSummary bits l e i) budget
  choose-normal [] l e i budget = refl
  choose-normal (_ ∷ _) true e i budget = refl
  choose-normal (_ ∷ _) false true true budget = refl
  choose-normal (_ ∷ _) false false i budget = refl
  choose-normal (_ ∷ _) false true false budget = refl

  dispatch-identity : {A : Set} → (summary : Summary A) → (budget : Nat) →
    dispatch (map (λ a → a) summary) budget ≡ dispatch summary budget
  dispatch-identity (complete _ _) budget = refl
  dispatch-identity (rejected _) budget = refl
  dispatch-identity (invalid _ _) budget = refl

pack-normal : (subject : Operands) → (budget : Nat) →
  eraseStep (P.pack subject budget) ≡ dispatch (packSummary subject) budget
pack-normal subject budget = next-normal {F = P.Sealed subject}
  (complete 1 tt) (P.charge budget) (charge-normal budget) _ (λ _ → after-entry) λ _ _ first →
    next-normal {F = P.Sealed subject} (regionSummary world lower) (P.region world lower first)
      (region-normal world lower first) _ after-lower λ l lp second →
        next-normal {F = P.Sealed subject} (regionSummary world extension) (P.region world extension second)
          (region-normal world extension second) _ (after-extension l) λ e ep third →
            next-normal {F = P.Sealed subject} (regionSummary world input) (P.region world input third)
              (region-normal world input third) _ (after-input l e) λ i ip fourth →
                next-normal {F = P.Sealed subject} (complete 1 tt) (P.charge fourth) (charge-normal fourth)
                  _ (λ _ → chooseSummary bits l e i) λ _ _ fifth →
                    trans (map-normal {F = P.Sealed subject} (chooseSummary bits l e i) (P.choose bits l e i fifth)
                      (choose-normal bits l e i fifth) (λ tag → tag)
                      (λ _ selected → P.sealed (P.validation l e i lp ep ip) selected))
                      (dispatch-identity (chooseSummary bits l e i) fifth)
  where
  world = Operands.world subject
  lower = Operands.lower subject
  extension = Operands.extension subject
  input = Operands.input subject
  bits = Operands.bits subject
  after-input : Bool → Bool → Bool → Summary Seal
  after-input = λ l e i → stamp 1 (chooseSummary bits l e i)
  after-extension : Bool → Bool → Summary Seal
  after-extension = λ l e → bind (regionSummary world input) (after-input l e)
  after-lower : Bool → Summary Seal
  after-lower = λ l → bind (regionSummary world extension) (after-extension l)
  after-entry : Summary Seal
  after-entry = bind (regionSummary world lower) after-lower


private
  erase-outcome : {subject : Operands} {budget : Nat} → (out : P.Step (P.Sealed subject) budget) →
    P.erase out ≡ outcome subject (eraseStep out)
  erase-outcome (P.done _ _ _ _) = refl
  erase-outcome (P.failed _ _ _) = refl

normal-form : (subject : Operands) → (budget : Nat) → P.erase (P.pack subject budget) ≡ normalForm subject budget
normal-form subject budget = trans (erase-outcome (P.pack subject budget)) (λ i → outcome subject (pack-normal subject budget i))

checked-normal-form : {inputCode outputCode : Packet} → (call : CheckedCall inputCode outputCode) →
  decodeOutcome outputCode ≡ just (normalForm (CheckedCall.subject call) (CheckedCall.budget call))
checked-normal-form call = trans (accepted-outcome call)
  (λ i → just (normal-form (CheckedCall.subject call) (CheckedCall.budget call) i))


private
  length-append : {A : Set} → (left right : List A) → length (left ++ right) ≡ length left + length right
  length-append [] right = refl
  length-append (head ∷ tail) right i = suc (length-append tail right i)


private
  +assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
  +assoc zero b c = refl
  +assoc (suc a) b c i = suc (+assoc a b c i)

  join-advance : (cost : Nat) → (left right : Prefix) → join (advance cost left) right ≡ advance cost (join left right)
  join-advance cost (clear work) (clear rest) i = clear (+assoc cost work rest i)
  join-advance cost (clear work) (blocked preceding name) i = blocked (+assoc cost work preceding i) name
  join-advance cost (blocked preceding name) right = refl

  scan-append : (size : Nat) → (left right : List Event) → scan size (left ++ right) ≡ join (scan size left) (scan size right)
  scan-append size [] right with scan size right
  ... | clear cost = refl
  ... | blocked preceding name = refl
  scan-append size (tick ∷ rest) right = trans (λ i → advance 1 (scan-append size rest right i))
    (sym (join-advance 1 (scan size rest) (scan size right)))
  scan-append size (test name ∷ rest) right with inside size name
  ... | false = refl
  ... | true = trans (λ i → advance 1 (scan-append size rest right i))
    (sym (join-advance 1 (scan size rest) (scan size right)))

  present : {A : Set} → Maybe A → Bool
  present nothing = false
  present (just _) = true

  lookup-range : (world : List Bool) → (name : Nat) → present (P.lookup world name) ≡ inside (length world) name
  lookup-range [] name = refl
  lookup-range (bit ∷ rest) zero = refl
  lookup-range (_ ∷ rest) (suc name) with P.lookup rest name | lookup-range rest name
  ... | nothing | law = law
  ... | just (bit , proof) | law = law

  NoRejection : {A : Set} → Summary A → Set
  NoRejection (complete _ _) = ⊤
  NoRejection (rejected _) = P.Empty
  NoRejection (invalid _ _) = ⊤

  stamp-no-rejection : {A : Set} → (cost : Nat) → (summary : Summary A) → NoRejection summary → NoRejection (stamp cost summary)
  stamp-no-rejection cost (complete _ _) proof = tt
  stamp-no-rejection cost (rejected _) proof = proof
  stamp-no-rejection cost (invalid _ _) proof = tt

  map-no-rejection : {A B : Set} → (f : A → B) → (summary : Summary A) → NoRejection summary → NoRejection (map f summary)
  map-no-rejection f (complete _ _) proof = tt
  map-no-rejection f (rejected _) proof = proof
  map-no-rejection f (invalid _ _) proof = tt

  bind-no-rejection : {A B : Set} → (summary : Summary A) → (next : A → Summary B) →
    NoRejection summary → ((a : A) → NoRejection (next a)) → NoRejection (bind summary next)
  bind-no-rejection (complete cost result) next proof later = stamp-no-rejection cost (next result) (later result)
  bind-no-rejection (rejected _) next proof later = proof
  bind-no-rejection (invalid _ _) next proof later = tt

  clause-no-rejection : (world : List Bool) → (atoms : List Nat) → NoRejection (clauseSummary world atoms)
  clause-no-rejection world [] = tt
  clause-no-rejection world (atom ∷ atoms) with P.lookup world atom
  ... | nothing = tt
  ... | just (bit , _) = stamp-no-rejection 1 _
    (map-no-rejection (λ value → bit and value) _ (clause-no-rejection world atoms))

  region-no-rejection : (world : List Bool) → (clauses : Region) → NoRejection (regionSummary world clauses)
  region-no-rejection world [] = tt
  region-no-rejection world (atoms ∷ rest) = stamp-no-rejection 1 _
    (bind-no-rejection (clauseSummary world atoms) _ (clause-no-rejection world atoms)
      (λ head → map-no-rejection (λ tail → head or tail) _ (region-no-rejection world rest)))

  shape-stamp : {A : Set} → (cost : Nat) → (summary : Summary A) → shape (stamp cost summary) ≡ advance cost (shape summary)
  shape-stamp cost (complete _ _) = refl
  shape-stamp cost (rejected _) = refl
  shape-stamp cost (invalid _ _) = refl

  shape-map : {A B : Set} → (f : A → B) → (summary : Summary A) → shape (map f summary) ≡ shape summary
  shape-map f (complete _ _) = refl
  shape-map f (rejected _) = refl
  shape-map f (invalid _ _) = refl

  shape-bind : {A B : Set} → (summary : Summary A) → (next : A → Summary B) → (tail : Prefix) →
    NoRejection summary → ((a : A) → shape (next a) ≡ tail) → shape (bind summary next) ≡ join (shape summary) tail
  shape-bind (complete cost result) next tail proof later = trans (shape-stamp cost (next result)) (λ i → advance cost (later result i))
  shape-bind (rejected _) next tail proof later = P.absurd proof
  shape-bind (invalid _ _) next tail proof later = refl

clause-shape : (world : List Bool) → (atoms : List Nat) →
  shape (clauseSummary world atoms) ≡ scan (length world) (clauseEvents atoms)
clause-shape world [] = refl
clause-shape world (atom ∷ atoms) with P.lookup world atom | lookup-range world atom
... | nothing | law = λ i → check (law i) atom (scan (length world) (clauseEvents atoms))
... | just (bit , _) | law = trans (shape-stamp 1 _)
  (trans (λ i → advance 1 (shape-map (λ value → bit and value) (clauseSummary world atoms) i))
    (trans (λ i → advance 1 (clause-shape world atoms i))
      (λ i → check (law i) atom (scan (length world) (clauseEvents atoms)))))

region-shape : (world : List Bool) → (clauses : Region) →
  shape (regionSummary world clauses) ≡ scan (length world) (regionEvents clauses)
region-shape world [] = refl
region-shape world (atoms ∷ rest) = trans (shape-stamp 1 _)
  (trans (λ i → advance 1 (shape-bind (clauseSummary world atoms)
    (λ head → map (λ tail → head or tail) (regionSummary world rest))
    (scan (length world) (regionEvents rest)) (clause-no-rejection world atoms)
    (λ head → trans (shape-map (λ tail → head or tail) _) (region-shape world rest)) i))
    (trans (λ i → advance 1 (join (clause-shape world atoms i) (scan (length world) (regionEvents rest))))
      (λ i → advance 1 (sym (scan-append (length world) (clauseEvents atoms) (regionEvents rest)) i))))

private
  choose-shape : (bits : List Bool) → (l e i : Bool) → shape (chooseSummary bits l e i) ≡ clear 0
  choose-shape [] l e i = refl
  choose-shape (_ ∷ _) true e i = refl
  choose-shape (_ ∷ _) false true true = refl
  choose-shape (_ ∷ _) false false i = refl
  choose-shape (_ ∷ _) false true false = refl

  region-tail-shape : {A : Set} → (world : List Bool) → (clauses : Region) →
    (next : Bool → Summary A) → (tail : List Event) →
    ((value : Bool) → shape (next value) ≡ scan (length world) tail) →
    shape (bind (regionSummary world clauses) next) ≡ scan (length world) (regionEvents clauses ++ tail)
  region-tail-shape world clauses next tail law = trans
    (shape-bind (regionSummary world clauses) next (scan (length world) tail) (region-no-rejection world clauses) law)
    (trans (λ i → join (region-shape world clauses i) (scan (length world) tail))
      (sym (scan-append (length world) (regionEvents clauses) tail)))

pack-shape : (subject : Operands) → shape (packSummary subject) ≡ firstBad subject
pack-shape subject = trans (shape-stamp 1 _)
  (λ i → advance 1 (region-tail-shape world lower _ (regionEvents extension ++ (regionEvents input ++ (tick ∷ [])))
    (λ l → region-tail-shape world extension _ (regionEvents input ++ (tick ∷ []))
      (λ e → region-tail-shape world input _ (tick ∷ [])
        (λ input → trans (shape-stamp 1 _) (λ i → advance 1 (choose-shape bits l e input i))))) i))
  where
  world = Operands.world subject
  lower = Operands.lower subject
  extension = Operands.extension subject
  input = Operands.input subject
  bits = Operands.bits subject


private
  scan-check-facts : (size name : Nat) → (tail : List Event) → (in-range : Bool) → inside size name ≡ in-range →
    (prefix : Prefix) → ScanFacts size tail prefix → ScanFacts size (test name ∷ tail) (check in-range name prefix)
  scan-check-facts size name tail false ranged prefix proof = refl , ranged
  scan-check-facts size name tail true ranged (clear cost) (charged , valid) =
    (λ i → suc (charged i)) , (ranged , valid)
  scan-check-facts size name tail true ranged (blocked preceding bad) proof = ranged , proof

scan-facts : (size : Nat) → (events : List Event) → ScanFacts size events (scan size events)
scan-facts size [] = refl , tt
scan-facts size (tick ∷ tail) with scan size tail | scan-facts size tail
... | clear cost | charged , valid = (λ i → suc (charged i)) , valid
... | blocked preceding name | first = first
scan-facts size (test name ∷ tail) = scan-check-facts size name tail (inside size name) refl
  (scan size tail) (scan-facts size tail)

private
  clause-events-length : (atoms : List Nat) → length (clauseEvents atoms) ≡ length atoms
  clause-events-length [] = refl
  clause-events-length (atom ∷ atoms) i = suc (clause-events-length atoms i)

  region-events-length : (clauses : Region) → length (regionEvents clauses) ≡ P.regionWork clauses
  region-events-length [] = refl
  region-events-length (atoms ∷ rest) = trans
    (λ i → suc (length-append (clauseEvents atoms) (regionEvents rest) i))
    (λ i → suc (clause-events-length atoms i + region-events-length rest i))

  region-tail-length : (clauses : Region) → (tail : List Event) →
    length (regionEvents clauses ++ tail) ≡ P.regionWork clauses + length tail
  region-tail-length clauses tail = trans (length-append (regionEvents clauses) tail)
    (λ i → region-events-length clauses i + length tail)

events-length : (subject : Operands) → length (events subject) ≡ P.work subject
events-length subject = trans
  (λ i → suc (region-tail-length lower (regionEvents extension ++ (regionEvents input ++ (tick ∷ []))) i))
  (trans (λ i → suc (P.regionWork lower + region-tail-length extension (regionEvents input ++ (tick ∷ [])) i))
    (λ i → suc (P.regionWork lower + (P.regionWork extension + region-tail-length input (tick ∷ []) i))))
  where
  lower = Operands.lower subject
  extension = Operands.extension subject
  input = Operands.input subject

firstBad-facts : (subject : Operands) → ScanFacts (length (Operands.world subject)) (events subject) (firstBad subject)
firstBad-facts subject = scan-facts (length (Operands.world subject)) (events subject)

private
  subst : {A : Set} → (F : A → Set) → {x y : A} → x ≡ y → F x → F y
  subst F path = primTransp (λ i → F (path i)) i0

clear-work : (subject : Operands) → (cost : Nat) → firstBad subject ≡ clear cost → cost ≡ P.work subject
clear-work subject cost path = trans
  (sym (fst (subst (ScanFacts (length (Operands.world subject)) (events subject)) path (firstBad-facts subject))))
  (events-length subject)

first-invalid : (subject : Operands) → (preceding name : Nat) → firstBad subject ≡ blocked preceding name →
  FirstInvalid (length (Operands.world subject)) (events subject) preceding name
first-invalid subject preceding name path =
  subst (ScanFacts (length (Operands.world subject)) (events subject)) path (firstBad-facts subject)

firstBad-stable : (subject : Operands) → (world bits : List Bool) → length world ≡ length (Operands.world subject) →
  firstBad (P.operands world (Operands.lower subject) (Operands.extension subject) (Operands.input subject) bits) ≡ firstBad subject
firstBad-stable subject world bits width i = scan (width i) (events subject)

private
  BlockedDispatch : {A : Set} → Summary A → Nat → Prefix → Set
  BlockedDispatch summary budget (clear _) = ⊤
  BlockedDispatch summary budget (blocked preceding name) = dispatch summary budget ≡ dispatch (invalid preceding name) budget

  blocked-self : {A : Set} → (summary : Summary A) → (budget : Nat) → BlockedDispatch summary budget (shape summary)
  blocked-self (complete _ _) budget = tt
  blocked-self (rejected _) budget = tt
  blocked-self (invalid _ _) budget = refl

  name-remainder : Nat → Maybe Nat → Outcome
  name-remainder name nothing = P.refused P.work-budget 0
  name-remainder name (just rest) = P.refused (P.name name) rest

  name-outcome : (subject : Operands) → (preceding name budget : Nat) →
    outcome subject (dispatch (invalid preceding name) budget) ≡ name-remainder name (pay (suc preceding) budget)
  name-outcome subject preceding name budget with pay (suc preceding) budget
  ... | nothing = refl
  ... | just rest = refl

  normal-refusal : (subject : Operands) → (preceding name budget : Nat) → firstBad subject ≡ blocked preceding name →
    normalForm subject budget ≡ name-remainder name (pay (suc preceding) budget)
  normal-refusal subject preceding name budget path = trans
    (λ i → outcome subject (subst (BlockedDispatch (packSummary subject) budget) (trans (pack-shape subject) path)
      (blocked-self (packSummary subject) budget) i))
    (name-outcome subject preceding name budget)

pay-affordable : (cost budget : Nat) → cost ≤ budget → pay cost budget ≡ just (budget - cost)
pay-affordable zero budget enough = refl
pay-affordable (suc cost) zero enough = P.absurd enough
pay-affordable (suc cost) (suc budget) enough = pay-affordable cost budget enough

pay-short : (cost budget : Nat) → suc budget ≤ cost → pay cost budget ≡ nothing
pay-short zero budget short = P.absurd short
pay-short (suc cost) zero short = refl
pay-short (suc cost) (suc budget) short = pay-short cost budget short

normal-name : (subject : Operands) → (preceding name budget : Nat) → firstBad subject ≡ blocked preceding name →
  suc preceding ≤ budget → normalForm subject budget ≡ P.refused (P.name name) (budget - suc preceding)
normal-name subject preceding name budget path enough = trans (normal-refusal subject preceding name budget path)
  (λ i → name-remainder name (pay-affordable (suc preceding) budget enough i))

normal-before-name : (subject : Operands) → (preceding name budget : Nat) → firstBad subject ≡ blocked preceding name →
  budget ≤ preceding → normalForm subject budget ≡ P.refused P.work-budget 0
normal-before-name subject preceding name budget path short = trans (normal-refusal subject preceding name budget path)
  (λ i → name-remainder name (pay-short (suc preceding) budget short i))

names-scan : (size : Nat) → (events : List Event) → Names size events → scan size events ≡ clear (length events)
names-scan size [] valid = refl
names-scan size (tick ∷ tail) valid i = advance 1 (names-scan size tail valid i)
names-scan size (test name ∷ tail) (ranged , valid) = trans
  (λ i → check (ranged i) name (scan size tail)) (λ i → advance 1 (names-scan size tail valid i))

names-prefix : (subject : Operands) → Names (length (Operands.world subject)) (events subject) →
  firstBad subject ≡ clear (P.work subject)
names-prefix subject valid = trans (names-scan (length (Operands.world subject)) (events subject) valid)
  (λ i → clear (events-length subject i))

prefix-names : (subject : Operands) → (cost : Nat) → firstBad subject ≡ clear cost →
  Names (length (Operands.world subject)) (events subject)
prefix-names subject cost path = snd
  (subst (ScanFacts (length (Operands.world subject)) (events subject)) path (firstBad-facts subject))

private
  pay-work : (cost budget : Nat) → cost ≤ budget → budget ≡ cost + (budget - cost)
  pay-work zero budget enough = refl
  pay-work (suc cost) zero enough = P.absurd enough
  pay-work (suc cost) (suc budget) enough i = suc (pay-work cost budget enough i)

  RefusalCharge : Nat → Nat → Error → Nat → Set
  RefusalCharge cost budget P.not-admitted rest = budget ≡ cost + rest
  RefusalCharge cost budget P.work-budget rest = P.Empty
  RefusalCharge cost budget (P.name _) rest = P.Empty

  ResultCharge : {A : Set} → Nat → Nat → Result A → Set
  ResultCharge cost budget (value _ rest) = budget ≡ cost + rest
  ResultCharge cost budget (failure error rest) = RefusalCharge cost budget error rest

  ClearDispatch : {A : Set} → Summary A → Nat → Prefix → Set
  ClearDispatch summary budget (clear cost) =
    Σ (cost ≤ budget → ResultCharge cost budget (dispatch summary budget))
      (λ _ → suc budget ≤ cost → dispatch summary budget ≡ failure P.work-budget 0)
  ClearDispatch summary budget (blocked _ _) = ⊤

  clear-self : {A : Set} → (summary : Summary A) → (budget : Nat) → ClearDispatch summary budget (shape summary)
  clear-self (complete cost result) budget =
    (λ enough → subst (ResultCharge cost budget)
      (sym (λ i → paid (value result) (pay-affordable cost budget enough i))) (pay-work cost budget enough)) ,
    (λ short i → paid (value result) (pay-short cost budget short i))
  clear-self (rejected cost) budget =
    (λ enough → subst (ResultCharge cost budget)
      (sym (λ i → paid (failure P.not-admitted) (pay-affordable cost budget enough i))) (pay-work cost budget enough)) ,
    (λ short i → paid (failure P.not-admitted) (pay-short cost budget short i))
  clear-self (invalid _ _) budget = tt

FullCharge : Nat → Nat → Outcome → Set
FullCharge cost budget (P.returned _ rest) = budget ≡ cost + rest
FullCharge cost budget (P.refused P.not-admitted rest) = budget ≡ cost + rest
FullCharge cost budget (P.refused P.work-budget rest) = P.Empty
FullCharge cost budget (P.refused (P.name _) rest) = P.Empty

private
  outcome-charge : (subject : Operands) → (cost budget : Nat) → (result : Result Seal) →
    ResultCharge cost budget result → FullCharge cost budget (outcome subject result)
  outcome-charge subject cost budget (value _ _) proof = proof
  outcome-charge subject cost budget (failure P.not-admitted _) proof = proof
  outcome-charge subject cost budget (failure P.work-budget _) proof = proof
  outcome-charge subject cost budget (failure (P.name _) _) proof = proof

normal-paid : (subject : Operands) → (budget : Nat) → Names (length (Operands.world subject)) (events subject) →
  P.work subject ≤ budget → FullCharge (P.work subject) budget (normalForm subject budget)
normal-paid subject budget valid enough = outcome-charge subject (P.work subject) budget (dispatch (packSummary subject) budget)
  (fst (subst (ClearDispatch (packSummary subject) budget) (trans (pack-shape subject) (names-prefix subject valid))
    (clear-self (packSummary subject) budget)) enough)

normal-underfunded : (subject : Operands) → (budget : Nat) → Names (length (Operands.world subject)) (events subject) →
  suc budget ≤ P.work subject → normalForm subject budget ≡ P.refused P.work-budget 0
normal-underfunded subject budget valid short i = outcome subject
  (snd (subst (ClearDispatch (packSummary subject) budget) (trans (pack-shape subject) (names-prefix subject valid))
    (clear-self (packSummary subject) budget)) short i)
