{-# OPTIONS --safe --cubical #-}

module PayloadCapped where

open import PayloadCappedModel public
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (Nat; suc)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (nothing; just)
open import Agda.Builtin.Sigma using (_,_)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Payload using (Operands; Region; Seal; refl; _≤_; _and_; _or_; length)
import Payload as P
import PayloadPrefix as Exact
import CappedWork as Work
open import PayloadEncoding using (trans; sym; Packet; CheckedCall; accepted-outcome; decodeOutcome)

private
  pay-small : {maximum : Nat} → (cost budget : Work.Bounded maximum) →
    Work.remaining (Work.pay (Work.small cost) budget) ≡ Exact.pay (Work.amount cost) (Work.amount budget)
  pay-small (Work.bounded cost within) (Work.bounded budget budget-bound) with Work.compare cost budget
  ... | Work.fits enough = sym (Exact.pay-affordable cost budget enough)
  ... | Work.exceeds short = sym (Exact.pay-short cost budget short)

pay-exact : (maximum cost : Nat) → (budget : Work.Bounded maximum) →
  Work.remaining (Work.pay (Work.cap maximum cost) budget) ≡ Exact.pay cost (Work.amount budget)
pay-exact maximum cost budget with Work.compare cost maximum
... | Work.fits within = pay-small (Work.bounded cost within) budget
... | Work.exceeds beyond = sym (Exact.pay-short cost (Work.amount budget)
  (P.≤trans {suc (Work.amount budget)} {suc maximum} {cost} (Work.within budget) beyond))

dispatch-exact : (maximum : Nat) → {A : Set} → (summary : Exact.Summary A) → (budget : Work.Bounded maximum) →
  dispatch (abstractSummary maximum summary) budget ≡ Exact.dispatch summary (Work.amount budget)
dispatch-exact maximum (Exact.complete cost value) budget i = Exact.paid (Exact.value value) (pay-exact maximum cost budget i)
dispatch-exact maximum (Exact.rejected cost) budget i = Exact.paid (Exact.failure P.not-admitted) (pay-exact maximum cost budget i)
dispatch-exact maximum (Exact.invalid preceding name) budget = trans
  (λ i → Exact.paid (Exact.failure (P.name name)) (Work.remaining (Work.pay (Work.increment-cap maximum preceding i) budget)))
  (λ i → Exact.paid (Exact.failure (P.name name)) (pay-exact maximum (suc preceding) budget i))

private
  stamp-abstract : (maximum cost : Nat) → {A : Set} → (summary : Exact.Summary A) →
    stamp (Work.cap maximum cost) (abstractSummary maximum summary) ≡ abstractSummary maximum (Exact.stamp cost summary)
  stamp-abstract maximum cost (Exact.complete rest value) i = complete (Work.add-cap maximum cost rest i) value
  stamp-abstract maximum cost (Exact.rejected rest) i = rejected (Work.add-cap maximum cost rest i)
  stamp-abstract maximum cost (Exact.invalid preceding name) i = invalid (Work.add-cap maximum cost preceding i) name

  stamp-one : (maximum : Nat) → {A : Set} → (summary : Exact.Summary A) →
    stamp one (abstractSummary maximum summary) ≡ abstractSummary maximum (Exact.stamp 1 summary)
  stamp-one maximum summary = trans
    (λ i → stamp (Work.increment-cap maximum 0 i) (abstractSummary maximum summary)) (stamp-abstract maximum 1 summary)

  bind-abstract : (maximum : Nat) → {A B : Set} → (summary : Exact.Summary A) → (next : A → Exact.Summary B) →
    bind (abstractSummary maximum summary) (λ value → abstractSummary maximum (next value)) ≡
      abstractSummary maximum (Exact.bind summary next)
  bind-abstract maximum (Exact.complete cost value) next = stamp-abstract maximum cost (next value)
  bind-abstract maximum (Exact.rejected cost) next = refl
  bind-abstract maximum (Exact.invalid preceding name) next = refl

  map-abstract : (maximum : Nat) → {A B : Set} → (f : A → B) → (summary : Exact.Summary A) →
    map f (abstractSummary maximum summary) ≡ abstractSummary maximum (Exact.map f summary)
  map-abstract maximum f (Exact.complete cost value) = refl
  map-abstract maximum f (Exact.rejected cost) = refl
  map-abstract maximum f (Exact.invalid preceding name) = refl

  stamp-normal : {maximum : Nat} {A : Set} → (summary : Summary maximum A) → (source : Exact.Summary A) →
    summary ≡ abstractSummary maximum source → stamp one summary ≡ abstractSummary maximum (Exact.stamp 1 source)
  stamp-normal {maximum} summary source law = trans (λ i → stamp one (law i)) (stamp-one maximum source)

  bind-normal : {maximum : Nat} {A B : Set} → (summary : Summary maximum A) → (source : Exact.Summary A) →
    summary ≡ abstractSummary maximum source → (next : A → Summary maximum B) → (source-next : A → Exact.Summary B) →
    ((value : A) → next value ≡ abstractSummary maximum (source-next value)) →
    bind summary next ≡ abstractSummary maximum (Exact.bind source source-next)
  bind-normal {maximum} summary source law next source-next laws =
    trans (λ i → bind (law i) (λ value → laws value i)) (bind-abstract maximum source source-next)

  map-normal : {maximum : Nat} {A B : Set} → (f : A → B) → (summary : Summary maximum A) → (source : Exact.Summary A) →
    summary ≡ abstractSummary maximum source → map f summary ≡ abstractSummary maximum (Exact.map f source)
  map-normal {maximum} f summary source law = trans (λ i → map f (law i)) (map-abstract maximum f source)

clause-summary : (maximum : Nat) → (world : List Bool) → (atoms : List Nat) →
  clauseSummary maximum world atoms ≡ abstractSummary maximum (Exact.clauseSummary world atoms)
clause-summary maximum world [] = refl
clause-summary maximum world (atom ∷ atoms) with P.lookup world atom
... | nothing = refl
... | just (bit , found) = stamp-normal _ _
  (map-normal (λ value → bit and value) (clauseSummary maximum world atoms) (Exact.clauseSummary world atoms)
    (clause-summary maximum world atoms))

region-summary : (maximum : Nat) → (world : List Bool) → (clauses : Region) →
  regionSummary maximum world clauses ≡ abstractSummary maximum (Exact.regionSummary world clauses)
region-summary maximum world [] = refl
region-summary maximum world (atoms ∷ rest) = stamp-normal _ _
  (bind-normal (clauseSummary maximum world atoms) (Exact.clauseSummary world atoms) (clause-summary maximum world atoms)
    (λ head → map (λ tail → head or tail) (regionSummary maximum world rest))
    (λ head → Exact.map (λ tail → head or tail) (Exact.regionSummary world rest))
    (λ head → map-normal (λ tail → head or tail) (regionSummary maximum world rest) (Exact.regionSummary world rest)
      (region-summary maximum world rest)))

private
  choose-summary : (maximum : Nat) → (bits : List Bool) → (l e i : Bool) →
    chooseSummary maximum bits l e i ≡ abstractSummary maximum (Exact.chooseSummary bits l e i)
  choose-summary maximum [] l e i = refl
  choose-summary maximum (_ ∷ _) true e i = refl
  choose-summary maximum (_ ∷ _) false true true = refl
  choose-summary maximum (_ ∷ _) false false i = refl
  choose-summary maximum (_ ∷ _) false true false = refl

pack-summary : (maximum : Nat) → (subject : Operands) →
  packSummary maximum subject ≡ abstractSummary maximum (Exact.packSummary subject)
pack-summary maximum subject = stamp-normal _ _
  (bind-normal (regionSummary maximum world lower) (Exact.regionSummary world lower) (region-summary maximum world lower)
    after-lower source-after-lower λ l →
      bind-normal (regionSummary maximum world extension) (Exact.regionSummary world extension) (region-summary maximum world extension)
        (after-extension l) (source-after-extension l) λ e →
          bind-normal (regionSummary maximum world input) (Exact.regionSummary world input) (region-summary maximum world input)
            (after-input l e) (source-after-input l e) λ i → stamp-normal _ _ (choose-summary maximum bits l e i))
  where
  world = Operands.world subject
  lower = Operands.lower subject
  extension = Operands.extension subject
  input = Operands.input subject
  bits = Operands.bits subject
  after-input : Bool → Bool → Bool → Summary maximum Seal
  after-input = λ l e i → stamp one (chooseSummary maximum bits l e i)
  source-after-input : Bool → Bool → Bool → Exact.Summary Seal
  source-after-input = λ l e i → Exact.stamp 1 (Exact.chooseSummary bits l e i)
  after-extension : Bool → Bool → Summary maximum Seal
  after-extension = λ l e → bind (regionSummary maximum world input) (after-input l e)
  source-after-extension : Bool → Bool → Exact.Summary Seal
  source-after-extension = λ l e → Exact.bind (Exact.regionSummary world input) (source-after-input l e)
  after-lower : Bool → Summary maximum Seal
  after-lower = λ l → bind (regionSummary maximum world extension) (after-extension l)
  source-after-lower : Bool → Exact.Summary Seal
  source-after-lower = λ l → Exact.bind (Exact.regionSummary world extension) (source-after-extension l)

normal-exact : (maximum : Nat) → (subject : Operands) → (budget : Work.Bounded maximum) →
  normalForm maximum subject budget ≡ Exact.normalForm subject (Work.amount budget)
normal-exact maximum subject budget = trans
  (λ i → Exact.outcome subject (dispatch (pack-summary maximum subject i) budget))
  (λ i → Exact.outcome subject (dispatch-exact maximum (Exact.packSummary subject) budget i))

normal-form : (maximum : Nat) → (subject : Operands) → (budget : Work.Bounded maximum) →
  P.erase (P.pack subject (Work.amount budget)) ≡ normalForm maximum subject budget
normal-form maximum subject budget = trans (Exact.normal-form subject (Work.amount budget)) (sym (normal-exact maximum subject budget))

maximum-independent : (first second : Nat) → (subject : Operands) → (budget : Nat) →
  (first-bound : budget ≤ first) → (second-bound : budget ≤ second) →
  normalForm first subject (Work.bounded budget first-bound) ≡ normalForm second subject (Work.bounded budget second-bound)
maximum-independent first second subject budget first-bound second-bound =
  trans (normal-exact first subject (Work.bounded budget first-bound)) (sym (normal-exact second subject (Work.bounded budget second-bound)))

checked-normal-form : {inputCode outputCode : Packet} → (call : CheckedCall inputCode outputCode) →
  (maximum : Nat) → (within : CheckedCall.budget call ≤ maximum) →
  decodeOutcome outputCode ≡ just (normalForm maximum (CheckedCall.subject call) (Work.bounded (CheckedCall.budget call) within))
checked-normal-form call maximum within = trans (accepted-outcome call)
  (λ i → just (normal-form maximum (CheckedCall.subject call) (Work.bounded (CheckedCall.budget call) within) i))

private
  advance-abstract : (maximum cost : Nat) → (prefix : Exact.Prefix) →
    advance (Work.cap maximum cost) (abstractPrefix maximum prefix) ≡ abstractPrefix maximum (Exact.advance cost prefix)
  advance-abstract maximum cost (Exact.clear rest) i = clear (Work.add-cap maximum cost rest i)
  advance-abstract maximum cost (Exact.blocked preceding name) i = blocked (Work.add-cap maximum cost preceding i) name

  advance-one : (maximum : Nat) → (prefix : Exact.Prefix) →
    advance one (abstractPrefix maximum prefix) ≡ abstractPrefix maximum (Exact.advance 1 prefix)
  advance-one maximum prefix = trans
    (λ i → advance (Work.increment-cap maximum 0 i) (abstractPrefix maximum prefix)) (advance-abstract maximum 1 prefix)

  check-abstract : (maximum : Nat) → (ranged : Bool) → (name : Nat) → (prefix : Exact.Prefix) →
    check ranged name (abstractPrefix maximum prefix) ≡ abstractPrefix maximum (Exact.check ranged name prefix)
  check-abstract maximum false name prefix = refl
  check-abstract maximum true name prefix = advance-one maximum prefix

join-abstract : (maximum : Nat) → (left right : Exact.Prefix) →
  join (abstractPrefix maximum left) (abstractPrefix maximum right) ≡ abstractPrefix maximum (Exact.join left right)
join-abstract maximum (Exact.clear cost) right = advance-abstract maximum cost right
join-abstract maximum (Exact.blocked preceding name) right = refl

scan-abstract : (maximum size : Nat) → (events : List Exact.Event) →
  scan maximum size events ≡ abstractPrefix maximum (Exact.scan size events)
scan-abstract maximum size [] = refl
scan-abstract maximum size (Exact.tick ∷ tail) = trans
  (λ i → advance one (scan-abstract maximum size tail i)) (advance-one maximum (Exact.scan size tail))
scan-abstract maximum size (Exact.test name ∷ tail) = trans
  (λ i → check (Exact.inside size name) name (scan-abstract maximum size tail i))
  (check-abstract maximum (Exact.inside size name) name (Exact.scan size tail))

firstBad-abstract : (maximum : Nat) → (subject : Operands) → firstBad maximum subject ≡ abstractPrefix maximum (Exact.firstBad subject)
firstBad-abstract maximum subject = scan-abstract maximum (length (Operands.world subject)) (Exact.events subject)

private
  shape-abstract : (maximum : Nat) → {A : Set} → (summary : Exact.Summary A) →
    shape (abstractSummary maximum summary) ≡ abstractPrefix maximum (Exact.shape summary)
  shape-abstract maximum (Exact.complete _ _) = refl
  shape-abstract maximum (Exact.rejected _) = refl
  shape-abstract maximum (Exact.invalid _ _) = refl

pack-shape : (maximum : Nat) → (subject : Operands) → shape (packSummary maximum subject) ≡ firstBad maximum subject
pack-shape maximum subject = trans (λ i → shape (pack-summary maximum subject i))
  (trans (shape-abstract maximum (Exact.packSummary subject))
    (trans (λ i → abstractPrefix maximum (Exact.pack-shape subject i)) (sym (firstBad-abstract maximum subject))))

firstBad-stable : (maximum : Nat) → (subject : Operands) → (world bits : List Bool) →
  length world ≡ length (Operands.world subject) →
  firstBad maximum (P.operands world (Operands.lower subject) (Operands.extension subject) (Operands.input subject) bits) ≡ firstBad maximum subject
firstBad-stable maximum subject world bits width i = scan maximum (width i) (Exact.events subject)
