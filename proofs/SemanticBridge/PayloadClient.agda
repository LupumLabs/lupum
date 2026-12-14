{-# OPTIONS --safe --cubical #-}

module PayloadClient where

open import Agda.Builtin.Bool using (Bool; true)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.List using (List)
open import Agda.Builtin.Maybe using (Maybe; just)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Primitive.Cubical using (primINeg)
open import Payload
open import PayloadEncoding

reworld : List Bool → Operands → Operands
reworld future (operands _ lower extension input bits) = operands future lower extension input bits

advance : List Bool → Outcome → Outcome
advance future (returned value rest) = erase (pack (reworld future (Record.subject value)) rest)
advance _ (refused error rest) = refused error rest

run : Operands → Nat → List Bool → Outcome
run subject budget future = advance future (erase (pack subject budget))

-- A later call is indexed by the actual returned operands and remaining work.
Tail : List Bool → Outcome → Set
Tail future (returned value rest) = Σ Outcome (Contract (reworld future (Record.subject value)) rest)
Tail _ (refused _ _) = ⊤

follow : (future : List Bool) → (first : Outcome) → Tail future first
follow future (returned value rest) =
  erase (pack (reworld future (Record.subject value)) rest) ,
    pack-contract (reworld future (Record.subject value)) rest
follow _ (refused _ _) = tt

erase-tail : (future : List Bool) → (first : Outcome) → Tail future first → Outcome
erase-tail _ (returned _ _) tail = fst tail
erase-tail _ (refused error rest) _ = refused error rest

tail-exact : (future : List Bool) → (first : Outcome) → (tail : Tail future first) →
  erase-tail future first tail ≡ advance future first
tail-exact _ (returned _ _) (_ , proof) = sym (Contract.execution proof)
tail-exact _ (refused _ _) _ = refl

tail-bound : (future : List Bool) → (first : Outcome) → (tail : Tail future first) →
  remaining (erase-tail future first tail) ≤ remaining first
tail-bound _ (returned _ _) (_ , proof) = Contract.remaining-bound proof
tail-bound _ (refused _ rest) _ = ≤refl rest

record ClientRun (subject : Operands) (budget : Nat) (future : List Bool) : Set where
  constructor client-run
  field
    first-outcome : Outcome
    first-contract : Contract subject budget first-outcome
    continuation : Tail future first-outcome

continue : {subject : Operands} {budget : Nat} {first : Outcome} →
  Contract subject budget first → (future : List Bool) → ClientRun subject budget future
continue {first = first} proof future = client-run first proof (follow future first)

client-outcome : {subject : Operands} {budget : Nat} {future : List Bool} →
  ClientRun subject budget future → Outcome
client-outcome {future = future} client =
  erase-tail future (ClientRun.first-outcome client) (ClientRun.continuation client)

client-exact : {subject : Operands} {budget : Nat} {future : List Bool} →
  (client : ClientRun subject budget future) → client-outcome client ≡ run subject budget future
client-exact {future = future} client = trans
  (tail-exact future (ClientRun.first-outcome client) (ClientRun.continuation client))
  (λ i → advance future (Contract.execution (ClientRun.first-contract client) (primINeg i)))

client-bound : {subject : Operands} {budget : Nat} {future : List Bool} →
  (client : ClientRun subject budget future) → remaining (client-outcome client) ≤ budget
client-bound {budget = budget} {future} client =
  ≤trans {remaining (client-outcome client)} {remaining (ClientRun.first-outcome client)} {budget}
    (tail-bound future (ClientRun.first-outcome client) (ClientRun.continuation client))
    (Contract.remaining-bound (ClientRun.first-contract client))

private
  +-assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
  +-assoc zero b c = refl
  +-assoc (suc a) b c i = suc (+-assoc a b c i)

  tail-work : {subject : Operands} {budget : Nat} {first : Outcome} →
    (future : List Bool) → (proof : Contract subject budget first) → (tail : Tail future first) →
    ReturnedCost budget (work subject + work subject) (erase-tail future first tail)
  tail-work {subject} future proof tail with Contract.admission proof
  ... | refused = tt
  ... | returned {remaining = rest} evidence with tail
  ... | refused _ _ , _ = tt
  ... | returned value final , second = trans (Contract.successful-work proof)
    (trans (λ i → work subject + Contract.successful-work second i)
      (sym (+-assoc (work subject) (work subject) final)))

client-work : {subject : Operands} {budget : Nat} {future : List Bool} →
  (client : ClientRun subject budget future) →
  ReturnedCost budget (work subject + work subject) (client-outcome client)
client-work {future = future} client = tail-work future
  (ClientRun.first-contract client) (ClientRun.continuation client)

record EncodedClient {inputCode firstCode : Packet}
  (first : CheckedCall inputCode firstCode) (futureCode : List Nat) (finalCode : Packet) : Set where
  constructor encoded-client
  field
    future : List Bool
    future-code : encodeBits future ≡ futureCode
    continuation : Tail future (erase (pack (CheckedCall.subject first) (CheckedCall.budget first)))
    final-code : encodeOutcome (erase-tail future
      (erase (pack (CheckedCall.subject first) (CheckedCall.budget first))) continuation) ≡ finalCode

encoded-run : {inputCode firstCode finalCode : Packet} {futureCode : List Nat} →
  {first : CheckedCall inputCode firstCode} → (client : EncodedClient first futureCode finalCode) →
  ClientRun (CheckedCall.subject first) (CheckedCall.budget first) (EncodedClient.future client)
encoded-run {first = first} client = client-run
  (erase (pack (CheckedCall.subject first) (CheckedCall.budget first)))
  (accepted-contract first) (EncodedClient.continuation client)

bind-client-output : {inputCode firstCode finalCode : Packet} {futureCode : List Nat} →
  (first : CheckedCall inputCode firstCode) → (future : List Bool) →
  encodeBits future ≡ futureCode →
  encodeOutcome (run (CheckedCall.subject first) (CheckedCall.budget first) future) ≡ finalCode →
  EncodedClient first futureCode finalCode
bind-client-output first future future-code final-code = encoded-client future future-code
  (follow future (erase (pack (CheckedCall.subject first) (CheckedCall.budget first))))
  (trans (λ i → encodeOutcome (tail-exact future
    (erase (pack (CheckedCall.subject first) (CheckedCall.budget first)))
    (follow future (erase (pack (CheckedCall.subject first) (CheckedCall.budget first)))) i)) final-code)

check-client : {inputCode firstCode : Packet} → (first : CheckedCall inputCode firstCode) →
  (futureCode : List Nat) → (finalCode : Packet) → Maybe (EncodedClient first futureCode finalCode)
check-client first futureCode finalCode = bind (readBits futureCode) λ { (future , future-code) →
  map (bind-client-output first future future-code)
    (equalPacket (encodeOutcome (run (CheckedCall.subject first) (CheckedCall.budget first) future)) finalCode) }

accept-client : {inputCode firstCode : Packet} → (first : CheckedCall inputCode firstCode) →
  (futureCode : List Nat) → (finalCode : Packet) → isJust (check-client first futureCode finalCode) ≡ true →
  EncodedClient first futureCode finalCode
accept-client first futureCode finalCode = accepted-value (check-client first futureCode finalCode)

check-client-complete : {inputCode firstCode : Packet} → (first : CheckedCall inputCode firstCode) →
  (future : List Bool) → isJust (check-client first (encodeBits future)
    (encodeOutcome (run (CheckedCall.subject first) (CheckedCall.budget first) future))) ≡ true
check-client-complete first future = trans (λ i →
  isJust (bind (bits-complete future i) λ { (candidate , code) →
    map (bind-client-output first candidate code)
      (equalPacket (encodeOutcome (run (CheckedCall.subject first) (CheckedCall.budget first) candidate))
        (encodeOutcome (run (CheckedCall.subject first) (CheckedCall.budget first) future))) }))
  (λ i → isJust (map (bind-client-output first future refl)
    (equalPacket-refl (encodeOutcome (run (CheckedCall.subject first) (CheckedCall.budget first) future)) i)))

accepted-client-outcome : {inputCode firstCode finalCode : Packet} {futureCode : List Nat} →
  {first : CheckedCall inputCode firstCode} → (client : EncodedClient first futureCode finalCode) →
  decodeOutcome finalCode ≡ just (run (CheckedCall.subject first) (CheckedCall.budget first)
    (EncodedClient.future client))
accepted-client-outcome client = trans
  (λ i → decodeOutcome (EncodedClient.final-code client (primINeg i)))
  (trans (outcome-roundtrip (client-outcome (encoded-run client)))
    (λ i → just (client-exact (encoded-run client) i)))
