{-# OPTIONS --safe --cubical #-}

module ReservationClient where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (Nat; suc)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Sigma using (fst)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Primitive.Cubical using (primTransp; primINeg; primIMin; i0)
open import Reservation
open import ReservationEncoding

route : {input : State} {out : Outcome} → Contract input out → Maybe Bool
route (allocation chosen _ _) = just chosen
route (refusal _ _) = nothing
route (overflow _ _) = nothing

reindex : {input : State} {before after : Outcome} → before ≡ after →
  Contract input before → Contract input after
reindex {input} same witness = primTransp (λ i → Contract input (same i)) i0 witness

route-reindex : {input : State} {before after : Outcome} →
  (same : before ≡ after) → (witness : Contract input before) →
  route witness ≡ route (reindex same witness)
route-reindex {input} same witness i = route
  (primTransp (λ j → Contract input (same (primIMin i j))) (primINeg i) witness)

at-return : {input : State} → CheckedRun input → Contract input (reserve input)
at-return run = reindex (sym (CheckedRun.execution run)) (CheckedRun.witness run)

-- The handlers retain distinct plan data while performing the same second call.
data Handled (input : State) : Nat → Bool → Set where
  primary : (index : Nat) → CheckedRun input → Handled input index false
  secondary : (index : Nat) → CheckedRun input → Handled input index true

handled-run : {input : State} {index : Nat} {chosen : Bool} → Handled input index chosen → CheckedRun input
handled-run (primary _ run) = run
handled-run (secondary _ run) = run

handled-route : {input : State} {index : Nat} {chosen : Bool} → Handled input index chosen → Bool
handled-route (primary _ _) = false
handled-route (secondary _ _) = true

handled-index : {input : State} {index : Nat} {chosen : Bool} → Handled input index chosen → Nat
handled-index (primary index _) = index
handled-index (secondary index _) = index

handled-index-exact : {input : State} {index : Nat} {chosen : Bool} →
  (run : Handled input index chosen) → handled-index run ≡ index
handled-index-exact (primary _ _) = refl
handled-index-exact (secondary _ _) = refl

dispatch : (chosen : Bool) → (index : Nat) → (input : State) → Admitted input → Handled input index chosen
dispatch false index input valid = primary index (check-reserve input valid)
dispatch true index input valid = secondary index (check-reserve input valid)

Tail : {input : State} {out : Outcome} → Contract input out → Set
Tail (allocation {after = after} {attempt = attempt} {index = index} chosen _ _) =
  Handled (state after (suc attempt)) index chosen
Tail (refusal _ _) = ⊤
Tail (overflow _ _) = ⊤

follow : {input : State} {out : Outcome} → Admitted input →
  (witness : Contract input out) → Tail witness
follow (admitted slots _) (allocation {after = after} {attempt = attempt} {index = index} chosen first counter) =
  dispatch chosen index (state after (suc attempt))
    (admitted (first-output-bounded first slots) counter)
follow _ (refusal _ _) = tt
follow _ (overflow _ _) = tt

erase-tail : {input : State} {out : Outcome} →
  (witness : Contract input out) → Tail witness → Outcome
erase-tail (allocation _ _ _) tail = CheckedRun.outcome (handled-run tail)
erase-tail {out = out} (refusal _ _) _ = out
erase-tail (overflow _ _) _ = panic

tail-route : {input : State} {out : Outcome} →
  (witness : Contract input out) → Tail witness → Maybe Bool
tail-route (allocation _ _ _) tail = just (handled-route tail)
tail-route (refusal _ _) _ = nothing
tail-route (overflow _ _) _ = nothing

tail-route-exact : {input : State} {out : Outcome} →
  (witness : Contract input out) → (tail : Tail witness) → tail-route witness tail ≡ route witness
tail-route-exact (allocation .false _ _) (primary _ _) = refl
tail-route-exact (allocation .true _ _) (secondary _ _) = refl
tail-route-exact (refusal _ _) _ = refl
tail-route-exact (overflow _ _) _ = refl

erase-tail-exact : {input : State} {out : Outcome} →
  (witness : Contract input out) → (tail : Tail witness) →
  erase-tail witness tail ≡ chain out (λ _ s → reserve s)
erase-tail-exact (allocation _ _ _) tail = sym (CheckedRun.execution (handled-run tail))
erase-tail-exact (refusal _ _) _ = refl
erase-tail-exact (overflow _ _) _ = refl

record ClientRun (input : State) : Set where
  constructor client-run
  field
    first-run : CheckedRun input
    continuation : Tail (at-return first-run)

continue : {input : State} → CheckedRun input → ClientRun input
continue run = client-run run (follow (CheckedRun.admission run) (at-return run))

client-outcome : {input : State} → ClientRun input → Outcome
client-outcome run = erase-tail (at-return (ClientRun.first-run run)) (ClientRun.continuation run)

client-route : {input : State} → ClientRun input → Maybe Bool
client-route run = tail-route (at-return (ClientRun.first-run run)) (ClientRun.continuation run)

client-exact : {input : State} → (run : ClientRun input) →
  client-outcome run ≡ chain (reserve input) (λ _ s → reserve s)
client-exact run = erase-tail-exact (at-return (ClientRun.first-run run)) (ClientRun.continuation run)

client-route-exact : {input : State} → (run : ClientRun input) →
  client-route run ≡ route (CheckedRun.witness (ClientRun.first-run run))
client-route-exact run = trans
  (tail-route-exact (at-return (ClientRun.first-run run)) (ClientRun.continuation run))
  (sym (route-reindex (sym (CheckedRun.execution (ClientRun.first-run run)))
    (CheckedRun.witness (ClientRun.first-run run))))

tail-admitted : {input : State} {out : Outcome} → Admitted input →
  (witness : Contract input out) → (tail : Tail witness) → OutcomeAdmitted (erase-tail witness tail)
tail-admitted _ (allocation _ _ _) tail = contract-admitted
  (CheckedRun.admission (handled-run tail)) (CheckedRun.witness (handled-run tail))
tail-admitted valid witness@(refusal _ _) _ = contract-admitted valid witness
tail-admitted _ (overflow _ _) _ = panic-admitted

client-admitted : {input : State} → (run : ClientRun input) → OutcomeAdmitted (client-outcome run)
client-admitted run = tail-admitted (CheckedRun.admission (ClientRun.first-run run))
  (at-return (ClientRun.first-run run)) (ClientRun.continuation run)

record EncodedClient {inputWords firstWords : List Nat}
  (first : EncodedRun inputWords firstWords) (finalWords : List Nat) : Set where
  constructor encoded-client
  field
    continuation : Tail (at-return (EncodedRun.checked first))
    final-code : OutcomeCode finalWords
      (erase-tail (at-return (EncodedRun.checked first)) continuation)

encoded-client-run : {inputWords firstWords finalWords : List Nat}
  {first : EncodedRun inputWords firstWords} → EncodedClient first finalWords →
  ClientRun (EncodedRun.input first)
encoded-client-run {first = first} run =
  client-run (EncodedRun.checked first) (EncodedClient.continuation run)

client-code : {inputWords firstWords : List Nat} → (first : EncodedRun inputWords firstWords) →
  EncodedClient first (encodeOutcome (client-outcome (continue (EncodedRun.checked first))))
client-code first = encoded-client (ClientRun.continuation run)
  (fst (outcome-complete (client-outcome run) (client-admitted run)))
  where
  run = continue (EncodedRun.checked first)

bind-client-output : {inputWords firstWords finalWords : List Nat}
  (first : EncodedRun inputWords firstWords) →
  encodeOutcome (client-outcome (continue (EncodedRun.checked first))) ≡ finalWords →
  EncodedClient first finalWords
bind-client-output first same = encoded-client (EncodedClient.continuation (client-code first))
  (primTransp (λ i → OutcomeCode (same i) (client-outcome (continue (EncodedRun.checked first)))) i0
    (EncodedClient.final-code (client-code first)))

check-client : {inputWords firstWords : List Nat} → (first : EncodedRun inputWords firstWords) →
  (finalWords : List Nat) → Maybe (EncodedClient first finalWords)
check-client first finalWords = map (bind-client-output first)
  (equalWords (encodeOutcome (client-outcome (continue (EncodedRun.checked first)))) finalWords)

accept-client : {inputWords firstWords : List Nat} → (first : EncodedRun inputWords firstWords) →
  (finalWords : List Nat) → isJust (check-client first finalWords) ≡ true → EncodedClient first finalWords
accept-client first finalWords = accepted-value (check-client first finalWords)

check-client-complete : {inputWords firstWords : List Nat} → (first : EncodedRun inputWords firstWords) →
  isJust (check-client first (encodeOutcome (client-outcome (continue (EncodedRun.checked first))))) ≡ true
check-client-complete first i = isJust (map (bind-client-output first)
  (equalWords-refl (encodeOutcome (client-outcome (continue (EncodedRun.checked first)))) i))

encoded-client-exact : {inputWords firstWords finalWords : List Nat}
  {first : EncodedRun inputWords firstWords} → EncodedClient first finalWords →
  decodeOutcome finalWords ≡ just (chain (reserve (EncodedRun.input first)) (λ _ s → reserve s))
encoded-client-exact run = trans (outcome-decoded (EncodedClient.final-code run))
  (λ i → just (client-exact (encoded-client-run run) i))

alternate-run : CheckedRun first
alternate-run = checked (CheckedRun.admission allocation-run)
  (CheckedRun.outcome allocation-run) (CheckedRun.execution allocation-run) alternative-route

primary-observed : client-route (continue allocation-run) ≡ just false
primary-observed = client-route-exact (continue allocation-run)

secondary-observed : client-route (continue alternate-run) ≡ just true
secondary-observed = client-route-exact (continue alternate-run)

routes-distinct : client-route (continue allocation-run) ≡ client-route (continue alternate-run) → Empty
routes-distinct same = false-not-true (just-injective
  (trans (sym primary-observed) (trans same secondary-observed)))

-- Complete return words omit the plan, so they cannot recover every observed route.
no-route-decoder : (decode : List Nat → Maybe Bool) →
  ((run : CheckedRun first) → decode (encodeOutcome (CheckedRun.outcome run)) ≡
    client-route (continue run)) → Empty
no-route-decoder decode recovers = routes-distinct
  (trans (sym (recovers allocation-run)) (recovers alternate-run))
