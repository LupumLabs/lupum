{-# OPTIONS --safe --cubical #-}

module PayloadTransformEncoding where

open import Agda.Builtin.Bool using (Bool; true)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Sigma using (Σ; _,_; fst)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Primitive.Cubical using (primINeg)
open import Payload using (refl; Seal; empty-seal; lower-seal; upper-input-seal)
import Payload
open import PayloadEncoding
import PayloadClient as Client
open import PayloadTransform hiding (continuation; state)

encodeBuffers : Buffers → Packet
encodeBuffers (buffers ends atoms bits) = (ends ∷ []) ∷ (atoms ∷ []) ∷ (encodeBits bits ∷ []) ∷ []

readBuffers : (code : Packet) → Maybe (Σ Buffers (λ original → encodeBuffers original ≡ code))
readBuffers ((ends ∷ []) ∷ (atoms ∷ []) ∷ (bits ∷ []) ∷ []) =
  map (λ { (values , code) → buffers ends atoms values , λ i →
    (ends ∷ []) ∷ (atoms ∷ []) ∷ (code i ∷ []) ∷ [] }) (readBits bits)
readBuffers _ = nothing

buffers-complete : (original : Buffers) → readBuffers (encodeBuffers original) ≡ just (original , refl)
buffers-complete (buffers ends atoms bits) i =
  map (λ { (values , code) → buffers ends atoms values , λ j →
    (ends ∷ []) ∷ (atoms ∷ []) ∷ (code j ∷ []) ∷ [] }) (bits-complete bits i)

encodeFailure : Failure → Nat
encodeFailure work-budget = 0
encodeFailure clause-capacity = 1
encodeFailure atom-capacity = 2
encodeFailure bit-capacity = 3

readFailure : Nat → Maybe Failure
readFailure 0 = just work-budget
readFailure 1 = just clause-capacity
readFailure 2 = just atom-capacity
readFailure 3 = just bit-capacity
readFailure _ = nothing

failure-roundtrip : (error : Failure) → readFailure (encodeFailure error) ≡ just error
failure-roundtrip work-budget = refl
failure-roundtrip clause-capacity = refl
failure-roundtrip atom-capacity = refl
failure-roundtrip bit-capacity = refl

readSeal : Nat → Maybe Seal
readSeal 0 = just empty-seal
readSeal 1 = just lower-seal
readSeal 2 = just upper-input-seal
readSeal _ = nothing

seal-roundtrip : (tag : Seal) → readSeal (encodeSeal tag) ≡ just tag
seal-roundtrip empty-seal = refl
seal-roundtrip lower-seal = refl
seal-roundtrip upper-input-seal = refl

encodeState : Observation → Packet
encodeState (observation _ storage clauses atoms bits rest) =
  ((clauses ∷ atoms ∷ bits ∷ rest ∷ []) ∷ []) ∷ encodeBuffers storage

readState : Status → Packet → Maybe Observation
readState status (((clauses ∷ atoms ∷ bits ∷ rest ∷ []) ∷ []) ∷ storage) =
  map (λ pair → observation status (fst pair) clauses atoms bits rest) (readBuffers storage)
readState _ _ = nothing

state-roundtrip : (out : Observation) → readState (Observation.status out) (encodeState out) ≡ just out
state-roundtrip (observation status storage clauses atoms bits rest) i =
  map (λ pair → observation status (fst pair) clauses atoms bits rest) (buffers-complete storage i)

encodeObservation : Observation → Packet
encodeObservation out@(observation (completed (origin world lower extension tag)) _ _ _ _ _) =
  ((0 ∷ encodeSeal tag ∷ []) ∷ []) ∷ (encodeBits world ∷ []) ∷ lower ∷ extension ∷ encodeState out
encodeObservation out@(observation (pack-refused Payload.work-budget) _ _ _ _ _) =
  ((1 ∷ 0 ∷ []) ∷ []) ∷ encodeState out
encodeObservation out@(observation (pack-refused (Payload.name atom)) _ _ _ _ _) =
  ((1 ∷ 1 ∷ atom ∷ []) ∷ []) ∷ encodeState out
encodeObservation out@(observation (pack-refused Payload.not-admitted) _ _ _ _ _) =
  ((1 ∷ 2 ∷ []) ∷ []) ∷ encodeState out
encodeObservation out@(observation (transform-refused error) _ _ _ _ _) =
  ((2 ∷ encodeFailure error ∷ []) ∷ []) ∷ encodeState out

decodeObservation : Packet → Maybe Observation
decodeObservation (((0 ∷ tag ∷ []) ∷ []) ∷ (world ∷ []) ∷ lower ∷ extension ∷ state) =
  bind (readSeal tag) λ tag → bind (readBits world) λ world →
    readState (completed (origin (fst world) lower extension tag)) state
decodeObservation (((1 ∷ 0 ∷ []) ∷ []) ∷ state) = readState (pack-refused Payload.work-budget) state
decodeObservation (((1 ∷ 1 ∷ atom ∷ []) ∷ []) ∷ state) = readState (pack-refused (Payload.name atom)) state
decodeObservation (((1 ∷ 2 ∷ []) ∷ []) ∷ state) = readState (pack-refused Payload.not-admitted) state
decodeObservation (((2 ∷ error ∷ []) ∷ []) ∷ state) =
  bind (readFailure error) λ error → readState (transform-refused error) state
decodeObservation _ = nothing

observation-roundtrip : (out : Observation) → decodeObservation (encodeObservation out) ≡ just out
observation-roundtrip out@(observation (completed (origin world lower extension tag)) _ _ _ _ _) =
  trans (λ i → bind (seal-roundtrip tag i) λ tag → bind (bits-complete world i) λ world →
    readState (completed (origin (fst world) lower extension tag)) (encodeState out)) (state-roundtrip out)
observation-roundtrip out@(observation (pack-refused Payload.work-budget) _ _ _ _ _) = state-roundtrip out
observation-roundtrip out@(observation (pack-refused (Payload.name _)) _ _ _ _ _) = state-roundtrip out
observation-roundtrip out@(observation (pack-refused Payload.not-admitted) _ _ _ _ _) = state-roundtrip out
observation-roundtrip out@(observation (transform-refused error) _ _ _ _ _) =
  trans (λ i → bind (failure-roundtrip error i) λ error → readState (transform-refused error) (encodeState out))
    (state-roundtrip out)

observation-injective : {left right : Observation} → encodeObservation left ≡ encodeObservation right → left ≡ right
observation-injective {left} {right} same = just-injective
  (trans (sym (observation-roundtrip left)) (trans (λ i → decodeObservation (same i)) (observation-roundtrip right)))

record EncodedTransform {inputCode firstCode finalCode : Packet} {futureCode : List Nat}
  {first : CheckedCall inputCode firstCode} (client : Client.EncodedClient first futureCode finalCode)
  (bufferCode outputCode : Packet) : Set where
  constructor encoded-transform
  field
    original : Buffers
    buffers-code : encodeBuffers original ≡ bufferCode
    continuation : Continuation (Client.encoded-run client) original
    output-code : encodeObservation (Continuation.outcome continuation) ≡ outputCode

bind-transform-output : {inputCode firstCode finalCode bufferCode outputCode : Packet} {futureCode : List Nat}
  {first : CheckedCall inputCode firstCode} → (client : Client.EncodedClient first futureCode finalCode) →
  (original : Buffers) → encodeBuffers original ≡ bufferCode →
  encodeObservation (Continuation.outcome (continue (Client.encoded-run client) original)) ≡ outputCode →
  EncodedTransform client bufferCode outputCode
bind-transform-output client original buffers-code output-code =
  encoded-transform original buffers-code (continue (Client.encoded-run client) original) output-code

check-transform : {inputCode firstCode finalCode : Packet} {futureCode : List Nat}
  {first : CheckedCall inputCode firstCode} → (client : Client.EncodedClient first futureCode finalCode) →
  (bufferCode outputCode : Packet) → Maybe (EncodedTransform client bufferCode outputCode)
check-transform client bufferCode outputCode = bind (readBuffers bufferCode) λ { (original , code) →
  map (bind-transform-output client original code)
    (equalPacket (encodeObservation (Continuation.outcome (continue (Client.encoded-run client) original))) outputCode) }

accept-transform : {inputCode firstCode finalCode : Packet} {futureCode : List Nat}
  {first : CheckedCall inputCode firstCode} → (client : Client.EncodedClient first futureCode finalCode) →
  (bufferCode outputCode : Packet) → isJust (check-transform client bufferCode outputCode) ≡ true →
  EncodedTransform client bufferCode outputCode
accept-transform client bufferCode outputCode = accepted-value (check-transform client bufferCode outputCode)

check-transform-complete : {inputCode firstCode finalCode : Packet} {futureCode : List Nat}
  {first : CheckedCall inputCode firstCode} → (client : Client.EncodedClient first futureCode finalCode) →
  (original : Buffers) → isJust (check-transform client (encodeBuffers original)
    (encodeObservation (Continuation.outcome (continue (Client.encoded-run client) original)))) ≡ true
check-transform-complete client original = trans (λ i →
  isJust (bind (buffers-complete original i) λ { (candidate , code) →
    map (bind-transform-output client candidate code)
      (equalPacket (encodeObservation (Continuation.outcome (continue (Client.encoded-run client) candidate)))
        (encodeObservation (Continuation.outcome (continue (Client.encoded-run client) original)))) }))
  (λ i → isJust (map (bind-transform-output client original refl)
    (equalPacket-refl (encodeObservation (Continuation.outcome (continue (Client.encoded-run client) original))) i)))

accepted-transform-outcome : {inputCode firstCode finalCode bufferCode outputCode : Packet} {futureCode : List Nat}
  {first : CheckedCall inputCode firstCode} {client : Client.EncodedClient first futureCode finalCode} →
  (checked : EncodedTransform client bufferCode outputCode) → decodeObservation outputCode ≡
    just (run (CheckedCall.subject first) (CheckedCall.budget first) (Client.EncodedClient.future client)
      (EncodedTransform.original checked))
accepted-transform-outcome checked = trans
  (λ i → decodeObservation (EncodedTransform.output-code checked (primINeg i)))
  (trans (observation-roundtrip (Continuation.outcome (EncodedTransform.continuation checked)))
    (λ i → just (continuation-exact (EncodedTransform.continuation checked) i)))
