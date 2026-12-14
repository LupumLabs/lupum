{-# OPTIONS --safe --cubical #-}

module PayloadEncoding where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Primitive.Cubical using (primTransp; primINeg; i0)
open import Payload

Packet = List (List (List Nat))

map : {A B : Set} → (A → B) → Maybe A → Maybe B
map f nothing = nothing
map f (just value) = just (f value)

bind : {A B : Set} → Maybe A → (A → Maybe B) → Maybe B
bind nothing k = nothing
bind (just value) k = k value

bit : Bool → Nat
bit false = 0
bit true = 1

encodeBits : List Bool → List Nat
encodeBits [] = []
encodeBits (value ∷ rest) = bit value ∷ encodeBits rest

encodeOperands : Operands → Packet
encodeOperands (operands world lower extension input bits) =
  (encodeBits world ∷ []) ∷ lower ∷ extension ∷ input ∷ (encodeBits bits ∷ []) ∷ []

encodeInput : Operands → Nat → Packet
encodeInput subject budget = ((budget ∷ []) ∷ []) ∷ encodeOperands subject

encodeSeal : Seal → Nat
encodeSeal empty-seal = 0
encodeSeal lower-seal = 1
encodeSeal upper-input-seal = 2

encodeOutcome : Outcome → Packet
encodeOutcome (returned (record-value subject tag) remaining) =
  ((0 ∷ encodeSeal tag ∷ remaining ∷ []) ∷ []) ∷ encodeOperands subject
encodeOutcome (refused work-budget remaining) = ((1 ∷ 0 ∷ remaining ∷ []) ∷ []) ∷ []
encodeOutcome (refused (name atom) remaining) = ((1 ∷ 1 ∷ atom ∷ remaining ∷ []) ∷ []) ∷ []
encodeOutcome (refused not-admitted remaining) = ((1 ∷ 2 ∷ remaining ∷ []) ∷ []) ∷ []

readBits : (words : List Nat) → Maybe (Σ (List Bool) (λ bits → encodeBits bits ≡ words))
readBits [] = just ([] , refl)
readBits (0 ∷ rest) = map (λ { (bits , code) → false ∷ bits , λ i → 0 ∷ code i }) (readBits rest)
readBits (1 ∷ rest) = map (λ { (bits , code) → true ∷ bits , λ i → 1 ∷ code i }) (readBits rest)
readBits (_ ∷ _) = nothing

bits-complete : (bits : List Bool) → readBits (encodeBits bits) ≡ just (bits , refl)
bits-complete [] = refl
bits-complete (false ∷ rest) i =
  map (λ { (bits , code) → false ∷ bits , λ j → 0 ∷ code j }) (bits-complete rest i)
bits-complete (true ∷ rest) i =
  map (λ { (bits , code) → true ∷ bits , λ j → 1 ∷ code j }) (bits-complete rest i)

readOperands : (code : Packet) → Maybe (Σ Operands (λ subject → encodeOperands subject ≡ code))
readOperands ((world ∷ []) ∷ lower ∷ extension ∷ input ∷ (bits ∷ []) ∷ []) =
  bind (readBits world) λ { (world , worldCode) →
    map (λ { (bits , bitsCode) → operands world lower extension input bits , λ i →
      (worldCode i ∷ []) ∷ lower ∷ extension ∷ input ∷ (bitsCode i ∷ []) ∷ [] }) (readBits bits) }
readOperands _ = nothing

operands-complete : (subject : Operands) → readOperands (encodeOperands subject) ≡ just (subject , refl)
operands-complete (operands world lower extension input bits) i =
  bind (bits-complete world i) λ { (world , worldCode) →
    map (λ { (bits , bitsCode) → operands world lower extension input bits , λ j →
      (worldCode j ∷ []) ∷ lower ∷ extension ∷ input ∷ (bitsCode j ∷ []) ∷ [] }) (bits-complete bits i) }

readInput : (code : Packet) →
  Maybe (Σ Operands (λ subject → Σ Nat (λ budget → encodeInput subject budget ≡ code)))
readInput (((budget ∷ []) ∷ []) ∷ rest) =
  map (λ { (subject , code) → subject , budget , λ i → ((budget ∷ []) ∷ []) ∷ code i }) (readOperands rest)
readInput _ = nothing

input-complete : (subject : Operands) → (budget : Nat) →
  readInput (encodeInput subject budget) ≡ just (subject , budget , refl)
input-complete subject budget i =
  map (λ { (subject , code) → subject , budget , λ j → ((budget ∷ []) ∷ []) ∷ code j })
    (operands-complete subject i)

decodeInput : Packet → Maybe (Σ Operands (λ _ → Nat))
decodeInput code = map (λ { (subject , budget , _) → subject , budget }) (readInput code)

input-roundtrip : (subject : Operands) → (budget : Nat) →
  decodeInput (encodeInput subject budget) ≡ just (subject , budget)
input-roundtrip subject budget i =
  map (λ { (subject , budget , _) → subject , budget }) (input-complete subject budget i)

decodeOutcome : Packet → Maybe Outcome
decodeOutcome (((0 ∷ 0 ∷ remaining ∷ []) ∷ []) ∷ rest) =
  map (λ pair → returned (record-value (fst pair) empty-seal) remaining) (readOperands rest)
decodeOutcome (((0 ∷ 1 ∷ remaining ∷ []) ∷ []) ∷ rest) =
  map (λ pair → returned (record-value (fst pair) lower-seal) remaining) (readOperands rest)
decodeOutcome (((0 ∷ 2 ∷ remaining ∷ []) ∷ []) ∷ rest) =
  map (λ pair → returned (record-value (fst pair) upper-input-seal) remaining) (readOperands rest)
decodeOutcome (((1 ∷ 0 ∷ remaining ∷ []) ∷ []) ∷ []) = just (refused work-budget remaining)
decodeOutcome (((1 ∷ 1 ∷ atom ∷ remaining ∷ []) ∷ []) ∷ []) = just (refused (name atom) remaining)
decodeOutcome (((1 ∷ 2 ∷ remaining ∷ []) ∷ []) ∷ []) = just (refused not-admitted remaining)
decodeOutcome _ = nothing

outcome-roundtrip : (outcome : Outcome) → decodeOutcome (encodeOutcome outcome) ≡ just outcome
outcome-roundtrip (returned (record-value subject empty-seal) remaining) i =
  map (λ pair → returned (record-value (fst pair) empty-seal) remaining) (operands-complete subject i)
outcome-roundtrip (returned (record-value subject lower-seal) remaining) i =
  map (λ pair → returned (record-value (fst pair) lower-seal) remaining) (operands-complete subject i)
outcome-roundtrip (returned (record-value subject upper-input-seal) remaining) i =
  map (λ pair → returned (record-value (fst pair) upper-input-seal) remaining) (operands-complete subject i)
outcome-roundtrip (refused work-budget remaining) = refl
outcome-roundtrip (refused (name atom) remaining) = refl
outcome-roundtrip (refused not-admitted remaining) = refl

sym : {A : Set} {x y : A} → x ≡ y → y ≡ x
sym p i = p (primINeg i)

trans : {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans {x = x} p q = primTransp (λ i → x ≡ q i) i0 p

just-injective : {A : Set} {left right : A} → just left ≡ just right → left ≡ right
just-injective {A} {left} same i = from (same i)
  where
  from : Maybe A → A
  from nothing = left
  from (just value) = value

input-injective : {left right : Operands} {before after : Nat} →
  encodeInput left before ≡ encodeInput right after →
  (left , before) ≡ (right , after)
input-injective {left} {right} {before} {after} same = just-injective
  (trans (sym (input-roundtrip left before)) (trans (λ i → decodeInput (same i)) (input-roundtrip right after)))

outcome-injective : {left right : Outcome} → encodeOutcome left ≡ encodeOutcome right → left ≡ right
outcome-injective {left} {right} same = just-injective
  (trans (sym (outcome-roundtrip left)) (trans (λ i → decodeOutcome (same i)) (outcome-roundtrip right)))

equalNat : (left right : Nat) → Maybe (left ≡ right)
equalNat zero zero = just refl
equalNat (suc left) (suc right) = map (λ p i → suc (p i)) (equalNat left right)
equalNat _ _ = nothing

equalList : {A : Set} → ((left right : A) → Maybe (left ≡ right)) →
  (left right : List A) → Maybe (left ≡ right)
equalList equal [] [] = just refl
equalList equal (left ∷ rest) (right ∷ tail) = bind (equal left right) λ head →
  map (λ suffix i → head i ∷ suffix i) (equalList equal rest tail)
equalList equal _ _ = nothing

equalPacket : (left right : Packet) → Maybe (left ≡ right)
equalPacket = equalList (equalList (equalList equalNat))

equalNat-refl : (value : Nat) → equalNat value value ≡ just refl
equalNat-refl zero = refl
equalNat-refl (suc value) i = map (λ p j → suc (p j)) (equalNat-refl value i)

equalList-refl : {A : Set} → (equal : (left right : A) → Maybe (left ≡ right)) →
  ((value : A) → equal value value ≡ just refl) →
  (values : List A) → equalList equal values values ≡ just refl
equalList-refl equal same [] = refl
equalList-refl equal same (head ∷ tail) i = bind (same head i) λ first →
  map (λ rest j → first j ∷ rest j) (equalList-refl equal same tail i)

equalPacket-refl : (code : Packet) → equalPacket code code ≡ just refl
equalPacket-refl = equalList-refl (equalList (equalList equalNat))
  (equalList-refl (equalList equalNat) (equalList-refl equalNat equalNat-refl))

record CheckedCall (inputCode outputCode : Packet) : Set where
  constructor checked-call
  field
    subject : Operands
    budget : Nat
    input-code : encodeInput subject budget ≡ inputCode
    output-code : encodeOutcome (erase (pack subject budget)) ≡ outputCode

check : (inputCode outputCode : Packet) → Maybe (CheckedCall inputCode outputCode)
check inputCode outputCode = bind (readInput inputCode) λ { (subject , budget , input) →
  map (checked-call subject budget input) (equalPacket (encodeOutcome (erase (pack subject budget))) outputCode) }

isJust : {A : Set} → Maybe A → Bool
isJust nothing = false
isJust (just _) = true

Truth : Bool → Set
Truth false = Empty
Truth true = ⊤

accepted-value : {A : Set} → (value : Maybe A) → isJust value ≡ true → A
accepted-value (just value) _ = value
accepted-value nothing yes = absurd (primTransp (λ i → Truth (yes (primINeg i))) i0 tt)

accept : (inputCode outputCode : Packet) → isJust (check inputCode outputCode) ≡ true →
  CheckedCall inputCode outputCode
accept inputCode outputCode = accepted-value (check inputCode outputCode)

check-complete : (subject : Operands) → (budget : Nat) →
  isJust (check (encodeInput subject budget) (encodeOutcome (erase (pack subject budget)))) ≡ true
check-complete subject budget = trans (λ i →
  isJust (bind (input-complete subject budget i) λ { (candidate , work , input) →
    map (checked-call candidate work input)
      (equalPacket (encodeOutcome (erase (pack candidate work))) (encodeOutcome (erase (pack subject budget)))) }))
  (λ i → isJust (map (checked-call subject budget refl)
    (equalPacket-refl (encodeOutcome (erase (pack subject budget))) i)))

accepted-outcome : {inputCode outputCode : Packet} → (call : CheckedCall inputCode outputCode) →
  decodeOutcome outputCode ≡ just (erase (pack (CheckedCall.subject call) (CheckedCall.budget call)))
accepted-outcome call = trans (λ i → decodeOutcome (CheckedCall.output-code call (primINeg i)))
  (outcome-roundtrip (erase (pack (CheckedCall.subject call) (CheckedCall.budget call))))

accepted-contract : {inputCode outputCode : Packet} → (call : CheckedCall inputCode outputCode) →
  Contract (CheckedCall.subject call) (CheckedCall.budget call)
    (erase (pack (CheckedCall.subject call) (CheckedCall.budget call)))
accepted-contract call = pack-contract (CheckedCall.subject call) (CheckedCall.budget call)

accepted-remaining : {inputCode outputCode : Packet} → (call : CheckedCall inputCode outputCode) →
  remaining (erase (pack (CheckedCall.subject call) (CheckedCall.budget call))) ≤ CheckedCall.budget call
accepted-remaining call = remaining-bounded (pack (CheckedCall.subject call) (CheckedCall.budget call))
