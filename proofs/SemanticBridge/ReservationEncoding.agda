{-# OPTIONS --safe --cubical #-}

module ReservationEncoding where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (Nat; zero; suc; _<_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Primitive.Cubical using (primTransp; primINeg; i0)
open import Reservation using (State; state; Admitted; admitted;
  Domain; allocated; full; Outcome; returned; panic; CheckedRun; Contract; reserve; check-reserve;
  FirstFree; here; skip; allocation; refusal; overflow;
  length; refl)
open State

data Empty : Set where

absurd : {A : Set} → Empty → A
absurd ()

Truth : Bool → Set
Truth true = ⊤
Truth false = Empty

false-not-true : false ≡ true → Empty
false-not-true p = primTransp (λ i → Truth (p (primINeg i))) i0 tt

sym : {A : Set} {x y : A} → x ≡ y → y ≡ x
sym p i = p (primINeg i)

trans : {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans {x = x} p q = primTransp (λ i → x ≡ q i) i0 p

just-injective : {A : Set} {x y : A} → just x ≡ just y → x ≡ y
just-injective {A} {x} p i = value (p i)
  where
  value : Maybe A → A
  value nothing = x
  value (just a) = a

map : {A B : Set} → (A → B) → Maybe A → Maybe B
map f nothing = nothing
map f (just x) = just (f x)

bind : {A B : Set} → Maybe A → (A → Maybe B) → Maybe B
bind nothing f = nothing
bind (just x) f = f x

truth : (b : Bool) → Maybe (b ≡ true)
truth true = just refl
truth false = nothing

truth-complete : {b : Bool} → b ≡ true → Σ (b ≡ true) (λ p → truth b ≡ just p)
truth-complete {true} _ = refl , refl
truth-complete {false} p = absurd (false-not-true p)

bit : Bool → Nat
bit false = 0
bit true = 1

encodeBits : List Bool → List Nat
encodeBits [] = []
encodeBits (b ∷ rest) = bit b ∷ encodeBits rest

data BitsCode : Nat → List Nat → List Bool → Set where
  empty : {fuel : Nat} → BitsCode fuel [] []
  zero-bit : {fuel : Nat} {words : List Nat} {bits : List Bool} →
    BitsCode fuel words bits → BitsCode (suc fuel) (0 ∷ words) (false ∷ bits)
  one-bit : {fuel : Nat} {words : List Nat} {bits : List Bool} →
    BitsCode fuel words bits → BitsCode (suc fuel) (1 ∷ words) (true ∷ bits)

readBits : (fuel : Nat) (words : List Nat) → Maybe (Σ (List Bool) (BitsCode fuel words))
readBits fuel [] = just ([] , empty)
readBits zero (_ ∷ _) = nothing
readBits (suc fuel) (zero ∷ rest) =
  map (λ { (bits , code) → false ∷ bits , zero-bit code }) (readBits fuel rest)
readBits (suc fuel) (suc zero ∷ rest) =
  map (λ { (bits , code) → true ∷ bits , one-bit code }) (readBits fuel rest)
readBits (suc fuel) (suc (suc _) ∷ _) = nothing

bits-encoded : {fuel : Nat} {words : List Nat} {bits : List Bool} →
  BitsCode fuel words bits → encodeBits bits ≡ words
bits-encoded empty = refl
bits-encoded (zero-bit code) i = 0 ∷ bits-encoded code i
bits-encoded (one-bit code) i = 1 ∷ bits-encoded code i

bits-bounded : {fuel : Nat} {words : List Nat} {bits : List Bool} →
  BitsCode fuel words bits → (length bits < suc fuel) ≡ true
bits-bounded empty = refl
bits-bounded (zero-bit code) = bits-bounded code
bits-bounded (one-bit code) = bits-bounded code

bits-complete : (fuel : Nat) (bits : List Bool) → (length bits < suc fuel) ≡ true →
  Σ (BitsCode fuel (encodeBits bits) bits)
    (λ code → readBits fuel (encodeBits bits) ≡ just (bits , code))
bits-complete fuel [] bound = empty , refl
bits-complete zero (_ ∷ _) bound = absurd (false-not-true bound)
bits-complete (suc fuel) (false ∷ rest) bound with bits-complete fuel rest bound
... | code , read = zero-bit code , λ i →
  map (λ { (bits , proof) → false ∷ bits , zero-bit proof }) (read i)
bits-complete (suc fuel) (true ∷ rest) bound with bits-complete fuel rest bound
... | code , read = one-bit code , λ i →
  map (λ { (bits , proof) → true ∷ bits , one-bit proof }) (read i)

encodeState : State → List Nat
encodeState s = attempts s ∷ encodeBits (occupied s)

data StateCode : List Nat → State → Set where
  state-code : {words : List Nat} {bits : List Bool} {attempt : Nat} →
    BitsCode 1024 words bits → (attempt < 256) ≡ true →
    StateCode (attempt ∷ words) (state bits attempt)

readState : (words : List Nat) → Maybe (Σ State (StateCode words))
readState [] = nothing
readState (attempt ∷ words) = bind (truth (attempt < 256)) (λ counter →
  map (λ { (bits , code) → state bits attempt , state-code code counter }) (readBits 1024 words))

state-encoded : {words : List Nat} {s : State} → StateCode words s → encodeState s ≡ words
state-encoded (state-code {attempt = attempt} code _) i = attempt ∷ bits-encoded code i

state-admitted : {words : List Nat} {s : State} → StateCode words s → Admitted s
state-admitted (state-code code counter) = admitted (bits-bounded code) counter

state-complete : (s : State) → Admitted s →
  Σ (StateCode (encodeState s) s)
    (λ code → readState (encodeState s) ≡ just (s , code))
state-complete (state bits attempt) (admitted slots counter)
  with truth-complete counter | bits-complete 1024 bits slots
... | counter-proof , counter-read | bits-proof , bits-read =
  state-code bits-proof counter-proof , λ i → bind (counter-read i) (λ bounded →
    map (λ { (values , code) → state values attempt , state-code code bounded }) (bits-read i))

encodeOutcome : Outcome → List Nat
encodeOutcome (returned (allocated index) s) = 0 ∷ index ∷ encodeState s
encodeOutcome (returned (full capacity attempt) s) = 1 ∷ capacity ∷ attempt ∷ encodeState s
encodeOutcome panic = 2 ∷ []

data OutcomeCode : List Nat → Outcome → Set where
  allocation-code : {index : Nat} {words : List Nat} {s : State} →
    (index < 1024) ≡ true → StateCode words s →
    OutcomeCode (0 ∷ index ∷ words) (returned (allocated index) s)
  refusal-code : {capacity attempt : Nat} {words : List Nat} {s : State} →
    (capacity < 1025) ≡ true → (attempt < 256) ≡ true → StateCode words s →
    OutcomeCode (1 ∷ capacity ∷ attempt ∷ words) (returned (full capacity attempt) s)
  panic-code : OutcomeCode (2 ∷ []) panic

readOutcome : (words : List Nat) → Maybe (Σ Outcome (OutcomeCode words))
readOutcome (zero ∷ index ∷ words) = bind (truth (index < 1024)) (λ bounded →
  map (λ { (s , code) → returned (allocated index) s , allocation-code bounded code })
    (readState words))
readOutcome (suc zero ∷ capacity ∷ attempt ∷ words) =
  bind (truth (capacity < 1025)) (λ cap → bind (truth (attempt < 256)) (λ counter →
    map (λ { (s , code) → returned (full capacity attempt) s , refusal-code cap counter code })
      (readState words)))
readOutcome (suc (suc zero) ∷ []) = just (panic , panic-code)
readOutcome _ = nothing

outcome-encoded : {words : List Nat} {out : Outcome} →
  OutcomeCode words out → encodeOutcome out ≡ words
outcome-encoded (allocation-code {index} _ code) i = 0 ∷ index ∷ state-encoded code i
outcome-encoded (refusal-code {capacity} {attempt} _ _ code) i =
  1 ∷ capacity ∷ attempt ∷ state-encoded code i
outcome-encoded panic-code = refl

data OutcomeAdmitted : Outcome → Set where
  allocation-admitted : {index : Nat} {s : State} →
    (index < 1024) ≡ true → Admitted s → OutcomeAdmitted (returned (allocated index) s)
  refusal-admitted : {capacity attempt : Nat} {s : State} →
    (capacity < 1025) ≡ true → (attempt < 256) ≡ true → Admitted s →
    OutcomeAdmitted (returned (full capacity attempt) s)
  panic-admitted : OutcomeAdmitted panic

outcome-admitted : {words : List Nat} {out : Outcome} →
  OutcomeCode words out → OutcomeAdmitted out
outcome-admitted (allocation-code bound code) = allocation-admitted bound (state-admitted code)
outcome-admitted (refusal-code cap counter code) = refusal-admitted cap counter (state-admitted code)
outcome-admitted panic-code = panic-admitted

outcome-complete : (out : Outcome) → OutcomeAdmitted out →
  Σ (OutcomeCode (encodeOutcome out) out)
    (λ code → readOutcome (encodeOutcome out) ≡ just (out , code))
outcome-complete _ (allocation-admitted {index} {s} bound valid)
  with truth-complete bound | state-complete s valid
... | index-proof , index-read | state-proof , state-read =
  allocation-code index-proof state-proof , λ i → bind (index-read i) (λ bounded →
    map (λ { (s , code) → returned (allocated index) s , allocation-code bounded code })
      (state-read i))
outcome-complete _ (refusal-admitted {capacity} {attempt} {s} cap counter valid)
  with truth-complete cap | truth-complete counter | state-complete s valid
... | cap-proof , cap-read | counter-proof , counter-read | state-proof , state-read =
  refusal-code cap-proof counter-proof state-proof , λ i →
    bind (cap-read i) (λ cap → bind (counter-read i) (λ counter →
      map (λ { (s , code) → returned (full capacity attempt) s , refusal-code cap counter code })
        (state-read i)))
outcome-complete _ panic-admitted = panic-code , refl

decodeState : List Nat → Maybe State
decodeState words = map fst (readState words)

decodeOutcome : List Nat → Maybe Outcome
decodeOutcome words = map fst (readOutcome words)

state-roundtrip : (s : State) → Admitted s → decodeState (encodeState s) ≡ just s
state-roundtrip s valid i = map fst (snd (state-complete s valid) i)

outcome-roundtrip : (out : Outcome) → OutcomeAdmitted out →
  decodeOutcome (encodeOutcome out) ≡ just out
outcome-roundtrip out valid i = map fst (snd (outcome-complete out valid) i)

state-decoded : {words : List Nat} {s : State} → StateCode words s → decodeState words ≡ just s
state-decoded {s = s} code = trans (λ i → decodeState (sym (state-encoded code) i))
  (state-roundtrip s (state-admitted code))

outcome-decoded : {words : List Nat} {out : Outcome} →
  OutcomeCode words out → decodeOutcome words ≡ just out
outcome-decoded {out = out} code = trans (λ i → decodeOutcome (sym (outcome-encoded code) i))
  (outcome-roundtrip out (outcome-admitted code))

state-encoding-injective : {s t : State} → Admitted s → Admitted t →
  encodeState s ≡ encodeState t → s ≡ t
state-encoding-injective {s} {t} left right same = just-injective
  (trans (sym (state-roundtrip s left))
    (trans (λ i → decodeState (same i)) (state-roundtrip t right)))

outcome-encoding-injective : {out other : Outcome} → OutcomeAdmitted out → OutcomeAdmitted other →
  encodeOutcome out ≡ encodeOutcome other → out ≡ other
outcome-encoding-injective {out} {other} left right same = just-injective
  (trans (sym (outcome-roundtrip out left))
    (trans (λ i → decodeOutcome (same i)) (outcome-roundtrip other right)))

first-index-bounded : {fuel index : Nat} {before after : List Bool} →
  FirstFree before index after → (length before < suc fuel) ≡ true → (index < fuel) ≡ true
first-index-bounded {zero} here bound = absurd (false-not-true bound)
first-index-bounded {suc fuel} here bound = refl
first-index-bounded {zero} (skip first) bound = absurd (false-not-true bound)
first-index-bounded {suc fuel} (skip first) bound = first-index-bounded first bound

first-output-bounded : {fuel index : Nat} {before after : List Bool} →
  FirstFree before index after → (length before < suc fuel) ≡ true →
  (length after < suc fuel) ≡ true
first-output-bounded here bound = bound
first-output-bounded {zero} (skip first) bound = absurd (false-not-true bound)
first-output-bounded {suc fuel} (skip first) bound = first-output-bounded first bound

contract-admitted : {input : State} {out : Outcome} →
  Admitted input → Contract input out → OutcomeAdmitted out
contract-admitted (admitted slots _) (allocation _ first counter) =
  allocation-admitted (first-index-bounded first slots)
    (admitted (first-output-bounded first slots) counter)
contract-admitted (admitted slots _) (refusal _ counter) =
  refusal-admitted slots counter (admitted slots counter)
contract-admitted _ (overflow _ _) = panic-admitted

record EncodedRun (inputWords outputWords : List Nat) : Set where
  constructor encoded-run
  field
    input : State
    checked : CheckedRun input
    input-code : StateCode inputWords input
    output-code : OutcomeCode outputWords (CheckedRun.outcome checked)

encode-checked : {input : State} → (run : CheckedRun input) →
  EncodedRun (encodeState input) (encodeOutcome (CheckedRun.outcome run))
encode-checked {input} run = encoded-run input run
  (fst (state-complete input (CheckedRun.admission run)))
  (fst (outcome-complete (CheckedRun.outcome run)
    (contract-admitted (CheckedRun.admission run) (CheckedRun.witness run))))

encoded-input : {inputWords outputWords : List Nat} → (run : EncodedRun inputWords outputWords) →
  decodeState inputWords ≡ just (EncodedRun.input run)
encoded-input run = state-decoded (EncodedRun.input-code run)

encoded-output : {inputWords outputWords : List Nat} → (run : EncodedRun inputWords outputWords) →
  decodeOutcome outputWords ≡ just (CheckedRun.outcome (EncodedRun.checked run))
encoded-output run = outcome-decoded (EncodedRun.output-code run)

decoded-contract : {inputWords outputWords : List Nat} →
  (run : EncodedRun inputWords outputWords) →
  Contract (EncodedRun.input run) (CheckedRun.outcome (EncodedRun.checked run))
decoded-contract run = CheckedRun.witness (EncodedRun.checked run)

equalNat : (left right : Nat) → Maybe (left ≡ right)
equalNat zero zero = just refl
equalNat (suc left) (suc right) = map (λ p i → suc (p i)) (equalNat left right)
equalNat _ _ = nothing

equalWords : (left right : List Nat) → Maybe (left ≡ right)
equalWords [] [] = just refl
equalWords (left ∷ rest) (right ∷ tail) = bind (equalNat left right) (λ head →
  map (λ suffix i → head i ∷ suffix i) (equalWords rest tail))
equalWords _ _ = nothing

equalNat-refl : (n : Nat) → equalNat n n ≡ just refl
equalNat-refl zero = refl
equalNat-refl (suc n) i = map (λ p j → suc (p j)) (equalNat-refl n i)

equalWords-refl : (words : List Nat) → equalWords words words ≡ just refl
equalWords-refl [] = refl
equalWords-refl (word ∷ rest) i = bind (equalNat-refl word i) (λ head →
  map (λ suffix j → head j ∷ suffix j) (equalWords-refl rest i))

bind-output : {inputWords outputWords : List Nat} {input : State} →
  (run : CheckedRun input) → StateCode inputWords input →
  encodeOutcome (CheckedRun.outcome run) ≡ outputWords → EncodedRun inputWords outputWords
bind-output {input = input} run inputCode same = encoded-run input run inputCode
  (primTransp (λ i → OutcomeCode (same i) (CheckedRun.outcome run)) i0
    (EncodedRun.output-code (encode-checked run)))

check-output : {inputWords : List Nat} → (input : State) → StateCode inputWords input →
  (outputWords : List Nat) → Maybe (EncodedRun inputWords outputWords)
check-output input inputCode outputWords =
  map (bind-output (check-reserve input (state-admitted inputCode)) inputCode)
    (equalWords (encodeOutcome (reserve input)) outputWords)

check-words : (inputWords outputWords : List Nat) → Maybe (EncodedRun inputWords outputWords)
check-words inputWords outputWords = bind (readState inputWords)
  (λ { (input , code) → check-output input code outputWords })

isJust : {A : Set} → Maybe A → Bool
isJust nothing = false
isJust (just _) = true

accepted-value : {A : Set} → (result : Maybe A) → isJust result ≡ true → A
accepted-value nothing yes = absurd (false-not-true yes)
accepted-value (just value) _ = value

accept-words : (inputWords outputWords : List Nat) →
  isJust (check-words inputWords outputWords) ≡ true → EncodedRun inputWords outputWords
accept-words inputWords outputWords = accepted-value (check-words inputWords outputWords)

check-output-complete : {inputWords : List Nat} → (input : State) →
  (code : StateCode inputWords input) →
  isJust (check-output input code (encodeOutcome (reserve input))) ≡ true
check-output-complete input code i =
  isJust (map (bind-output (check-reserve input (state-admitted code)) code)
    (equalWords-refl (encodeOutcome (reserve input)) i))

check-words-complete : (input : State) → Admitted input →
  isJust (check-words (encodeState input) (encodeOutcome (reserve input))) ≡ true
check-words-complete input valid with state-complete input valid
... | code , read = trans
  (λ i → isJust (bind (read i) (λ { (s , proof) → check-output s proof (encodeOutcome (reserve input)) })))
  (check-output-complete input code)
