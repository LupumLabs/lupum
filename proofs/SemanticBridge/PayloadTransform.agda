{-# OPTIONS --safe --cubical #-}

module PayloadTransform where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Payload using (Empty; absurd; refl; length; _≤_; ≤refl; ≤next; ≤trans;
  Region; Operands; Record; Seal; Outcome; returned; refused; remaining)
import Payload
open import PayloadEncoding using (sym; trans)
open import Agda.Primitive.Cubical using (primTransp; i0)
open import PayloadTransformModel using (_++_; negate)
import PayloadClient as Client

private
  subst : {A : Set} → (P : A → Set) → {x y : A} → x ≡ y → P x → P y
  subst P path = primTransp (λ i → P (path i)) i0

-- The index retains the original suffix, including unwritten sentinel values.
data Buffer {A : Set} : List A → Set where
  idle : (original : List A) → Buffer original
  wrote : {old : A} {rest : List A} → A → Buffer rest → Buffer (old ∷ rest)

contents : {A : Set} {original : List A} → Buffer original → List A
contents (idle original) = original
contents (wrote value rest) = value ∷ contents rest

used : {A : Set} {original : List A} → Buffer original → Nat
used (idle _) = zero
used (wrote _ rest) = suc (used rest)

drop : {A : Set} → Nat → List A → List A
drop zero values = values
drop (suc n) [] = []
drop (suc n) (_ ∷ rest) = drop n rest

buffer-length : {A : Set} {original : List A} → (buffer : Buffer original) →
  length (contents buffer) ≡ length original
buffer-length (idle _) = refl
buffer-length (wrote value rest) i = suc (buffer-length rest i)

buffer-bound : {A : Set} {original : List A} → (buffer : Buffer original) →
  used buffer ≤ length original
buffer-bound (idle _) = tt
buffer-bound (wrote _ rest) = buffer-bound rest

buffer-suffix : {A : Set} {original : List A} → (buffer : Buffer original) →
  drop (used buffer) (contents buffer) ≡ drop (used buffer) original
buffer-suffix (idle _) = refl
buffer-suffix (wrote _ rest) = buffer-suffix rest

Room : {A : Set} {original : List A} → Buffer original → Set
Room (idle []) = Empty
Room (idle (_ ∷ _)) = ⊤
Room (wrote _ rest) = Room rest

room : {A : Set} {original : List A} → (buffer : Buffer original) → Maybe (Room buffer)
room (idle []) = nothing
room (idle (_ ∷ _)) = just tt
room (wrote _ rest) = room rest

write : {A : Set} {original : List A} → A → (buffer : Buffer original) → Room buffer → Buffer original
write value (idle []) impossible = absurd impossible
write value (idle (_ ∷ rest)) _ = wrote value (idle rest)
write value (wrote old rest) space = wrote old (write value rest space)

record Buffers : Set where
  constructor buffers
  field
    ends atoms : List Nat
    bits : List Bool

record State (original : Buffers) : Set where
  constructor state
  field
    ends : Buffer (Buffers.ends original)
    atoms : Buffer (Buffers.atoms original)
    bits : Buffer (Buffers.bits original)

initial : (original : Buffers) → State original
initial (buffers ends atoms bits) = state (idle ends) (idle atoms) (idle bits)

data Failure : Set where
  work-budget clause-capacity atom-capacity bit-capacity : Failure

-- Failure retains the same state carrier as success.
data Step (A : Set) (budget : Nat) : Set where
  done : A → (rest : Nat) → rest ≤ budget → Step A budget
  failed : Failure → A → (rest : Nat) → rest ≤ budget → Step A budget

widen : {A : Set} {before after : Nat} → after ≤ before → Step A after → Step A before
widen {before = before} {after} bound (done value rest kept) =
  done value rest (≤trans {rest} {after} {before} kept bound)
widen {before = before} {after} bound (failed error value rest kept) =
  failed error value rest (≤trans {rest} {after} {before} kept bound)

next : {A : Set} {budget : Nat} → Step A budget →
  ((value : A) → (rest : Nat) → Step A rest) → Step A budget
next (done value rest bound) k = widen bound (k value rest)
next (failed error value rest bound) _ = failed error value rest bound

charge : {A : Set} → A → (budget : Nat) → Step A budget
charge value zero = failed work-budget value zero tt
charge value (suc budget) = done value budget (≤next budget)

copy : {original : List Nat} → List Nat → Buffer original → (budget : Nat) → Step (Buffer original) budget
copy [] buffer budget = done buffer budget (≤refl budget)
copy (_ ∷ _) buffer zero = failed work-budget buffer zero tt
copy (atom ∷ rest) buffer (suc budget) with room buffer
... | nothing = failed atom-capacity buffer budget (≤next budget)
... | just space = widen (≤next budget) (copy rest (write atom buffer space) budget)

emit : {original : Buffers} → List Nat → List Nat → State original →
  (budget : Nat) → Step (State original) budget
emit left right s zero = failed work-budget s zero tt
emit left right (state ends atoms bits) (suc budget) with room ends
... | nothing = failed clause-capacity (state ends atoms bits) budget (≤next budget)
... | just space = widen (≤next budget) (finish (copy (left ++ right) atoms budget))
  where
  finish : Step (Buffer _) budget → Step (State _) budget
  finish (done copied rest bound) = done (state (write (used copied) ends space) copied bits) rest bound
  finish (failed error copied rest bound) = failed error (state ends copied bits) rest bound

copy-lower : {original : Buffers} → Region → State original → (budget : Nat) → Step (State original) budget
copy-lower [] s budget = done s budget (≤refl budget)
copy-lower (clause ∷ rest) s budget = next (emit clause [] s budget) (copy-lower rest)

row : {original : Buffers} → List Nat → Region → State original →
  (budget : Nat) → Step (State original) budget
row left [] s budget = done s budget (≤refl budget)
row left (right ∷ rest) s budget = next (emit left right s budget) (row left rest)

product : {original : Buffers} → Region → Region → State original →
  (budget : Nat) → Step (State original) budget
product [] right s budget = done s budget (≤refl budget)
product (left ∷ rest) right s budget = next (charge s budget) λ s rest-work →
  next (row left right s rest-work) (product rest right)

flip : {original : Buffers} → List Bool → State original →
  (budget : Nat) → Step (State original) budget
flip [] s budget = done s budget (≤refl budget)
flip (_ ∷ _) s zero = failed work-budget s zero tt
flip (bit ∷ rest) (state ends atoms bits) (suc budget) with room bits
... | nothing = failed bit-capacity (state ends atoms bits) budget (≤next budget)
... | just space = widen (≤next budget) (flip rest (state ends atoms (write (negate bit) bits space)) budget)

transform : {original : Buffers} → Record → State original → (budget : Nat) → Step (State original) budget
transform source s budget = next (charge s budget) λ s rest →
  next (copy-lower (Operands.lower subject) s rest) λ s rest →
    next (product (Operands.extension subject) (Operands.input subject) s rest) λ s rest →
      next (flip (Operands.bits subject) s rest) charge
  where
  subject = Record.subject source

record Origin : Set where
  constructor origin
  field
    world : List Bool
    lower extension : Region
    tag : Seal

origin-of : Record → Origin
origin-of source = origin (Operands.world subject) (Operands.lower subject)
  (Operands.extension subject) (Record.tag source)
  where
  subject = Record.subject source

data Status : Set where
  completed : Origin → Status
  pack-refused : Payload.Error → Status
  transform-refused : Failure → Status

record Observation : Set where
  constructor observation
  field
    status : Status
    storage : Buffers
    clauses atoms bits rest : Nat

observe-state : {original : Buffers} → Status → State original → Nat → Observation
observe-state status (state ends atoms bits) rest = observation status
  (buffers (contents ends) (contents atoms) (contents bits)) (used ends) (used atoms) (used bits) rest

observe-step : {original : Buffers} {budget : Nat} → Record → Step (State original) budget → Observation
observe-step source (done s rest _) = observe-state (completed (origin-of source)) s rest
observe-step _ (failed error s rest _) = observe-state (transform-refused error) s rest

advance : Buffers → Outcome → Observation
advance original (returned source rest) = observe-step source (transform source (initial original) rest)
advance original (refused error rest) = observe-state (pack-refused error) (initial original) rest

run : Operands → Nat → List Bool → Buffers → Observation
run subject budget future original = advance original (Client.run subject budget future)

record Frame (original : Buffers) (out : Observation) : Set where
  field
    ends-length : length (Buffers.ends (Observation.storage out)) ≡ length (Buffers.ends original)
    atoms-length : length (Buffers.atoms (Observation.storage out)) ≡ length (Buffers.atoms original)
    bits-length : length (Buffers.bits (Observation.storage out)) ≡ length (Buffers.bits original)
    clauses-bound : Observation.clauses out ≤ length (Buffers.ends original)
    atoms-bound : Observation.atoms out ≤ length (Buffers.atoms original)
    bits-bound : Observation.bits out ≤ length (Buffers.bits original)
    ends-suffix : drop (Observation.clauses out) (Buffers.ends (Observation.storage out)) ≡
      drop (Observation.clauses out) (Buffers.ends original)
    atoms-suffix : drop (Observation.atoms out) (Buffers.atoms (Observation.storage out)) ≡
      drop (Observation.atoms out) (Buffers.atoms original)
    bits-suffix : drop (Observation.bits out) (Buffers.bits (Observation.storage out)) ≡
      drop (Observation.bits out) (Buffers.bits original)

state-frame : {original : Buffers} → (status : Status) → (s : State original) → (rest : Nat) →
  Frame original (observe-state status s rest)
state-frame status (state ends atoms bits) rest = record
  { ends-length = buffer-length ends; atoms-length = buffer-length atoms; bits-length = buffer-length bits
  ; clauses-bound = buffer-bound ends; atoms-bound = buffer-bound atoms; bits-bound = buffer-bound bits
  ; ends-suffix = buffer-suffix ends; atoms-suffix = buffer-suffix atoms; bits-suffix = buffer-suffix bits }

step-frame : {original : Buffers} {budget : Nat} → (source : Record) →
  (out : Step (State original) budget) → Frame original (observe-step source out)
step-frame source (done s rest _) = state-frame (completed (origin-of source)) s rest
step-frame _ (failed error s rest _) = state-frame (transform-refused error) s rest

step-bound : {original : Buffers} {budget : Nat} → (source : Record) →
  (out : Step (State original) budget) → Observation.rest (observe-step source out) ≤ budget
step-bound _ (done _ _ bound) = bound
step-bound _ (failed _ _ _ bound) = bound

advance-frame : (original : Buffers) → (packed : Outcome) → Frame original (advance original packed)
advance-frame original (returned source rest) = step-frame source (transform source (initial original) rest)
advance-frame original (refused error rest) = state-frame (pack-refused error) (initial original) rest

advance-bound : (original : Buffers) → (packed : Outcome) → Observation.rest (advance original packed) ≤ remaining packed
advance-bound original (returned source rest) = step-bound source (transform source (initial original) rest)
advance-bound original (refused error rest) = ≤refl rest

record Continuation {subject : Operands} {budget : Nat} {future : List Bool}
  (client : Client.ClientRun subject budget future) (original : Buffers) : Set where
  constructor continuation
  field
    outcome : Observation
    execution : outcome ≡ advance original (Client.client-outcome client)

continue : {subject : Operands} {budget : Nat} {future : List Bool} →
  (client : Client.ClientRun subject budget future) → (original : Buffers) → Continuation client original
continue client original = continuation (advance original (Client.client-outcome client)) refl

continuation-exact : {subject : Operands} {budget : Nat} {future : List Bool}
  {client : Client.ClientRun subject budget future} {original : Buffers} → (tail : Continuation client original) →
  Continuation.outcome tail ≡ run subject budget future original
continuation-exact {client = client} {original} tail = trans (Continuation.execution tail)
  (λ i → advance original (Client.client-exact client i))

continuation-frame : {subject : Operands} {budget : Nat} {future : List Bool}
  {client : Client.ClientRun subject budget future} {original : Buffers} → (tail : Continuation client original) →
  Frame original (Continuation.outcome tail)
continuation-frame {client = client} {original} tail = subst
  (Frame original) (sym (Continuation.execution tail)) (advance-frame original (Client.client-outcome client))

continuation-bound : {subject : Operands} {budget : Nat} {future : List Bool}
  {client : Client.ClientRun subject budget future} {original : Buffers} → (tail : Continuation client original) →
  Observation.rest (Continuation.outcome tail) ≤ budget
continuation-bound {budget = budget} {client = client} {original} tail = subst
  (λ out → Observation.rest out ≤ budget) (sym (Continuation.execution tail))
  (≤trans {Observation.rest (advance original (Client.client-outcome client))}
    {remaining (Client.client-outcome client)} {budget}
    (advance-bound original (Client.client-outcome client)) (Client.client-bound client))
