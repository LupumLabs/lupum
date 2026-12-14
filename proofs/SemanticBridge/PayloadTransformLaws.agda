{-# OPTIONS --safe --cubical #-}

module PayloadTransformLaws where

open import Agda.Builtin.Bool using (Bool)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Primitive.Cubical using (primTransp; i0)
open import Payload using (Empty; absurd; refl; length; regionWork; _≤_; ≤next; Region; Operands; Record;
  Outcome; returned; refused; ReturnedCost)
import Payload
open import PayloadEncoding using (trans; sym; Packet; CheckedCall)
open import PayloadTransform
open import PayloadTransformModel
import PayloadClient as Client
import PayloadTransformEncoding as Encoding

private
  subst : {A : Set} → (P : A → Set) → {x y : A} → x ≡ y → P x → P y
  subst P path = primTransp (λ i → P (path i)) i0

writtenValues : {A : Set} {original : List A} → Buffer original → List A
writtenValues (idle _) = []
writtenValues (wrote value rest) = value ∷ writtenValues rest

written-length : {A : Set} {original : List A} → (buffer : Buffer original) →
  length (writtenValues buffer) ≡ used buffer
written-length (idle _) = refl
written-length (wrote value rest) i = suc (written-length rest i)

written-write : {A : Set} {original : List A} → (value : A) →
  (buffer : Buffer original) → (space : Room buffer) →
  writtenValues (write value buffer space) ≡ writtenValues buffer ++ (value ∷ [])
written-write value (idle []) space = absurd space
written-write value (idle (_ ∷ _)) space = refl
written-write value (wrote old rest) space i = old ∷ written-write value rest space i

buffer-split : {A : Set} {original : List A} → (buffer : Buffer original) →
  contents buffer ≡ writtenValues buffer ++ drop (used buffer) original
buffer-split (idle _) = refl
buffer-split (wrote value rest) i = value ∷ buffer-split rest i

view : {original : Buffers} → State original → Prefix
view (state ends atoms bits) = written (writtenValues ends) (writtenValues atoms) (writtenValues bits)

-- Refusals retain their existing complete-state contract; these laws concern successful returns.
Success : {A : Set} {budget : Nat} → (A → Nat → Set) → Step A budget → Set
Success P (done value rest _) = P value rest
Success P (failed _ _ _ _) = ⊤

private
  success-map : {A : Set} {budget : Nat} {P Q : A → Nat → Set} →
    (out : Step A budget) → ((value : A) → (rest : Nat) → P value rest → Q value rest) →
    Success P out → Success Q out
  success-map (done value rest _) f proof = f value rest proof
  success-map (failed _ _ _ _) f proof = tt

  success-widen : {A : Set} {before after : Nat} {P : A → Nat → Set} →
    (bound : after ≤ before) → (out : Step A after) → Success P out → Success P (widen bound out)
  success-widen bound (done _ _ _) proof = proof
  success-widen bound (failed _ _ _ _) proof = tt

record Produced {original : Buffers} (expected : Prefix) (cost budget : Nat)
  (after : State original) (rest : Nat) : Set where
  constructor produced
  field
    materialization : view after ≡ expected
    work : budget ≡ cost + rest

Spec : {original : Buffers} → (Prefix → Prefix) → Nat → State original →
  (budget : Nat) → Step (State original) budget → Set
Spec effect cost before budget = Success (Produced (effect (view before)) cost budget)

private
  change-spec : {original : Buffers} {first second : Prefix → Prefix} {cost next-cost : Nat}
    {before : State original} {budget : Nat} → (out : Step (State original) budget) →
    ((p : Prefix) → first p ≡ second p) → cost ≡ next-cost →
    Spec first cost before budget out → Spec second next-cost before budget out
  change-spec out effect cost = success-map out λ after rest proof → produced
    (trans (Produced.materialization proof) (effect _))
    (trans (Produced.work proof) (λ i → cost i + rest))

  sequence-laws : {original : Buffers} → (first second : Prefix → Prefix) →
    (first-cost second-cost : Nat) → (before : State original) → (budget : Nat) →
    (out : Step (State original) budget) →
    (k : (middle : State original) → (rest : Nat) → Step (State original) rest) →
    Spec first first-cost before budget out →
    ((middle : State original) → (rest : Nat) → Spec second second-cost middle rest (k middle rest)) →
    Spec (λ p → second (first p)) (first-cost + second-cost) before budget (next out k)
  sequence-laws first second c d before budget (failed _ _ _ _) k first-law second-law = tt
  sequence-laws first second c d before budget (done middle rest bound) k first-law second-law =
    success-widen bound (k middle rest) (success-map (k middle rest)
      (λ after final last → produced
        (trans (Produced.materialization last) (λ i → second (Produced.materialization first-law i)))
        (trans (Produced.work first-law) (trans (λ i → c + Produced.work last i)
          (sym (+assoc c d final))))) (second-law middle rest))

charge-laws : {original : Buffers} → (before : State original) → (budget : Nat) →
  Spec (λ p → p) 1 before budget (charge before budget)
charge-laws before zero = tt
charge-laws before (suc budget) = produced refl refl

copy-laws : {original : List Nat} → (atoms : List Nat) → (before : Buffer original) → (budget : Nat) →
  Success (λ after rest → Σ (writtenValues after ≡ writtenValues before ++ atoms)
    (λ _ → budget ≡ length atoms + rest)) (copy atoms before budget)
copy-laws [] before budget = sym (++identity (writtenValues before)) , refl
copy-laws (_ ∷ _) before zero = tt
copy-laws (atom ∷ atoms) before (suc budget) with room before
... | nothing = tt
... | just space = success-widen (≤next budget) (copy atoms (write atom before space) budget)
  (success-map (copy atoms (write atom before space) budget)
    (λ after rest proof → trans (fst proof)
      (trans (λ i → written-write atom before space i ++ atoms)
        (++assoc (writtenValues before) (atom ∷ []) atoms)) , λ i → suc (snd proof i))
    (copy-laws atoms (write atom before space) budget))

emit-laws : {original : Buffers} → (left right : List Nat) → (before : State original) → (budget : Nat) →
  Spec (appendClause (left ++ right)) (suc (length (left ++ right))) before budget
    (emit left right before budget)
emit-laws left right before zero = tt
emit-laws left right (state ends atoms bits) (suc budget) with room ends
... | nothing = tt
... | just space with copy (left ++ right) atoms budget | copy-laws (left ++ right) atoms budget
... | failed _ _ _ _ | proof = tt
... | done copied rest bound | values , cost = produced
  (λ i → written
    (trans (written-write (used copied) ends space)
      (λ j → writtenValues ends ++ (trans (sym (written-length copied)) (λ k → length (values k)) j ∷ [])) i)
    (values i) (writtenValues bits))
  (λ i → suc (cost i))

copy-lower-laws : {original : Buffers} → (clauses : Region) → (before : State original) → (budget : Nat) →
  Spec (appendRegion clauses) (regionWork clauses) before budget (copy-lower clauses before budget)
copy-lower-laws [] before budget = produced refl refl
copy-lower-laws (clause ∷ rest) before budget = sequence-laws
  (appendClause clause) (appendRegion rest) (suc (length clause)) (regionWork rest)
  before budget (emit clause [] before budget) (copy-lower rest)
  (change-spec (emit clause [] before budget)
    (λ p i → appendClause (++identity clause i) p) (λ i → suc (length (++identity clause i)))
    (emit-laws clause [] before budget))
  (copy-lower-laws rest)

row-laws : {original : Buffers} → (left : List Nat) → (right : Region) →
  (before : State original) → (budget : Nat) →
  Spec (appendRegion (prefix left right)) (regionWork (prefix left right)) before budget
    (row left right before budget)
row-laws left [] before budget = produced refl refl
row-laws left (right ∷ rest) before budget = sequence-laws
  (appendClause (left ++ right)) (appendRegion (prefix left rest))
  (suc (length (left ++ right))) (regionWork (prefix left rest))
  before budget (emit left right before budget) (row left rest)
  (emit-laws left right before budget) (row-laws left rest)

product-laws : {original : Buffers} → (left right : Region) →
  (before : State original) → (budget : Nat) →
  Spec (appendRegion (cartesian left right)) (productWork left right) before budget
    (product left right before budget)
product-laws [] right before budget = produced refl refl
product-laws (left ∷ rest) right before budget = sequence-laws
  (λ p → p) (appendRegion (cartesian (left ∷ rest) right))
  1 (regionWork (prefix left right) + productWork rest right)
  before budget (charge before budget)
  (λ middle remaining → next (row left right middle remaining) (product rest right))
  (charge-laws before budget) λ middle remaining →
    change-spec (next (row left right middle remaining) (product rest right))
      (appendRegion-append (prefix left right) (cartesian rest right)) refl
      (sequence-laws (appendRegion (prefix left right)) (appendRegion (cartesian rest right))
        (regionWork (prefix left right)) (productWork rest right)
        middle remaining (row left right middle remaining) (product rest right)
        (row-laws left right middle remaining) (product-laws rest right))

flip-laws : {original : Buffers} → (values : List Bool) → (before : State original) → (budget : Nat) →
  Spec (appendBits values) (length values) before budget (flip values before budget)
flip-laws [] (state ends atoms bits) budget = produced
  (λ i → written (writtenValues ends) (writtenValues atoms) (sym (++identity (writtenValues bits)) i)) refl
flip-laws (_ ∷ _) before zero = tt
flip-laws (bit ∷ rest) (state ends atoms bits) (suc budget) with room bits
... | nothing = tt
... | just space = success-widen (≤next budget)
  (flip rest (state ends atoms (write (negate bit) bits space)) budget)
  (success-map (flip rest (state ends atoms (write (negate bit) bits space)) budget)
    (λ after remaining proof → produced
      (trans (Produced.materialization proof) (λ i → written (writtenValues ends) (writtenValues atoms)
        (trans (λ j → written-write (negate bit) bits space j ++ flipped rest)
          (++assoc (writtenValues bits) (negate bit ∷ []) (flipped rest)) i)))
      (λ i → suc (Produced.work proof i)))
    (flip-laws rest (state ends atoms (write (negate bit) bits space)) budget))

transform-laws : {original : Buffers} → (source : Record) → (before : State original) → (budget : Nat) →
  Spec (fill (Record.subject source)) (transformWork (Record.subject source)) before budget
    (transform source before budget)
transform-laws source before budget = sequence-laws (λ p → p) (fill subject)
  1 (regionWork lower + (productWork extension input + (length bits + 1)))
  before budget (charge before budget)
  (λ s rest → next (copy-lower lower s rest) λ s rest →
    next (product extension input s rest) λ s rest → next (flip bits s rest) charge)
  (charge-laws before budget) λ s rest →
    change-spec (next (copy-lower lower s rest) λ s rest →
      next (product extension input s rest) λ s rest → next (flip bits s rest) charge)
      (λ p i → appendBits bits (appendRegion-append lower (cartesian extension input) p i)) refl
      (sequence-laws (appendRegion lower) (λ p → appendBits bits (appendRegion (cartesian extension input) p))
        (regionWork lower) (productWork extension input + (length bits + 1))
        s rest (copy-lower lower s rest)
        (λ s rest → next (product extension input s rest) λ s rest → next (flip bits s rest) charge)
        (copy-lower-laws lower s rest) λ s rest →
          sequence-laws (appendRegion (cartesian extension input)) (appendBits bits)
            (productWork extension input) (length bits + 1)
            s rest (product extension input s rest) (λ s rest → next (flip bits s rest) charge)
            (product-laws extension input s rest) λ s rest →
              sequence-laws (appendBits bits) (λ p → p) (length bits) 1
                s rest (flip bits s rest) charge (flip-laws bits s rest) charge-laws)
  where
  subject = Record.subject source
  lower = Operands.lower subject
  extension = Operands.extension subject
  input = Operands.input subject
  bits = Operands.bits subject

expected : Operands → Prefix
expected subject = written (endsFrom 0 (materialized subject))
  (flatten (materialized subject)) (flipped (Operands.bits subject))

private
  initial-view : (original : Buffers) → view (initial original) ≡ written [] [] []
  initial-view (buffers _ _ _) = refl

initial-laws : (source : Record) → (original : Buffers) → (budget : Nat) →
  Success (Produced (expected (Record.subject source)) (transformWork (Record.subject source)) budget)
    (transform source (initial original) budget)
initial-laws source original budget = success-map (transform source (initial original) budget)
  (λ after rest proof → produced (trans (Produced.materialization proof)
    (trans (λ i → fill (Record.subject source) (initial-view original i)) (fill-empty (Record.subject source))))
    (Produced.work proof))
  (transform-laws source (initial original) budget)

storageFor : Prefix → Buffers → Buffers
storageFor (written ends atoms bits) original = buffers
  (ends ++ drop (length ends) (Buffers.ends original))
  (atoms ++ drop (length atoms) (Buffers.atoms original))
  (bits ++ drop (length bits) (Buffers.bits original))

record CompletedOutput (source : Record) (original : Buffers) (cost budget : Nat) (out : Observation) : Set where
  field
    origin-exact : Observation.status out ≡ completed (origin-of source)
    storage-exact : Observation.storage out ≡ storageFor (expected (Record.subject source)) original
    clause-count : Observation.clauses out ≡ length (materialized (Record.subject source))
    atom-count : Observation.atoms out ≡ length (flatten (materialized (Record.subject source)))
    bit-count : Observation.bits out ≡ length (Operands.bits (Record.subject source))
    work : budget ≡ cost + Observation.rest out

OnCompletion : (Observation → Set) → Observation → Set
OnCompletion P out@(observation (completed _) _ _ _ _ _) = P out
OnCompletion P (observation (pack-refused _) _ _ _ _ _) = ⊤
OnCompletion P (observation (transform-refused _) _ _ _ _ _) = ⊤

private
  buffer-stored : {A : Set} {original : List A} → (buffer : Buffer original) →
    contents buffer ≡ writtenValues buffer ++ drop (length (writtenValues buffer)) original
  buffer-stored {original = original} buffer = trans (buffer-split buffer)
    (λ i → writtenValues buffer ++ drop (sym (written-length buffer) i) original)

  completed-output : (source : Record) → (original : Buffers) → (budget : Nat) →
    (out : Step (State original) budget) →
    Success (Produced (expected (Record.subject source)) (transformWork (Record.subject source)) budget) out →
    OnCompletion (CompletedOutput source original (transformWork (Record.subject source)) budget) (observe-step source out)
  completed-output source original budget (failed _ _ _ _) proof = tt
  completed-output source original budget (done (state ends atoms bits) rest bound) proof = record
    { origin-exact = refl
    ; storage-exact = trans (λ i → buffers (buffer-stored ends i) (buffer-stored atoms i) (buffer-stored bits i))
        (λ i → storageFor (Produced.materialization proof i) original)
    ; clause-count = trans (sym (written-length ends))
        (trans (λ i → length (Prefix.ends (Produced.materialization proof i)))
          (endsFrom-length 0 (materialized (Record.subject source))))
    ; atom-count = trans (sym (written-length atoms))
        (λ i → length (Prefix.atoms (Produced.materialization proof i)))
    ; bit-count = trans (sym (written-length bits))
        (trans (λ i → length (Prefix.bits (Produced.materialization proof i)))
          (flipped-length (Operands.bits (Record.subject source))))
    ; work = Produced.work proof }

transform-success : (source : Record) → (original : Buffers) → (budget : Nat) →
  OnCompletion (CompletedOutput source original (transformWork (Record.subject source)) budget)
    (observe-step source (transform source (initial original) budget))
transform-success source original budget = completed-output source original budget
  (transform source (initial original) budget) (initial-laws source original budget)

-- The source index is the actual second return, including its input region and bits.
SuccessfulPipeline : Buffers → Nat → Nat → Outcome → Observation → Set
SuccessfulPipeline original prior-cost budget (returned source _) out =
  OnCompletion (CompletedOutput source original (prior-cost + transformWork (Record.subject source)) budget) out
SuccessfulPipeline original prior-cost budget (refused _ _) out = ⊤

private
  add-prior-work : (source : Record) → (original : Buffers) → (prior-cost budget rest : Nat) →
    budget ≡ prior-cost + rest → (out : Observation) →
    OnCompletion (CompletedOutput source original (transformWork (Record.subject source)) rest) out →
    OnCompletion (CompletedOutput source original (prior-cost + transformWork (Record.subject source)) budget) out
  add-prior-work source original prior-cost budget rest paid out@(observation (completed _) _ _ _ _ _) proof = record
    { origin-exact = CompletedOutput.origin-exact proof
    ; storage-exact = CompletedOutput.storage-exact proof
    ; clause-count = CompletedOutput.clause-count proof
    ; atom-count = CompletedOutput.atom-count proof
    ; bit-count = CompletedOutput.bit-count proof
    ; work = trans paid (trans (λ i → prior-cost + CompletedOutput.work proof i)
        (sym (+assoc prior-cost (transformWork (Record.subject source)) (Observation.rest out)))) }
  add-prior-work source original prior-cost budget rest paid (observation (pack-refused _) _ _ _ _ _) proof = tt
  add-prior-work source original prior-cost budget rest paid (observation (transform-refused _) _ _ _ _ _) proof = tt

  advance-output : (original : Buffers) → (prior-cost budget : Nat) → (packed : Outcome) →
    ReturnedCost budget prior-cost packed → SuccessfulPipeline original prior-cost budget packed (advance original packed)
  advance-output original prior-cost budget (refused _ _) paid = tt
  advance-output original prior-cost budget (returned source rest) paid = add-prior-work source original prior-cost budget rest paid
    (observe-step source (transform source (initial original) rest)) (transform-success source original rest)

continuation-success : {subject : Operands} {budget : Nat} {future : List Bool}
  {client : Client.ClientRun subject budget future} {original : Buffers} → (tail : Continuation client original) →
  SuccessfulPipeline original (Payload.work subject + Payload.work subject) budget
    (Client.client-outcome client) (Continuation.outcome tail)
continuation-success {subject} {budget} {client = client} {original} tail = subst
  (SuccessfulPipeline original (Payload.work subject + Payload.work subject) budget (Client.client-outcome client))
  (sym (Continuation.execution tail))
  (advance-output original (Payload.work subject + Payload.work subject) budget (Client.client-outcome client)
    (Client.client-work client))

DecodedSuccess : Buffers → Nat → Nat → Outcome → Maybe Observation → Set
DecodedSuccess original prior-cost budget packed nothing = Empty
DecodedSuccess original prior-cost budget packed (just out) = SuccessfulPipeline original prior-cost budget packed out

encoded-success : {inputCode firstCode finalCode bufferCode outputCode : Packet} {futureCode : List Nat}
  {first : CheckedCall inputCode firstCode} {client : Client.EncodedClient first futureCode finalCode} →
  (checked : Encoding.EncodedTransform client bufferCode outputCode) →
  DecodedSuccess (Encoding.EncodedTransform.original checked)
    (Payload.work (CheckedCall.subject first) + Payload.work (CheckedCall.subject first)) (CheckedCall.budget first)
    (Client.client-outcome (Client.encoded-run client)) (Encoding.decodeObservation outputCode)
encoded-success {first = first} {client} checked = subst
  (DecodedSuccess (Encoding.EncodedTransform.original checked)
    (Payload.work (CheckedCall.subject first) + Payload.work (CheckedCall.subject first)) (CheckedCall.budget first)
    (Client.client-outcome (Client.encoded-run client)))
  (sym (trans (λ i → Encoding.decodeObservation (sym (Encoding.EncodedTransform.output-code checked) i))
    (Encoding.observation-roundtrip (Continuation.outcome (Encoding.EncodedTransform.continuation checked)))))
  (continuation-success (Encoding.EncodedTransform.continuation checked))
