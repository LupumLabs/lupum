{-# OPTIONS --safe --cubical #-}

module PayloadTransformCompletion where

open import Agda.Builtin.Bool using (Bool)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Primitive.Cubical using (primTransp; i0)
open import Payload using (Empty; absurd; refl; length; regionWork; _≤_; ≤next; ≤trans;
  Region; Operands; Record; Outcome; returned; refused)
import Payload
open import PayloadEncoding using (trans; sym; Packet; CheckedCall)
open import PayloadTransform
open import PayloadTransformModel
open import PayloadTransformLaws
import PayloadClient as Client
import PayloadTransformEncoding as Encoding

private
  subst : {A : Set} → (P : A → Set) → {x y : A} → x ≡ y → P x → P y
  subst P path = primTransp (λ i → P (path i)) i0

  ≤left : (a b : Nat) → a ≤ a + b
  ≤left zero b = tt
  ≤left (suc a) b = ≤left a b

  ≤cancel : (a b c : Nat) → a + b ≤ a + c → b ≤ c
  ≤cancel zero b c proof = proof
  ≤cancel (suc a) b c proof = ≤cancel a b c proof

  append-bound : {A : Set} → (left right : List A) → (capacity : Nat) →
    length (left ++ right) ≤ capacity → length left ≤ capacity
  append-bound left right capacity fit = ≤trans {length left} {length left + length right} {capacity}
    (≤left (length left) (length right))
    (subst (λ n → n ≤ capacity) (length-append left right) fit)

record Fits (prefix : Prefix) (original : Buffers) : Set where
  constructor fits
  field
    ends : length (Prefix.ends prefix) ≤ length (Buffers.ends original)
    atoms : length (Prefix.atoms prefix) ≤ length (Buffers.atoms original)
    bits : length (Prefix.bits prefix) ≤ length (Buffers.bits original)

private
  FitsBack : (Prefix → Prefix) → Set
  FitsBack effect = {original : Buffers} → (before : Prefix) → Fits (effect before) original → Fits before original

  clause-back : (clause : List Nat) → FitsBack (appendClause clause)
  clause-back clause {original} (written ends atoms bits) fit = fits
    (append-bound ends (length (atoms ++ clause) ∷ []) (length (Buffers.ends original)) (Fits.ends fit))
    (append-bound atoms clause (length (Buffers.atoms original)) (Fits.atoms fit)) (Fits.bits fit)

  region-back : (clauses : Region) → FitsBack (appendRegion clauses)
  region-back [] before fit = fit
  region-back (clause ∷ rest) before fit = clause-back clause before
    (region-back rest (appendClause clause before) fit)

  bits-back : (values : List Bool) → FitsBack (appendBits values)
  bits-back values {original} (written ends atoms bits) fit = fits (Fits.ends fit) (Fits.atoms fit)
    (append-bound bits (flipped values) (length (Buffers.bits original)) (Fits.bits fit))

  nothing≠just : {A : Set} {value : A} → nothing ≡ just value → Empty
  nothing≠just path = subst (λ { nothing → ⊤; (just _) → Empty }) path tt

  room-for : {A : Set} {original : List A} → (value : A) → (tail : List A) →
    (buffer : Buffer original) → length (writtenValues buffer ++ (value ∷ tail)) ≤ length original →
    Σ (Room buffer) (λ space → room buffer ≡ just space)
  room-for value tail (idle []) fit = absurd fit
  room-for value tail (idle (_ ∷ _)) fit = tt , refl
  room-for value tail (wrote _ rest) fit = room-for value tail rest fit

Completes : {A : Set} {budget : Nat} → Step A budget → Set
Completes (done _ _ _) = ⊤
Completes (failed _ _ _ _) = Empty

Completion : {original : Buffers} → (Prefix → Prefix) → Nat → State original →
  (budget : Nat) → Step (State original) budget → Set
Completion {original} effect cost before budget out =
  Fits (effect (view before)) original → cost ≤ budget → Completes out

private
  completes-widen : {A : Set} {before after : Nat} → (bound : after ≤ before) →
    (out : Step A after) → Completes out → Completes (widen bound out)
  completes-widen bound (done _ _ _) proof = tt
  completes-widen bound (failed _ _ _ _) proof = absurd proof

  change-completion : {original : Buffers} {first second : Prefix → Prefix} {cost next-cost : Nat}
    {before : State original} {budget : Nat} → (out : Step (State original) budget) →
    ((p : Prefix) → first p ≡ second p) → cost ≡ next-cost →
    Completion first cost before budget out → Completion second next-cost before budget out
  change-completion {original} {cost = cost} {before = before} {budget} out effect charge proof fit work =
    proof (subst (λ p → Fits p original) (sym (effect (view before))) fit)
      (subst (λ n → n ≤ budget) (sym charge) work)

  sequence-complete : {original : Buffers} → (first second : Prefix → Prefix) →
    (c d : Nat) → (before : State original) → (budget : Nat) → (out : Step (State original) budget) →
    (k : (middle : State original) → (rest : Nat) → Step (State original) rest) →
    Spec first c before budget out → FitsBack second → Completion first c before budget out →
    ((middle : State original) → (rest : Nat) → Completion second d middle rest (k middle rest)) →
    Completion (λ p → second (first p)) (c + d) before budget (next out k)
  sequence-complete first second c d before budget (failed _ _ _ _) k law back first-done second-done fit work =
    absurd (first-done (back (first (view before)) fit)
      (≤trans {c} {c + d} {budget} (≤left c d) work))
  sequence-complete {original} first second c d before budget (done middle rest bound)
    k law back first-done second-done fit work = completes-widen bound (k middle rest)
      (second-done middle rest
        (subst (λ p → Fits (second p) original) (sym (Produced.materialization law)) fit)
        (≤cancel c d rest (subst (λ n → c + d ≤ n) (Produced.work law) work)))

charge-complete : {original : Buffers} → (before : State original) → (budget : Nat) →
  Completion (λ p → p) 1 before budget (charge before budget)
charge-complete before zero fit work = absurd work
charge-complete before (suc budget) fit work = tt

copy-complete : {original : List Nat} → (values : List Nat) → (before : Buffer original) → (budget : Nat) →
  length (writtenValues before ++ values) ≤ length original → length values ≤ budget →
  Completes (copy values before budget)
copy-complete [] before budget fit work = tt
copy-complete (_ ∷ _) before zero fit work = absurd work
copy-complete {original} (value ∷ values) before (suc budget) fit work
  with room before | room-for value values before fit
... | nothing | space , path = absurd (nothing≠just path)
... | just space | witness = completes-widen (≤next budget) (copy values (write value before space) budget)
  (copy-complete values (write value before space) budget
    (subst (λ xs → length xs ≤ length original)
      (sym (trans (λ i → written-write value before space i ++ values)
        (++assoc (writtenValues before) (value ∷ []) values))) fit) work)

emit-complete : {original : Buffers} → (left right : List Nat) → (before : State original) → (budget : Nat) →
  Completion (appendClause (left ++ right)) (suc (length (left ++ right))) before budget (emit left right before budget)
emit-complete left right before zero fit work = absurd work
emit-complete left right (state ends atoms bits) (suc budget) fit work
  with room ends | room-for (length (writtenValues atoms ++ (left ++ right))) [] ends (Fits.ends fit)
... | nothing | space , path = absurd (nothing≠just path)
... | just space | witness with copy (left ++ right) atoms budget | copy-complete (left ++ right) atoms budget (Fits.atoms fit) work
... | failed _ _ _ _ | impossible = absurd impossible
... | done _ _ _ | proof = tt

copy-lower-complete : {original : Buffers} → (clauses : Region) → (before : State original) → (budget : Nat) →
  Completion (appendRegion clauses) (regionWork clauses) before budget (copy-lower clauses before budget)
copy-lower-complete [] before budget fit work = tt
copy-lower-complete (clause ∷ rest) before budget = sequence-complete
  (appendClause clause) (appendRegion rest) (suc (length clause)) (regionWork rest)
  before budget (emit clause [] before budget) (copy-lower rest)
  (subst (λ xs → Spec (appendClause xs) (suc (length xs)) before budget (emit clause [] before budget))
    (++identity clause) (emit-laws clause [] before budget))
  (region-back rest)
  (change-completion (emit clause [] before budget)
    (λ p i → appendClause (++identity clause i) p) (λ i → suc (length (++identity clause i)))
    (emit-complete clause [] before budget)) (copy-lower-complete rest)

row-complete : {original : Buffers} → (left : List Nat) → (right : Region) →
  (before : State original) → (budget : Nat) →
  Completion (appendRegion (prefix left right)) (regionWork (prefix left right)) before budget (row left right before budget)
row-complete left [] before budget fit work = tt
row-complete left (right ∷ rest) before budget = sequence-complete
  (appendClause (left ++ right)) (appendRegion (prefix left rest))
  (suc (length (left ++ right))) (regionWork (prefix left rest))
  before budget (emit left right before budget) (row left rest)
  (emit-laws left right before budget) (region-back (prefix left rest))
  (emit-complete left right before budget) (row-complete left rest)

product-complete : {original : Buffers} → (left right : Region) → (before : State original) → (budget : Nat) →
  Completion (appendRegion (cartesian left right)) (productWork left right) before budget (product left right before budget)
product-complete [] right before budget fit work = tt
product-complete (left ∷ rest) right before budget = sequence-complete
  (λ p → p) (appendRegion (cartesian (left ∷ rest) right))
  1 (regionWork (prefix left right) + productWork rest right)
  before budget (charge before budget)
  (λ middle remaining → next (row left right middle remaining) (product rest right))
  (charge-laws before budget) (region-back (cartesian (left ∷ rest) right)) (charge-complete before budget)
  λ middle remaining → change-completion {cost = regionWork (prefix left right) + productWork rest right} (next (row left right middle remaining) (product rest right))
    (appendRegion-append (prefix left right) (cartesian rest right)) refl
    (sequence-complete (appendRegion (prefix left right)) (appendRegion (cartesian rest right))
      (regionWork (prefix left right)) (productWork rest right)
      middle remaining (row left right middle remaining) (product rest right)
      (row-laws left right middle remaining) (region-back (cartesian rest right))
      (row-complete left right middle remaining) (product-complete rest right))

flip-complete : {original : Buffers} → (values : List Bool) → (before : State original) → (budget : Nat) →
  Completion (appendBits values) (length values) before budget (flip values before budget)
flip-complete [] before budget fit work = tt
flip-complete (_ ∷ _) before zero fit work = absurd work
flip-complete {original} (bit ∷ rest) (state ends atoms bits) (suc budget) fit work
  with room bits | room-for (negate bit) (flipped rest) bits (Fits.bits fit)
... | nothing | space , path = absurd (nothing≠just path)
... | just space | witness = completes-widen (≤next budget)
  (flip rest (state ends atoms (write (negate bit) bits space)) budget)
  (flip-complete rest (state ends atoms (write (negate bit) bits space)) budget
    (fits (Fits.ends fit) (Fits.atoms fit)
      (subst (λ xs → length xs ≤ length (Buffers.bits original))
        (sym (trans (λ i → written-write (negate bit) bits space i ++ flipped rest)
          (++assoc (writtenValues bits) (negate bit ∷ []) (flipped rest)))) (Fits.bits fit))) work)

transform-completes : {original : Buffers} → (source : Record) → (before : State original) → (budget : Nat) →
  Completion (fill (Record.subject source)) (transformWork (Record.subject source)) before budget (transform source before budget)
transform-completes source before budget = sequence-complete (λ p → p) (fill subject)
  1 (regionWork lower + (productWork extension input + (length bits + 1)))
  before budget (charge before budget)
  (λ s rest → next (copy-lower lower s rest) λ s rest →
    next (product extension input s rest) λ s rest → next (flip bits s rest) charge)
  (charge-laws before budget) (λ p fit → region-back (materialized subject) p
    (bits-back bits (appendRegion (materialized subject) p) fit)) (charge-complete before budget)
  λ s rest → change-completion {cost = regionWork lower + (productWork extension input + (length bits + 1))} (next (copy-lower lower s rest) λ s rest →
    next (product extension input s rest) λ s rest → next (flip bits s rest) charge)
    (λ p i → appendBits bits (appendRegion-append lower (cartesian extension input) p i)) refl
    (sequence-complete (appendRegion lower) (λ p → appendBits bits (appendRegion (cartesian extension input) p))
      (regionWork lower) (productWork extension input + (length bits + 1))
      s rest (copy-lower lower s rest)
      (λ s rest → next (product extension input s rest) λ s rest → next (flip bits s rest) charge)
      (copy-lower-laws lower s rest)
      (λ p fit → region-back (cartesian extension input) p (bits-back bits (appendRegion (cartesian extension input) p) fit))
      (copy-lower-complete lower s rest) λ s rest →
        sequence-complete (appendRegion (cartesian extension input)) (appendBits bits)
          (productWork extension input) (length bits + 1)
          s rest (product extension input s rest) (λ s rest → next (flip bits s rest) charge)
          (product-laws extension input s rest) (bits-back bits) (product-complete extension input s rest)
          λ s rest → sequence-complete (appendBits bits) (λ p → p) (length bits) 1
            s rest (flip bits s rest) charge (flip-laws bits s rest) (λ p fit → fit)
            (flip-complete bits s rest) charge-complete)
  where
  subject = Record.subject source
  lower = Operands.lower subject
  extension = Operands.extension subject
  input = Operands.input subject
  bits = Operands.bits subject

private
  view-fits : {original : Buffers} → (s : State original) → Fits (view s) original
  view-fits {original} (state ends atoms bits) = fits
    (subst (λ n → n ≤ length (Buffers.ends original)) (sym (written-length ends)) (buffer-bound ends))
    (subst (λ n → n ≤ length (Buffers.atoms original)) (sym (written-length atoms)) (buffer-bound atoms))
    (subst (λ n → n ≤ length (Buffers.bits original)) (sym (written-length bits)) (buffer-bound bits))

-- Together with transform-completes, these are exact resource preconditions.
transform-required : {original : Buffers} → (source : Record) → (before : State original) → (budget : Nat) →
  Completes (transform source before budget) →
  Σ (Fits (fill (Record.subject source) (view before)) original)
    (λ _ → transformWork (Record.subject source) ≤ budget)
transform-required {original} source before budget complete
  with transform source before budget | transform-laws source before budget
... | failed _ _ _ _ | law = absurd complete
... | done after rest bound | law =
  subst (λ p → Fits p original) (Produced.materialization law) (view-fits after) ,
  subst (λ n → transformWork (Record.subject source) ≤ n) (sym (Produced.work law))
    (≤left (transformWork (Record.subject source)) rest)

initial-completes : (source : Record) → (original : Buffers) → (budget : Nat) →
  Fits (expected (Record.subject source)) original → transformWork (Record.subject source) ≤ budget →
  Completes (transform source (initial original) budget)
initial-completes source original@(buffers _ _ _) budget fit work = transform-completes source (initial original) budget
  (subst (λ p → Fits p original) (sym (fill-empty (Record.subject source))) fit) work

private
  require-output : {original : Buffers} {budget : Nat} {P : Observation → Set} → (source : Record) →
    (out : Step (State original) budget) → Completes out →
    OnCompletion P (observe-step source out) → P (observe-step source out)
  require-output source (done _ _ _) complete law = law
  require-output source (failed _ _ _ _) complete law = absurd complete

transform-complete : (source : Record) → (original : Buffers) → (budget : Nat) →
  Fits (expected (Record.subject source)) original → transformWork (Record.subject source) ≤ budget →
  CompletedOutput source original (transformWork (Record.subject source)) budget
    (observe-step source (transform source (initial original) budget))
transform-complete source original budget fit work = require-output source (transform source (initial original) budget)
  (initial-completes source original budget fit work) (transform-success source original budget)

-- Readiness is indexed by the returned record and its actual remaining work.
record Resources (source : Record) (original : Buffers) (budget : Nat) : Set where
  constructor ready
  field
    capacity : Fits (expected (Record.subject source)) original
    work : transformWork (Record.subject source) ≤ budget

Ready : Buffers → Outcome → Set
Ready original (returned source rest) = Resources source original rest
Ready original (refused _ _) = Empty

record PipelineOutput (source : Record) (original : Buffers) (prior-cost budget rest : Nat) (out : Observation) : Set where
  field
    output : CompletedOutput source original (prior-cost + transformWork (Record.subject source)) budget out
    remaining-work : rest ≡ transformWork (Record.subject source) + Observation.rest out

CompletedPipeline : Buffers → Nat → Nat → Outcome → Observation → Set
CompletedPipeline original prior-cost budget (returned source rest) out =
  PipelineOutput source original prior-cost budget rest out
CompletedPipeline original prior-cost budget (refused _ _) out = Empty

private
  advance-complete : (original : Buffers) → (prior-cost budget : Nat) → (packed : Outcome) →
    Ready original packed → SuccessfulPipeline original prior-cost budget packed (advance original packed) →
    CompletedPipeline original prior-cost budget packed (advance original packed)
  advance-complete original prior-cost budget (refused _ _) impossible law = absurd impossible
  advance-complete original prior-cost budget (returned source rest) (ready fit work) law = record
    { output = require-output source (transform source (initial original) rest)
        (initial-completes source original rest fit work) law
    ; remaining-work = CompletedOutput.work (transform-complete source original rest fit work) }

continuation-complete : {subject : Operands} {budget : Nat} {future : List Bool}
  {client : Client.ClientRun subject budget future} {original : Buffers} → (tail : Continuation client original) →
  Ready original (Client.client-outcome client) →
  CompletedPipeline original (Payload.work subject + Payload.work subject) budget
    (Client.client-outcome client) (Continuation.outcome tail)
continuation-complete {subject} {budget} {client = client} {original} tail readiness = subst
  (CompletedPipeline original (Payload.work subject + Payload.work subject) budget (Client.client-outcome client))
  (sym (Continuation.execution tail))
  (advance-complete original (Payload.work subject + Payload.work subject) budget (Client.client-outcome client) readiness
    (subst (SuccessfulPipeline original (Payload.work subject + Payload.work subject) budget (Client.client-outcome client))
      (Continuation.execution tail) (continuation-success tail)))

DecodedCompletion : Buffers → Nat → Nat → Outcome → Maybe Observation → Set
DecodedCompletion original prior-cost budget packed nothing = Empty
DecodedCompletion original prior-cost budget packed (just out) = CompletedPipeline original prior-cost budget packed out

encoded-complete : {inputCode firstCode finalCode bufferCode outputCode : Packet} {futureCode : List Nat}
  {first : CheckedCall inputCode firstCode} {client : Client.EncodedClient first futureCode finalCode} →
  (checked : Encoding.EncodedTransform client bufferCode outputCode) →
  Ready (Encoding.EncodedTransform.original checked) (Client.client-outcome (Client.encoded-run client)) →
  DecodedCompletion (Encoding.EncodedTransform.original checked)
    (Payload.work (CheckedCall.subject first) + Payload.work (CheckedCall.subject first)) (CheckedCall.budget first)
    (Client.client-outcome (Client.encoded-run client)) (Encoding.decodeObservation outputCode)
encoded-complete {first = first} {client} checked readiness = subst
  (DecodedCompletion (Encoding.EncodedTransform.original checked)
    (Payload.work (CheckedCall.subject first) + Payload.work (CheckedCall.subject first)) (CheckedCall.budget first)
    (Client.client-outcome (Client.encoded-run client)))
  (sym (trans (λ i → Encoding.decodeObservation (sym (Encoding.EncodedTransform.output-code checked) i))
    (Encoding.observation-roundtrip (Continuation.outcome (Encoding.EncodedTransform.continuation checked)))))
  (continuation-complete (Encoding.EncodedTransform.continuation checked) readiness)
