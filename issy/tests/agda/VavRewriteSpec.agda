{-# OPTIONS --safe --cubical #-}

module VavRewriteSpec where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Vav.Boolean using (Bool; true; false; choose; paths-equal)
open import Vav.Target using (Fin; fzero; fsuc; Term; lit; param; branch; Env; eval; lookup; []; _∷_)
open import Agda.Builtin.Unit using (⊤; tt)
open import Cubical.Transport using (refl; compose; along; inverse)

Substitution : Nat → Nat → Set
Substitution source target = Fin target → Term source

substitute : {source target : Nat} → Substitution source target → Term target → Term source
substitute σ (lit bit) = lit bit
substitute σ (param index) = σ index
substitute σ (branch c t u) = branch (substitute σ c) (substitute σ t) (substitute σ u)

substitute-id : {n : Nat} → (term : Term n) → substitute param term ≡ term
substitute-id (lit bit) = refl
substitute-id (param index) = refl
substitute-id (branch c t u) i = branch (substitute-id c i) (substitute-id t i) (substitute-id u i)

substitute-compose : {a b c : Nat} → (σ : Substitution a b) → (τ : Substitution b c) →
  (term : Term c) → substitute σ (substitute τ term) ≡ substitute (λ index → substitute σ (τ index)) term
substitute-compose σ τ (lit bit) = refl
substitute-compose σ τ (param index) = refl
substitute-compose σ τ (branch c t u) i =
  branch (substitute-compose σ τ c i) (substitute-compose σ τ t i) (substitute-compose σ τ u i)

input-image : {source target : Nat} → Substitution source target → Env source → Env target
input-image {target = zero} σ inputs = []
input-image {target = suc n} σ inputs = eval (σ fzero) inputs ∷ input-image (λ index → σ (fsuc index)) inputs

lookup-image : {source target : Nat} → (σ : Substitution source target) →
  (inputs : Env source) → (index : Fin target) → eval (σ index) inputs ≡ lookup index (input-image σ inputs)
lookup-image σ inputs fzero = refl
lookup-image σ inputs (fsuc index) = lookup-image (λ slot → σ (fsuc slot)) inputs index

eval-substitute : {source target : Nat} → (σ : Substitution source target) →
  (term : Term target) → (inputs : Env source) → eval (substitute σ term) inputs ≡ eval term (input-image σ inputs)
eval-substitute σ (lit bit) inputs = refl
eval-substitute σ (param index) inputs = lookup-image σ inputs index
eval-substitute σ (branch c t u) inputs i =
  choose (eval-substitute σ c inputs i) (eval-substitute σ t inputs i) (eval-substitute σ u inputs i)

data Step {n : Nat} : Term n → Term n → Set where
  select-true : (yes no : Term n) → Step (branch (lit true) yes no) yes
  select-false : (yes no : Term n) → Step (branch (lit false) yes no) no
  same-branches : (condition value : Term n) → Step (branch condition value value) value
  in-condition : {c c′ : Term n} → (yes no : Term n) → Step c c′ →
    Step (branch c yes no) (branch c′ yes no)
  in-yes : {t t′ : Term n} → (condition no : Term n) → Step t t′ →
    Step (branch condition t no) (branch condition t′ no)
  in-no : {t t′ : Term n} → (condition yes : Term n) → Step t t′ →
    Step (branch condition yes t) (branch condition yes t′)

choose-same : (c v : Bool) → choose c v v ≡ v
choose-same true v = refl
choose-same false v = refl

sound : {n : Nat} {source target : Term n} → Step source target →
  (inputs : Env n) → eval source inputs ≡ eval target inputs
sound (select-true yes no) inputs = refl
sound (select-false yes no) inputs = refl
sound (same-branches c v) inputs = choose-same (eval c inputs) (eval v inputs)
sound (in-condition yes no step) inputs i =
  choose (sound step inputs i) (eval yes inputs) (eval no inputs)
sound (in-yes c no step) inputs i =
  choose (eval c inputs) (sound step inputs i) (eval no inputs)
sound (in-no c yes step) inputs i =
  choose (eval c inputs) (eval yes inputs) (sound step inputs i)

substitute-step : {source target : Nat} → (σ : Substitution source target) →
  {a b : Term target} → Step a b → Step (substitute σ a) (substitute σ b)
substitute-step σ (select-true yes no) = select-true (substitute σ yes) (substitute σ no)
substitute-step σ (select-false yes no) = select-false (substitute σ yes) (substitute σ no)
substitute-step σ (same-branches c value) = same-branches (substitute σ c) (substitute σ value)
substitute-step σ (in-condition yes no step) = in-condition (substitute σ yes) (substitute σ no) (substitute-step σ step)
substitute-step σ (in-yes c no step) = in-yes (substitute σ c) (substitute σ no) (substitute-step σ step)
substitute-step σ (in-no c yes step) = in-no (substitute σ c) (substitute σ yes) (substitute-step σ step)

data Sequence {n : Nat} : Term n → Term n → Set where
  done : {term : Term n} → Sequence term term
  next : {source middle target : Term n} → Step source middle →
    Sequence middle target → Sequence source target

sequence-sound : {n : Nat} {source target : Term n} → Sequence source target →
  (inputs : Env n) → eval source inputs ≡ eval target inputs
sequence-sound done inputs = refl
sequence-sound (next step rest) inputs = compose (sound step inputs) (sequence-sound rest inputs)

append : {n : Nat} {a b c : Term n} → Sequence a b → Sequence b c → Sequence a c
append done right = right
append (next step rest) right = next step (append rest right)

append-done : {n : Nat} {a b : Term n} → (path : Sequence a b) → append path done ≡ path
append-done done = refl
append-done (next step rest) i = next step (append-done rest i)

append-assoc : {n : Nat} {a b c d : Term n} →
  (p : Sequence a b) → (q : Sequence b c) → (r : Sequence c d) →
  append (append p q) r ≡ append p (append q r)
append-assoc done q r = refl
append-assoc (next step rest) q r i = next step (append-assoc rest q r i)

substitute-sequence : {source target : Nat} → (σ : Substitution source target) →
  {a b : Term target} → Sequence a b → Sequence (substitute σ a) (substitute σ b)
substitute-sequence σ done = done
substitute-sequence σ (next step rest) = next (substitute-step σ step) (substitute-sequence σ rest)

substitute-append : {source target : Nat} → (σ : Substitution source target) →
  {a b c : Term target} → (p : Sequence a b) → (q : Sequence b c) →
  substitute-sequence σ (append p q) ≡ append (substitute-sequence σ p) (substitute-sequence σ q)
substitute-append σ done q = refl
substitute-append σ (next step rest) q i = next (substitute-step σ step) (substitute-append σ rest q i)

data Context (n : Nat) : Set where
  hole : Context n
  condition-context : Context n → Term n → Term n → Context n
  yes-context : Term n → Context n → Term n → Context n
  no-context : Term n → Term n → Context n → Context n

plug : {n : Nat} → Context n → Term n → Term n
plug hole term = term
plug (condition-context context yes no) term = branch (plug context term) yes no
plug (yes-context c context no) term = branch c (plug context term) no
plug (no-context c yes context) term = branch c yes (plug context term)

compose-context : {n : Nat} → Context n → Context n → Context n
compose-context hole inner = inner
compose-context (condition-context outer yes no) inner = condition-context (compose-context outer inner) yes no
compose-context (yes-context c outer no) inner = yes-context c (compose-context outer inner) no
compose-context (no-context c yes outer) inner = no-context c yes (compose-context outer inner)

plug-compose : {n : Nat} → (outer inner : Context n) → (term : Term n) →
  plug (compose-context outer inner) term ≡ plug outer (plug inner term)
plug-compose hole inner term = refl
plug-compose (condition-context outer yes no) inner term i = branch (plug-compose outer inner term i) yes no
plug-compose (yes-context c outer no) inner term i = branch c (plug-compose outer inner term i) no
plug-compose (no-context c yes outer) inner term i = branch c yes (plug-compose outer inner term i)

under-step : {n : Nat} {a b : Term n} → (context : Context n) →
  Step a b → Step (plug context a) (plug context b)
under-step hole step = step
under-step (condition-context context yes no) step = in-condition yes no (under-step context step)
under-step (yes-context c context no) step = in-yes c no (under-step context step)
under-step (no-context c yes context) step = in-no c yes (under-step context step)

under-sequence : {n : Nat} {a b : Term n} → (context : Context n) →
  Sequence a b → Sequence (plug context a) (plug context b)
under-sequence context done = done
under-sequence context (next step rest) = next (under-step context step) (under-sequence context rest)

under-append : {n : Nat} {a b c : Term n} → (context : Context n) →
  (p : Sequence a b) → (q : Sequence b c) →
  under-sequence context (append p q) ≡ append (under-sequence context p) (under-sequence context q)
under-append context done q = refl
under-append context (next step rest) q i = next (under-step context step) (under-append context rest q i)

true-route : {n : Nat} → (term : Term n) → Sequence (branch (lit true) term term) term
true-route term = next (select-true term term) done

same-route : {n : Nat} → (term : Term n) → Sequence (branch (lit true) term term) term
same-route term = next (same-branches (lit true) term) done

collapse-first : {n : Nat} → (c : Term n) → {t t′ : Term n} → Step t t′ →
  Sequence (branch c t t) t′
collapse-first c {t} step = next (same-branches c t) (next step done)

reduce-copies : {n : Nat} → (c : Term n) → {t t′ : Term n} → Step t t′ →
  Sequence (branch c t t) t′
reduce-copies c {t} {t′} step =
  next (in-yes c t step) (next (in-no c t′ step) (next (same-branches c t′) done))

reduce-condition : {n : Nat} → {c c′ : Term n} → (t : Term n) → Step c c′ →
  Sequence (branch c t t) t
reduce-condition {c′ = c′} t step = next (in-condition t t step) (next (same-branches c′ t) done)

yes-then-no : {n : Nat} → (c : Term n) → {t t′ u u′ : Term n} → Step t t′ → Step u u′ →
  Sequence (branch c t u) (branch c t′ u′)
yes-then-no c {t′ = t′} {u} left right = next (in-yes c u left) (next (in-no c t′ right) done)

no-then-yes : {n : Nat} → (c : Term n) → {t t′ u u′ : Term n} → Step t t′ → Step u u′ →
  Sequence (branch c t u) (branch c t′ u′)
no-then-yes c {t} {u′ = u′} left right = next (in-no c t right) (next (in-yes c u′ left) done)

-- Raw comparison syntax retains generators and pasting history.
data Comparison {n : Nat} : {a b : Term n} → Sequence a b → Sequence a b → Set where
  identity : {a b : Term n} → (p : Sequence a b) → Comparison p p
  true-same : (term : Term n) → Comparison (true-route term) (same-route term)
  duplicate-residual : (c : Term n) → {t t′ : Term n} → (step : Step t t′) →
    Comparison (collapse-first c step) (reduce-copies c step)
  erased-condition : {c c′ : Term n} → (t : Term n) → (step : Step c c′) →
    Comparison (reduce-condition t step) (next (same-branches c t) done)
  independent-branches : (c : Term n) → {t t′ u u′ : Term n} → (left : Step t t′) → (right : Step u u′) →
    Comparison (yes-then-no c left right) (no-then-yes c left right)
  substituted : {m : Nat} → (σ : Substitution n m) → {a b : Term m} → {p q : Sequence a b} →
    Comparison p q → Comparison (substitute-sequence σ p) (substitute-sequence σ q)
  under : {a b : Term n} {p q : Sequence a b} → (context : Context n) →
    Comparison p q → Comparison (under-sequence context p) (under-sequence context q)
  before : {a b c : Term n} {p q : Sequence b c} → (r : Sequence a b) →
    Comparison p q → Comparison (append r p) (append r q)
  after : {a b c : Term n} {p q : Sequence a b} →
    Comparison p q → (r : Sequence b c) → Comparison (append p r) (append q r)
  paste : {a b : Term n} {p q r : Sequence a b} →
    Comparison p q → Comparison q r → Comparison p r

-- Boolean evaluation forgets which comparison generated its path equality.
comparison-sound : {n : Nat} {a b : Term n} {p q : Sequence a b} →
  Comparison p q → (inputs : Env n) → sequence-sound p inputs ≡ sequence-sound q inputs
comparison-sound {p = p} {q = q} witness inputs =
  paths-equal (sequence-sound p inputs) (sequence-sound q inputs)

rule-tag : {n : Nat} {a b : Term n} → Step a b → Bool
rule-tag (select-true yes no) = true
rule-tag (select-false yes no) = false
rule-tag (same-branches c value) = false
rule-tag (in-condition yes no step) = rule-tag step
rule-tag (in-yes c no step) = rule-tag step
rule-tag (in-no c yes step) = rule-tag step

first-tag : {n : Nat} {a b : Term n} → Sequence a b → Bool
first-tag done = false
first-tag (next step rest) = rule-tag step

under-tag : {n : Nat} {a b : Term n} → (context : Context n) → (step : Step a b) →
  rule-tag (under-step context step) ≡ rule-tag step
under-tag hole step = refl
under-tag (condition-context context yes no) step = under-tag context step
under-tag (yes-context c context no) step = under-tag context step
under-tag (no-context c yes context) step = under-tag context step

data Empty : Set where

private
  distinguish : Bool → Set
  distinguish true = ⊤
  distinguish false = Empty

  true-not-false : true ≡ false → Empty
  true-not-false path = along distinguish path tt

routes-distinct : {n : Nat} → (term : Term n) → true-route term ≡ same-route term → Empty
routes-distinct term path = true-not-false (λ i → first-tag (path i))

context-routes-distinct : {n : Nat} → (context : Context n) → (term : Term n) →
  under-sequence context (true-route term) ≡ under-sequence context (same-route term) → Empty
context-routes-distinct context term path = true-not-false
  (compose (inverse (under-tag context (select-true term term)))
    (compose (λ i → first-tag (path i)) (under-tag context (same-branches (lit true) term))))

context-comparison : {n : Nat} → (context : Context n) → (term : Term n) →
  Comparison (under-sequence context (true-route term)) (under-sequence context (same-route term))
context-comparison context term = under context (true-same term)

substitution-comparison : {source target : Nat} → (σ : Substitution source target) → (term : Term target) →
  Comparison (substitute-sequence σ (true-route term)) (substitute-sequence σ (same-route term))
substitution-comparison σ term = true-same (substitute σ term)

private
  primitive-comparison : {n : Nat} {a b : Term n} {p q : Sequence a b} → Comparison p q → Bool
  primitive-comparison (identity p) = false
  primitive-comparison (true-same term) = true
  primitive-comparison (duplicate-residual c step) = false
  primitive-comparison (erased-condition t step) = false
  primitive-comparison (independent-branches c left right) = false
  primitive-comparison (substituted σ witness) = false
  primitive-comparison (under context witness) = false
  primitive-comparison (before path witness) = false
  primitive-comparison (after witness path) = false
  primitive-comparison (paste left right) = false

comparison-history-distinct : {n : Nat} → (term : Term n) →
  true-same term ≡ paste (identity (true-route term)) (true-same term) → Empty
comparison-history-distinct term path = true-not-false (λ i → primitive-comparison (path i))

comparison-history-erased : {n : Nat} → (term : Term n) → (inputs : Env n) →
  comparison-sound (true-same term) inputs ≡
  comparison-sound (paste (identity (true-route term)) (true-same term)) inputs
comparison-history-erased term inputs = refl

substitution-routes-distinct : {source target : Nat} → (σ : Substitution source target) → (term : Term target) →
  substitute-sequence σ (true-route term) ≡ substitute-sequence σ (same-route term) → Empty
substitution-routes-distinct σ term = routes-distinct (substitute σ term)
