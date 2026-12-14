{-# OPTIONS --safe --cubical #-}

module VavComparisonEquations where

open import Agda.Primitive using (Level)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Builtin.Unit using (⊤; tt)
open import Cubical.Transport using (refl; inverse; compose; along)
open import Vav.Target using (Term)
open import Vav.Boolean using (Bool; true; false)
open import VavRewriteSpec
open import VavComparisonSpec

-- Models interpret equation evidence in any small relation closed under these rules.
Relation : Set₁
Relation = {n : Nat} {a b : Term n} {p q : Sequence a b} → Comparison p q → Comparison p q → Set

record Rules (R : Relation) : Set₁ where
  field
    reflexive : {n : Nat} {a b : Term n} {p q : Sequence a b} {w : Comparison p q} → R w w
    symmetric : {n : Nat} {a b : Term n} {p q : Sequence a b} {u v : Comparison p q} →
      R u v → R v u
    transitive : {n : Nat} {a b : Term n} {p q : Sequence a b} {u v w : Comparison p q} →
      R u v → R v w → R u w
    pasting : {n : Nat} {a b : Term n} {p q r : Sequence a b} {u u′ : Comparison p q} {v v′ : Comparison q r} →
      R u u′ → R v v′ → R (paste u v) (paste u′ v′)
    substitution : {n : Nat} {m : Nat} → (σ : Substitution n m) →
      {a b : Term m} {p q : Sequence a b} {u v : Comparison p q} →
      R u v → R (substituted σ u) (substituted σ v)
    context : {n : Nat} {a b : Term n} {p q : Sequence a b} → (c : Context n) →
      {u v : Comparison p q} → R u v → R (under c u) (under c v)
    prefix : {n : Nat} {a b c : Term n} {p q : Sequence b c} → (r : Sequence a b) →
      {u v : Comparison p q} → R u v → R (before r u) (before r v)
    suffix : {n : Nat} {a b c : Term n} {p q : Sequence a b} → (r : Sequence b c) →
      {u v : Comparison p q} → R u v → R (after u r) (after v r)
    left-unit : {n : Nat} {a b : Term n} {p q : Sequence a b} → (w : Comparison p q) →
      R (paste (identity p) w) w
    right-unit : {n : Nat} {a b : Term n} {p q : Sequence a b} → (w : Comparison p q) →
      R (paste w (identity q)) w
    associative : {n : Nat} {a b : Term n} {p q r s : Sequence a b} →
      (u : Comparison p q) → (v : Comparison q r) → (w : Comparison r s) →
      R (paste (paste u v) w) (paste u (paste v w))
    substitution-unit : {n : Nat} {m : Nat} → (σ : Substitution n m) → {a b : Term m} → (p : Sequence a b) →
      R (substituted σ (identity p)) (identity (substitute-sequence σ p))
    substitution-paste : {n : Nat} {m : Nat} → (σ : Substitution n m) →
      {a b : Term m} {p q r : Sequence a b} → (u : Comparison p q) → (v : Comparison q r) →
      R (substituted σ (paste u v)) (paste (substituted σ u) (substituted σ v))
    context-unit : {n : Nat} {a b : Term n} → (c : Context n) → (p : Sequence a b) →
      R (under c (identity p)) (identity (under-sequence c p))
    context-paste : {n : Nat} {a b : Term n} {p q r : Sequence a b} → (c : Context n) →
      (u : Comparison p q) → (v : Comparison q r) →
      R (under c (paste u v)) (paste (under c u) (under c v))
    prefix-unit : {n : Nat} {a b c : Term n} → (r : Sequence a b) → (p : Sequence b c) →
      R (before r (identity p)) (identity (append r p))
    prefix-paste : {n : Nat} {a b c : Term n} {p q r : Sequence b c} → (s : Sequence a b) →
      (u : Comparison p q) → (v : Comparison q r) →
      R (before s (paste u v)) (paste (before s u) (before s v))
    suffix-unit : {n : Nat} {a b c : Term n} → (p : Sequence a b) → (r : Sequence b c) →
      R (after (identity p) r) (identity (append p r))
    suffix-paste : {n : Nat} {a b c : Term n} {p q r : Sequence a b} → (s : Sequence b c) →
      (u : Comparison p q) → (v : Comparison q r) →
      R (after (paste u v) s) (paste (after u s) (after v s))

-- Rule-polymorphic evidence lives one universe above its small relation models.
Equation : {n : Nat} {a b : Term n} {p q : Sequence a b} → Comparison p q → Comparison p q → Set₁
Equation u v = (R : Relation) → Rules R → R u v

reflexive : {n : Nat} {a b : Term n} {p q : Sequence a b} {w : Comparison p q} → Equation w w
reflexive R rules = Rules.reflexive rules

symmetric : {n : Nat} {a b : Term n} {p q : Sequence a b} {u v : Comparison p q} →
  Equation u v → Equation v u
symmetric proof R rules = Rules.symmetric rules (proof R rules)

transitive : {n : Nat} {a b : Term n} {p q : Sequence a b} {u v w : Comparison p q} →
  Equation u v → Equation v w → Equation u w
transitive left right R rules = Rules.transitive rules (left R rules) (right R rules)

pasting : {n : Nat} {a b : Term n} {p q r : Sequence a b} {u u′ : Comparison p q} {v v′ : Comparison q r} →
  Equation u u′ → Equation v v′ → Equation (paste u v) (paste u′ v′)
pasting left right R rules = Rules.pasting rules (left R rules) (right R rules)

substitution : {n : Nat} {m : Nat} → (σ : Substitution n m) →
  {a b : Term m} {p q : Sequence a b} {u v : Comparison p q} →
  Equation u v → Equation (substituted σ u) (substituted σ v)
substitution σ proof R rules = Rules.substitution rules σ (proof R rules)

context : {n : Nat} {a b : Term n} {p q : Sequence a b} → (c : Context n) →
  {u v : Comparison p q} → Equation u v → Equation (under c u) (under c v)
context c proof R rules = Rules.context rules c (proof R rules)

prefix : {n : Nat} {a b c : Term n} {p q : Sequence b c} → (r : Sequence a b) →
  {u v : Comparison p q} → Equation u v → Equation (before r u) (before r v)
prefix r proof R rules = Rules.prefix rules r (proof R rules)

suffix : {n : Nat} {a b c : Term n} {p q : Sequence a b} → (r : Sequence b c) →
  {u v : Comparison p q} → Equation u v → Equation (after u r) (after v r)
suffix r proof R rules = Rules.suffix rules r (proof R rules)

left-unit : {n : Nat} {a b : Term n} {p q : Sequence a b} → (w : Comparison p q) →
  Equation (paste (identity p) w) w
left-unit w R rules = Rules.left-unit rules w

right-unit : {n : Nat} {a b : Term n} {p q : Sequence a b} → (w : Comparison p q) →
  Equation (paste w (identity q)) w
right-unit w R rules = Rules.right-unit rules w

associative : {n : Nat} {a b : Term n} {p q r s : Sequence a b} →
  (u : Comparison p q) → (v : Comparison q r) → (w : Comparison r s) →
  Equation (paste (paste u v) w) (paste u (paste v w))
associative u v w R rules = Rules.associative rules u v w

substitution-unit : {n : Nat} {m : Nat} → (σ : Substitution n m) → {a b : Term m} → (p : Sequence a b) →
  Equation (substituted σ (identity p)) (identity (substitute-sequence σ p))
substitution-unit σ p R rules = Rules.substitution-unit rules σ p

substitution-paste : {n : Nat} {m : Nat} → (σ : Substitution n m) →
  {a b : Term m} {p q r : Sequence a b} → (u : Comparison p q) → (v : Comparison q r) →
  Equation (substituted σ (paste u v)) (paste (substituted σ u) (substituted σ v))
substitution-paste σ u v R rules = Rules.substitution-paste rules σ u v

context-unit : {n : Nat} {a b : Term n} → (c : Context n) → (p : Sequence a b) →
  Equation (under c (identity p)) (identity (under-sequence c p))
context-unit c p R rules = Rules.context-unit rules c p

context-paste : {n : Nat} {a b : Term n} {p q r : Sequence a b} → (c : Context n) →
  (u : Comparison p q) → (v : Comparison q r) →
  Equation (under c (paste u v)) (paste (under c u) (under c v))
context-paste c u v R rules = Rules.context-paste rules c u v

prefix-unit : {n : Nat} {a b c : Term n} → (r : Sequence a b) → (p : Sequence b c) →
  Equation (before r (identity p)) (identity (append r p))
prefix-unit r p R rules = Rules.prefix-unit rules r p

prefix-paste : {n : Nat} {a b c : Term n} {p q r : Sequence b c} → (s : Sequence a b) →
  (u : Comparison p q) → (v : Comparison q r) →
  Equation (before s (paste u v)) (paste (before s u) (before s v))
prefix-paste s u v R rules = Rules.prefix-paste rules s u v

suffix-unit : {n : Nat} {a b c : Term n} → (p : Sequence a b) → (r : Sequence b c) →
  Equation (after (identity p) r) (identity (append p r))
suffix-unit p r R rules = Rules.suffix-unit rules p r

suffix-paste : {n : Nat} {a b c : Term n} {p q r : Sequence a b} → (s : Sequence b c) →
  (u : Comparison p q) → (v : Comparison q r) →
  Equation (after (paste u v) s) (paste (after u s) (after v s))
suffix-paste s u v R rules = Rules.suffix-paste rules s u v

private
  normal-rules : Rules (λ u v → normalize u ≡ normalize v)
  Rules.reflexive normal-rules = refl
  Rules.symmetric normal-rules = inverse
  Rules.transitive normal-rules = compose
  Rules.pasting normal-rules left right i = join (left i) (right i)
  Rules.substitution normal-rules σ proof i = substitute-chain σ (proof i)
  Rules.context normal-rules c proof i = under-chain c (proof i)
  Rules.prefix normal-rules r proof i = before-chain r (proof i)
  Rules.suffix normal-rules r proof i = after-chain r (proof i)
  Rules.left-unit normal-rules = normalized-left-unit
  Rules.right-unit normal-rules = normalized-right-unit
  Rules.associative normal-rules = normalized-assoc
  Rules.substitution-unit normal-rules σ p = refl
  Rules.substitution-paste normal-rules σ u v = substitute-join σ (normalize u) (normalize v)
  Rules.context-unit normal-rules c p = refl
  Rules.context-paste normal-rules c u v = under-join c (normalize u) (normalize v)
  Rules.prefix-unit normal-rules r p = refl
  Rules.prefix-paste normal-rules s u v = before-join s (normalize u) (normalize v)
  Rules.suffix-unit normal-rules p r = refl
  Rules.suffix-paste normal-rules s u v = after-join s (normalize u) (normalize v)

normalize-respects : {n : Nat} {a b : Term n} {p q : Sequence a b} {u v : Comparison p q} →
  Equation u v → normalize u ≡ normalize v
normalize-respects proof = proof (λ u v → normalize u ≡ normalize v) normal-rules

private
  decode-join : {n : Nat} {a b : Term n} {p q r : Sequence a b} →
    (u : Chain p q) → (v : Chain q r) → Equation (paste (decode u) (decode v)) (decode (join u v))
  decode-join stop v = left-unit (decode v)
  decode-join (link atom rest) v = transitive (associative (decode-atom atom) (decode rest) (decode v))
    (pasting reflexive (decode-join rest v))

  decode-substitution : {source target : Nat} → (σ : Substitution source target) →
    {a b : Term target} {p q : Sequence a b} → (w : Chain p q) →
    Equation (substituted σ (decode w)) (decode (substitute-chain σ w))
  decode-substitution σ (stop {a = p}) = substitution-unit σ p
  decode-substitution σ (link atom rest) = transitive (substitution-paste σ (decode-atom atom) (decode rest))
    (pasting reflexive (decode-substitution σ rest))

  decode-context : {n : Nat} → (c : Context n) → {a b : Term n} {p q : Sequence a b} →
    (w : Chain p q) → Equation (under c (decode w)) (decode (under-chain c w))
  decode-context c (stop {a = p}) = context-unit c p
  decode-context c (link atom rest) = transitive (context-paste c (decode-atom atom) (decode rest))
    (pasting reflexive (decode-context c rest))

  decode-prefix : {n : Nat} {a b c : Term n} → (r : Sequence a b) → {p q : Sequence b c} →
    (w : Chain p q) → Equation (before r (decode w)) (decode (before-chain r w))
  decode-prefix r (stop {a = p}) = prefix-unit r p
  decode-prefix r (link atom rest) = transitive (prefix-paste r (decode-atom atom) (decode rest))
    (pasting reflexive (decode-prefix r rest))

  decode-suffix : {n : Nat} {a b c : Term n} → (r : Sequence b c) → {p q : Sequence a b} →
    (w : Chain p q) → Equation (after (decode w) r) (decode (after-chain r w))
  decode-suffix r (stop {a = p}) = suffix-unit p r
  decode-suffix r (link atom rest) = transitive (suffix-paste r (decode-atom atom) (decode rest))
    (pasting reflexive (decode-suffix r rest))

normalization-derivation : {n : Nat} {a b : Term n} {p q : Sequence a b} →
  (w : Comparison p q) → Equation w (decode (normalize w))
normalization-derivation (identity p) = reflexive
normalization-derivation (true-same term) = symmetric (right-unit (true-same term))
normalization-derivation (duplicate-residual c step) = symmetric (right-unit (duplicate-residual c step))
normalization-derivation (erased-condition t step) = symmetric (right-unit (erased-condition t step))
normalization-derivation (independent-branches c left right) = symmetric (right-unit (independent-branches c left right))
normalization-derivation (substituted σ w) = transitive (substitution σ (normalization-derivation w))
  (decode-substitution σ (normalize w))
normalization-derivation (under c w) = transitive (context c (normalization-derivation w))
  (decode-context c (normalize w))
normalization-derivation (before r w) = transitive (prefix r (normalization-derivation w))
  (decode-prefix r (normalize w))
normalization-derivation (after w r) = transitive (suffix r (normalization-derivation w))
  (decode-suffix r (normalize w))
normalization-derivation (paste u v) = transitive (pasting (normalization-derivation u) (normalization-derivation v))
  (decode-join (normalize u) (normalize v))

path-equation : {n : Nat} {a b : Term n} {p q : Sequence a b} {u v : Comparison p q} →
  u ≡ v → Equation u v
path-equation {u = u} equal = along (Equation u) equal reflexive

normal-complete : {n : Nat} {a b : Term n} {p q : Sequence a b} →
  (u v : Comparison p q) → normalize u ≡ normalize v → Equation u v
normal-complete u v equal = transitive (normalization-derivation u)
  (transitive (path-equation (λ i → decode (equal i))) (symmetric (normalization-derivation v)))

factor-respects : {ℓ : Level} {n : Nat} {a b : Term n} {p q : Sequence a b} {B : Set ℓ} →
  (observe : Comparison p q → B) → (factored : Chain p q → B) →
  ((w : Comparison p q) → factored (normalize w) ≡ observe w) →
  {u v : Comparison p q} → Equation u v → observe u ≡ observe v
factor-respects observe factored commutes {u} {v} proof = compose (inverse (commutes u))
  (compose (λ i → factored (normalize-respects proof i)) (commutes v))

-- Descent is an explicit factorization, with pointwise uniqueness.
module Descent {ℓ : Level} {n : Nat} {a b : Term n} {p q : Sequence a b} {B : Set ℓ}
  (observe : Comparison p q → B)
  (respects : {u v : Comparison p q} → Equation u v → observe u ≡ observe v) where

  descend : Chain p q → B
  descend path = observe (decode path)

  factor : (w : Comparison p q) → descend (normalize w) ≡ observe w
  factor w = inverse (respects (normalization-derivation w))

  unique : (other : Chain p q → B) →
    ((w : Comparison p q) → other (normalize w) ≡ observe w) →
    (path : Chain p q) → other path ≡ descend path
  unique other commutes path = compose (λ i → other (inverse (normalize-decode path) i))
    (commutes (decode path))

labels-not-related : {n : Nat} → (term : Term n) →
  Equation (true-same term) (under hole (true-same term)) → Empty
labels-not-related term proof = action-label-retained term (normalize-respects proof)

interchange-not-related : {n : Nat} {a b c : Term n} {p q : Sequence a b} {r s : Sequence b c} →
  (u : Atom p q) → (v : Atom r s) →
  Equation (decode (horizontal-left u v)) (decode (horizontal-right u v)) → Empty
interchange-not-related u v proof = horizontal-orders-distinct u v
  (compose (inverse (normalize-decode (horizontal-left u v)))
    (compose (normalize-respects proof) (normalize-decode (horizontal-right u v))))

private
  tagged-rules : Rules (λ _ _ → Bool)
  Rules.reflexive tagged-rules = true
  Rules.symmetric tagged-rules _ = false
  Rules.transitive tagged-rules _ _ = false
  Rules.pasting tagged-rules _ _ = false
  Rules.substitution tagged-rules _ _ = false
  Rules.context tagged-rules _ _ = false
  Rules.prefix tagged-rules _ _ = false
  Rules.suffix tagged-rules _ _ = false
  Rules.left-unit tagged-rules _ = false
  Rules.right-unit tagged-rules _ = false
  Rules.associative tagged-rules _ _ _ = false
  Rules.substitution-unit tagged-rules _ _ = false
  Rules.substitution-paste tagged-rules _ _ _ = false
  Rules.context-unit tagged-rules _ _ = false
  Rules.context-paste tagged-rules _ _ _ = false
  Rules.prefix-unit tagged-rules _ _ = false
  Rules.prefix-paste tagged-rules _ _ _ = false
  Rules.suffix-unit tagged-rules _ _ = false
  Rules.suffix-paste tagged-rules _ _ _ = false

  distinguish : Bool → Set
  distinguish true = ⊤
  distinguish false = Empty

-- Endpoint completeness does not identify derivation witnesses.
equation-history-distinct : {n : Nat} {a b : Term n} {p q : Sequence a b} →
  (w : Comparison p q) → reflexive {w = w} ≡ transitive reflexive reflexive → Empty
equation-history-distinct w equal = along distinguish (λ i → equal i (λ _ _ → Bool) tagged-rules) tt
