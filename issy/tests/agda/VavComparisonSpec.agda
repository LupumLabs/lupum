{-# OPTIONS --safe --cubical #-}

module VavComparisonSpec where

open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Builtin.Unit using (⊤; tt)
open import Vav.Target using (Term; branch; lit)
open import Vav.Boolean using (Bool; true; false)
open import Cubical.Transport using (refl; compose; along)
open import VavRewriteSpec

-- Lists enforce boundaries and retain generator order.
data Route {A : Set} (Edge : A → A → Set) : A → A → Set where
  stop : {a : A} → Route Edge a a
  link : {a b c : A} → Edge a b → Route Edge b c → Route Edge a c

join : {A : Set} {Edge : A → A → Set} {a b c : A} →
  Route Edge a b → Route Edge b c → Route Edge a c
join stop right = right
join (link edge rest) right = link edge (join rest right)

join-stop : {A : Set} {Edge : A → A → Set} {a b : A} →
  (path : Route Edge a b) → join path stop ≡ path
join-stop stop = refl
join-stop (link edge rest) i = link edge (join-stop rest i)

join-assoc : {A : Set} {Edge : A → A → Set} {a b c d : A} →
  (p : Route Edge a b) → (q : Route Edge b c) → (r : Route Edge c d) →
  join (join p q) r ≡ join p (join q r)
join-assoc stop q r = refl
join-assoc (link edge rest) q r i = link edge (join-assoc rest q r i)

map-route : {A B : Set} {E : A → A → Set} {F : B → B → Set} →
  (objects : A → B) → ({a b : A} → E a b → F (objects a) (objects b)) →
  {a b : A} → Route E a b → Route F (objects a) (objects b)
map-route objects edges stop = stop
map-route objects edges (link edge rest) = link (edges edge) (map-route objects edges rest)

map-join : {A B : Set} {E : A → A → Set} {F : B → B → Set} →
  (objects : A → B) → (edges : {a b : A} → E a b → F (objects a) (objects b)) →
  {a b c : A} → (p : Route E a b) → (q : Route E b c) →
  map-route {F = F} objects edges (join p q) ≡
    join (map-route {F = F} objects edges p) (map-route {F = F} objects edges q)
map-join objects edges stop q = refl
map-join {F = F} objects edges (link edge rest) q i = link (edges edge) (map-join {F = F} objects edges rest q i)

-- Actions label atoms. Their own composition equations are not imposed here.
data Atom {n : Nat} : {a b : Term n} → Sequence a b → Sequence a b → Set where
  root : (term : Term n) → Atom (true-route term) (same-route term)
  duplicate : (c : Term n) → {t t′ : Term n} → (step : Step t t′) →
    Atom (collapse-first c step) (reduce-copies c step)
  erase-condition : {c c′ : Term n} → (t : Term n) → (step : Step c c′) →
    Atom (reduce-condition t step) (next (same-branches c t) done)
  exchange : (c : Term n) → {t t′ u u′ : Term n} → (left : Step t t′) → (right : Step u u′) →
    Atom (yes-then-no c left right) (no-then-yes c left right)
  substituted-atom : {m : Nat} → (σ : Substitution n m) →
    {a b : Term m} {p q : Sequence a b} → Atom p q →
    Atom (substitute-sequence σ p) (substitute-sequence σ q)
  under-atom : {a b : Term n} {p q : Sequence a b} → (context : Context n) → Atom p q →
    Atom (under-sequence context p) (under-sequence context q)
  before-atom : {a b c : Term n} {p q : Sequence b c} → (r : Sequence a b) → Atom p q →
    Atom (append r p) (append r q)
  after-atom : {a b c : Term n} {p q : Sequence a b} → Atom p q → (r : Sequence b c) →
    Atom (append p r) (append q r)

Chain : {n : Nat} {a b : Term n} → Sequence a b → Sequence a b → Set
Chain = Route Atom

single : {n : Nat} {a b : Term n} {p q : Sequence a b} → Atom p q → Chain p q
single atom = link atom stop

substitute-chain : {source target : Nat} → (σ : Substitution source target) →
  {a b : Term target} {p q : Sequence a b} → Chain p q →
  Chain (substitute-sequence σ p) (substitute-sequence σ q)
substitute-chain σ = map-route (substitute-sequence σ) (substituted-atom σ)

under-chain : {n : Nat} → (context : Context n) →
  {a b : Term n} {p q : Sequence a b} → Chain p q →
  Chain (under-sequence context p) (under-sequence context q)
under-chain context = map-route (under-sequence context) (under-atom context)

before-chain : {n : Nat} {a b c : Term n} → (path : Sequence a b) →
  {p q : Sequence b c} → Chain p q → Chain (append path p) (append path q)
before-chain path = map-route (append path) (before-atom path)

after-chain : {n : Nat} {a b c : Term n} → (path : Sequence b c) →
  {p q : Sequence a b} → Chain p q → Chain (append p path) (append q path)
after-chain path = map-route (λ p → append p path) (λ atom → after-atom atom path)

normalize : {n : Nat} {a b : Term n} {p q : Sequence a b} → Comparison p q → Chain p q
normalize (identity p) = stop
normalize (true-same term) = single (root term)
normalize (duplicate-residual c step) = single (duplicate c step)
normalize (erased-condition t step) = single (erase-condition t step)
normalize (independent-branches c left right) = single (exchange c left right)
normalize (substituted σ witness) = substitute-chain σ (normalize witness)
normalize (under context witness) = under-chain context (normalize witness)
normalize (before path witness) = before-chain path (normalize witness)
normalize (after witness path) = after-chain path (normalize witness)
normalize (paste left right) = join (normalize left) (normalize right)

decode-atom : {n : Nat} {a b : Term n} {p q : Sequence a b} → Atom p q → Comparison p q
decode-atom (root term) = true-same term
decode-atom (duplicate c step) = duplicate-residual c step
decode-atom (erase-condition t step) = erased-condition t step
decode-atom (exchange c left right) = independent-branches c left right
decode-atom (substituted-atom σ atom) = substituted σ (decode-atom atom)
decode-atom (under-atom context atom) = under context (decode-atom atom)
decode-atom (before-atom path atom) = before path (decode-atom atom)
decode-atom (after-atom atom path) = after (decode-atom atom) path

decode : {n : Nat} {a b : Term n} {p q : Sequence a b} → Chain p q → Comparison p q
decode {p = p} stop = identity p
decode (link atom rest) = paste (decode-atom atom) (decode rest)

normalize-atom : {n : Nat} {a b : Term n} {p q : Sequence a b} →
  (atom : Atom p q) → normalize (decode-atom atom) ≡ single atom
normalize-atom (root term) = refl
normalize-atom (duplicate c step) = refl
normalize-atom (erase-condition t step) = refl
normalize-atom (exchange c left right) = refl
normalize-atom (substituted-atom σ atom) i =
  map-route (substitute-sequence σ) (substituted-atom σ) (normalize-atom atom i)
normalize-atom (under-atom context atom) i =
  map-route (under-sequence context) (under-atom context) (normalize-atom atom i)
normalize-atom (before-atom path atom) i =
  map-route (append path) (before-atom path) (normalize-atom atom i)
normalize-atom (after-atom atom path) i =
  map-route (λ p → append p path) (λ a → after-atom a path) (normalize-atom atom i)

normalize-decode : {n : Nat} {a b : Term n} {p q : Sequence a b} →
  (path : Chain p q) → normalize (decode path) ≡ path
normalize-decode stop = refl
normalize-decode (link atom rest) i = join (normalize-atom atom i) (normalize-decode rest i)

normalized-left-unit : {n : Nat} {a b : Term n} {p q : Sequence a b} → (w : Comparison p q) →
  normalize (paste (identity p) w) ≡ normalize w
normalized-left-unit w = refl

normalized-right-unit : {n : Nat} {a b : Term n} {p q : Sequence a b} → (w : Comparison p q) →
  normalize (paste w (identity q)) ≡ normalize w
normalized-right-unit w = join-stop (normalize w)

normalized-assoc : {n : Nat} {a b : Term n} {p q r s : Sequence a b} →
  (u : Comparison p q) → (v : Comparison q r) → (w : Comparison r s) →
  normalize (paste (paste u v) w) ≡ normalize (paste u (paste v w))
normalized-assoc u v w = join-assoc (normalize u) (normalize v) (normalize w)

substitute-join : {source target : Nat} → (σ : Substitution source target) →
  {a b : Term target} {p q r : Sequence a b} → (u : Chain p q) → (v : Chain q r) →
  substitute-chain σ (join u v) ≡ join (substitute-chain σ u) (substitute-chain σ v)
substitute-join σ = map-join {F = Atom} (substitute-sequence σ) (substituted-atom σ)

under-join : {n : Nat} → (context : Context n) →
  {a b : Term n} {p q r : Sequence a b} → (u : Chain p q) → (v : Chain q r) →
  under-chain context (join u v) ≡ join (under-chain context u) (under-chain context v)
under-join context = map-join {F = Atom} (under-sequence context) (under-atom context)

before-join : {n : Nat} {a b c : Term n} → (path : Sequence a b) →
  {p q r : Sequence b c} → (u : Chain p q) → (v : Chain q r) →
  before-chain path (join u v) ≡ join (before-chain path u) (before-chain path v)
before-join path = map-join {F = Atom} (append path) (before-atom path)

after-join : {n : Nat} {a b c : Term n} → (path : Sequence b c) →
  {p q r : Sequence a b} → (u : Chain p q) → (v : Chain q r) →
  after-chain path (join u v) ≡ join (after-chain path u) (after-chain path v)
after-join path = map-join {F = Atom} (λ p → append p path) (λ atom → after-atom atom path)

-- Vertical composition laws are supplied; no truncation or interchange is assumed.
record Vertical (A : Set) : Set₁ where
  field
    Hom : A → A → Set
    unit : {a : A} → Hom a a
    then : {a b c : A} → Hom a b → Hom b c → Hom a c
    left-unit : {a b : A} → (f : Hom a b) → then unit f ≡ f
    right-unit : {a b : A} → (f : Hom a b) → then f unit ≡ f
    assoc : {a b c d : A} → (f : Hom a b) → (g : Hom b c) → (h : Hom c d) →
      then (then f g) h ≡ then f (then g h)

route-algebra : {A : Set} → (Edge : A → A → Set) → Vertical A
route-algebra Edge = record
  { Hom = Route Edge
  ; unit = stop
  ; then = join
  ; left-unit = λ _ → refl
  ; right-unit = join-stop
  ; assoc = join-assoc
  }

module Interpretation {A : Set} {Edge : A → A → Set} (C : Vertical A)
  (generator : {a b : A} → Edge a b → Vertical.Hom C a b) where
  open Vertical C

  fold : {a b : A} → Route Edge a b → Hom a b
  fold stop = unit
  fold (link edge rest) = then (generator edge) (fold rest)

  fold-single : {a b : A} → (edge : Edge a b) → fold (link edge stop) ≡ generator edge
  fold-single edge = right-unit (generator edge)

  fold-join : {a b c : A} → (p : Route Edge a b) → (q : Route Edge b c) →
    fold (join p q) ≡ then (fold p) (fold q)
  fold-join stop q = Cubical.Transport.inverse (left-unit (fold q))
  fold-join (link edge rest) q = compose
    (λ i → then (generator edge) (fold-join rest q i))
    (Cubical.Transport.inverse (assoc (generator edge) (fold rest) (fold q)))

  unique : (other : {a b : A} → Route Edge a b → Hom a b) →
    (on-unit : {a : A} → other (stop {a = a}) ≡ unit) →
    (on-single : {a b : A} → (edge : Edge a b) → other (link edge stop) ≡ generator edge) →
    (on-join : {a b c : A} → (p : Route Edge a b) → (q : Route Edge b c) →
      other (join p q) ≡ then (other p) (other q)) →
    {a b : A} → (path : Route Edge a b) → other path ≡ fold path
  unique other on-unit on-single on-join stop = on-unit
  unique other on-unit on-single on-join (link edge rest) = compose
    (on-join (link edge stop) rest)
    (λ i → then (on-single edge i) (unique other on-unit on-single on-join rest i))

chain-algebra : {n : Nat} → (a b : Term n) → Vertical (Sequence a b)
chain-algebra a b = route-algebra Atom

chain-sound : {n : Nat} {a b : Term n} {p q : Sequence a b} → (path : Chain p q) →
  (inputs : Vav.Target.Env n) → sequence-sound p inputs ≡ sequence-sound q inputs
chain-sound path = comparison-sound (decode path)

-- Vertical normalization removes structural pasting, not action labels.
private
  is-root : {n : Nat} {a b : Term n} {p q : Sequence a b} → Atom p q → Bool
  is-root (root term) = true
  is-root (duplicate c step) = false
  is-root (erase-condition t step) = false
  is-root (exchange c left right) = false
  is-root (substituted-atom σ atom) = false
  is-root (under-atom context atom) = false
  is-root (before-atom path atom) = false
  is-root (after-atom atom path) = false

  first-root : {n : Nat} {a b : Term n} {p q : Sequence a b} → Chain p q → Bool
  first-root stop = false
  first-root (link atom rest) = is-root atom

  distinguish : Bool → Set
  distinguish true = ⊤
  distinguish false = Empty

action-label-retained : {n : Nat} → (term : Term n) →
  normalize (true-same term) ≡ normalize (under hole (true-same term)) → Empty
action-label-retained term equal = along distinguish (λ i → first-root (equal i)) tt

history-normalized : {n : Nat} → (term : Term n) →
  normalize (true-same term) ≡ normalize (paste (identity (true-route term)) (true-same term))
history-normalized term = refl

horizontal-left : {n : Nat} {a b c : Term n} {p q : Sequence a b} {r s : Sequence b c} →
  Atom p q → Atom r s → Chain (append p r) (append q s)
horizontal-left {q = q} {r = r} u v = link (after-atom u r) (single (before-atom q v))

horizontal-right : {n : Nat} {a b c : Term n} {p q : Sequence a b} {r s : Sequence b c} →
  Atom p q → Atom r s → Chain (append p r) (append q s)
horizontal-right {p = p} {s = s} u v = link (before-atom p v) (single (after-atom u s))

private
  is-after : {n : Nat} {a b : Term n} {p q : Sequence a b} → Atom p q → Bool
  is-after (root term) = false
  is-after (duplicate c step) = false
  is-after (erase-condition t step) = false
  is-after (exchange c left right) = false
  is-after (substituted-atom σ atom) = false
  is-after (under-atom context atom) = false
  is-after (before-atom path atom) = false
  is-after (after-atom atom path) = true

  first-after : {n : Nat} {a b : Term n} {p q : Sequence a b} → Chain p q → Bool
  first-after stop = false
  first-after (link atom rest) = is-after atom

-- Interchange is an additional equation, even after vertical normalization.
horizontal-orders-distinct : {n : Nat} {a b c : Term n} {p q : Sequence a b} {r s : Sequence b c} →
  (u : Atom p q) → (v : Atom r s) → horizontal-left u v ≡ horizontal-right u v → Empty
horizontal-orders-distinct u v equal = along distinguish (λ i → first-after (equal i)) tt

horizontal-orders-erased : {n : Nat} {a b c : Term n} {p q : Sequence a b} {r s : Sequence b c} →
  (u : Atom p q) → (v : Atom r s) → (inputs : Vav.Target.Env n) →
  chain-sound (horizontal-left u v) inputs ≡ chain-sound (horizontal-right u v) inputs
horizontal-orders-erased u v inputs = refl

root-interchange-distinct : {n : Nat} → (term : Term n) →
  horizontal-left (root (branch (lit true) term term)) (root term) ≡
  horizontal-right (root (branch (lit true) term term)) (root term) → Empty
root-interchange-distinct term = horizontal-orders-distinct (root (branch (lit true) term term)) (root term)
