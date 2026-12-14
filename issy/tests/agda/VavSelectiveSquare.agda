{-# OPTIONS --safe --cubical #-}

module VavSelectiveSquare where

open import Agda.Primitive.Cubical using (primTransp; i0) renaming (primINeg to ~_)
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Cubical.Transport using (refl; compose; inverse; along)
open import Vav.Target using (Term; lit; param; branch)
open import Vav.Boolean using (true)
open import VavRewriteSpec
open import VavComparisonSpec
open import VavComparisonTarget using (Target; AtomicSquare; AtomicInterchange; module Interpret)
open import VavComparisonAction using (Actions; VerticalMap; Lift)
open import VavSquareCoherence using (Alignments; Alignment; Coherence; module Aligned; module LocalCoherence)
open import VavComparisonProduct using (left; right; module Product)
import VavAlignedTransport as Transport
import VavWordTransport as WordTransport
import VavHigherWitness as Higher
open import VavWitnessCircle using (turn-distinct)

-- Kind observations discard parameters and action wrappers but retain ordered primitive kinds.
data Kind : Set where
  root-kind duplicate-kind erase-kind exchange-kind : Kind

kind : {n : Nat} {a b : Term n} {p q : Sequence a b} → Atom p q → Kind
kind (root term) = root-kind
kind (duplicate c step) = duplicate-kind
kind (erase-condition t step) = erase-kind
kind (exchange c u v) = exchange-kind
kind (substituted-atom σ atom) = kind atom
kind (under-atom c atom) = kind atom
kind (before-atom r atom) = kind atom
kind (after-atom atom r) = kind atom

Word : Set
Word = List Kind

append-word : Word → Word → Word
append-word [] ys = ys
append-word (x ∷ xs) ys = x ∷ append-word xs ys

private
  right-unit : (xs : Word) → append-word xs [] ≡ xs
  right-unit [] = refl
  right-unit (x ∷ xs) i = x ∷ right-unit xs i

  assoc : (xs ys zs : Word) → append-word (append-word xs ys) zs ≡ append-word xs (append-word ys zs)
  assoc [] ys zs = refl
  assoc (x ∷ xs) ys zs i = x ∷ assoc xs ys zs i

target : Target
Target.vertical target a b = record
  { Hom = λ _ _ → Word
  ; unit = []
  ; then = append-word
  ; left-unit = λ _ → refl
  ; right-unit = right-unit
  ; assoc = assoc
  }
Target.on-atom target atom = kind atom ∷ []

actions : Actions target
VerticalMap.map (Lift.action (Actions.substitution actions σ)) word = word
VerticalMap.on-unit (Lift.action (Actions.substitution actions σ)) = refl
VerticalMap.on-paste (Lift.action (Actions.substitution actions σ)) u v = refl
Lift.on-atom (Actions.substitution actions σ) atom = refl
VerticalMap.map (Lift.action (Actions.context actions c)) word = word
VerticalMap.on-unit (Lift.action (Actions.context actions c)) = refl
VerticalMap.on-paste (Lift.action (Actions.context actions c)) u v = refl
Lift.on-atom (Actions.context actions c) atom = refl
VerticalMap.map (Lift.action (Actions.prefix actions r)) word = word
VerticalMap.on-unit (Lift.action (Actions.prefix actions r)) = refl
VerticalMap.on-paste (Lift.action (Actions.prefix actions r)) u v = refl
Lift.on-atom (Actions.prefix actions r) atom = refl
VerticalMap.map (Lift.action (Actions.suffix actions r)) word = word
VerticalMap.on-unit (Lift.action (Actions.suffix actions r)) = refl
VerticalMap.on-paste (Lift.action (Actions.suffix actions r)) u v = refl
Lift.on-atom (Actions.suffix actions r) atom = refl

alignments : Alignments target
Alignment.first (Alignments.substitution alignments σ u v) = refl
Alignment.last (Alignments.substitution alignments σ u v) = refl
Alignment.first (Alignments.context alignments k u v) = refl
Alignment.last (Alignments.context alignments k u v) = refl
Alignment.first (Alignments.prefix alignments t u v) = refl
Alignment.last (Alignments.prefix alignments t u v) = refl
Alignment.first (Alignments.suffix alignments t u v) = refl
Alignment.last (Alignments.suffix alignments t u v) = refl

observe : {n : Nat} {a b : Term n} {p q : Sequence a b} → Chain p q → Word
observe stop = []
observe (link atom rest) = kind atom ∷ observe rest

run-observation : {n : Nat} {a b : Term n} {p q : Sequence a b} → (w : Chain p q) →
  Interpret.run target w ≡ observe w
run-observation stop = refl
run-observation (link atom rest) i = kind atom ∷ run-observation rest i

Admitted : {n : Nat} {a b c : Term n} {p q : Sequence a b} {r s : Sequence b c} →
  Atom p q → Atom r s → Set
Admitted u v = kind u ≡ kind v

private
  head : Word → Kind
  head [] = root-kind
  head (k ∷ _) = k

  swap : {a b : Kind} → a ≡ b → (a ∷ b ∷ []) ≡ (b ∷ a ∷ [])
  swap equal i = equal i ∷ equal (~ i) ∷ []

admit : {n : Nat} {a b c : Term n} {p q : Sequence a b} {r s : Sequence b c} →
  (u : Atom p q) → (v : Atom r s) → Admitted u v → AtomicSquare target u v
admit u v = swap

classify : {n : Nat} {a b c : Term n} {p q : Sequence a b} {r s : Sequence b c} →
  (u : Atom p q) → (v : Atom r s) → AtomicSquare target u v → Admitted u v
classify u v witness i = head (witness i)

private
  two-loop : (a b : Kind) → (a ∷ b ∷ []) ≡ (a ∷ b ∷ [])
  two-loop = WordTransport.two-loop

  two-loop-null : (a b : Kind) → two-loop a b ≡ refl
  two-loop-null = WordTransport.two-loop-null

  mapped : {a b : Kind} → (a ∷ b ∷ []) ≡ (b ∷ a ∷ []) → (a ∷ b ∷ []) ≡ (b ∷ a ∷ [])
  mapped {a} {b} w = compose (inverse (two-loop a b)) (compose w (two-loop b a))

  mapped-preserves : {a b : Kind} → (w : (a ∷ b ∷ []) ≡ (b ∷ a ∷ [])) → mapped w ≡ w
  mapped-preserves {a} {b} w = compose
    (λ i → compose (inverse (two-loop-null a b i)) (compose w (two-loop-null b a i)))
    (Transport.identity-path w)

  shift : Word → Word
  shift = WordTransport.shift

  aligned-preserves : {a b : Kind} → (w : (a ∷ b ∷ []) ≡ (b ∷ a ∷ [])) →
    Aligned.path (Transport.reflexive shift (a ∷ b ∷ []) (b ∷ a ∷ [])) (mapped w) ≡ w
  aligned-preserves w = compose (Transport.reflexive-path shift (mapped w))
    (compose (λ i j → shift (mapped-preserves w i j)) (λ i j → primTransp (λ _ → Word) i (w j)))

module Combined = Product target Higher.target

combined-actions : Actions Combined.target
combined-actions = Combined.actions actions Higher.actions

combined-alignments : Alignments Combined.target
combined-alignments = Combined.alignments alignments Higher.alignments

choose : (I : AtomicInterchange Higher.target) →
  {n : Nat} {a b c : Term n} {p q : Sequence a b} {r s : Sequence b c} →
  (u : Atom p q) → (v : Atom r s) → Admitted u v → AtomicSquare Combined.target u v
choose I u v admitted i left = admit u v admitted i
choose I u v admitted i right = AtomicInterchange.commute I u v i

project-admission : {n : Nat} {a b c : Term n} {p q : Sequence a b} {r s : Sequence b c} →
  (u : Atom p q) → (v : Atom r s) → AtomicSquare Combined.target u v → Admitted u v
project-admission u v witness = classify u v (λ i → witness i left)

module Coherent (I : AtomicInterchange Higher.target) (C : Coherence Higher.target Higher.actions I Higher.alignments) where
  module Local = LocalCoherence Combined.target combined-actions

  substitution : {source destination : Nat} → (σ : Substitution source destination) →
    {a b c : Term destination} {p q : Sequence a b} {r s : Sequence b c} →
    (u : Atom p q) → (v : Atom r s) → (admitted : Admitted u v) →
    Local.substitution σ u v (Alignments.substitution combined-alignments σ u v)
      (choose I u v admitted) (choose I (substituted-atom σ u) (substituted-atom σ v) admitted)
  substitution σ u v admitted i j left = aligned-preserves (swap admitted) i j
  substitution σ u v admitted i j right = Coherence.substitution C σ u v i j

  context : {n : Nat} → (k : Context n) → {a b c : Term n} {p q : Sequence a b} {r s : Sequence b c} →
    (u : Atom p q) → (v : Atom r s) → (admitted : Admitted u v) →
    Local.context k u v (Alignments.context combined-alignments k u v)
      (choose I u v admitted) (choose I (under-atom k u) (under-atom k v) admitted)
  context k u v admitted i j left = aligned-preserves (swap admitted) i j
  context k u v admitted i j right = Coherence.context C k u v i j

  prefix : {n : Nat} {a b c d : Term n} → (t : Sequence a b) → {p q : Sequence b c} {r s : Sequence c d} →
    (u : Atom p q) → (v : Atom r s) → (admitted : Admitted u v) →
    Local.prefix t u v (Alignments.prefix combined-alignments t u v)
      (choose I u v admitted) (choose I (before-atom t u) v admitted)
  prefix t u v admitted i j left = aligned-preserves (swap admitted) i j
  prefix t u v admitted i j right = Coherence.prefix C t u v i j

  suffix : {n : Nat} {a b c d : Term n} → (t : Sequence c d) → {p q : Sequence a b} {r s : Sequence b c} →
    (u : Atom p q) → (v : Atom r s) → (admitted : Admitted u v) →
    Local.suffix t u v (Alignments.suffix combined-alignments t u v)
      (choose I u v admitted) (choose I u (after-atom v t) admitted)
  suffix t u v admitted i j left = aligned-preserves (swap admitted) i j
  suffix t u v admitted i j right = Coherence.suffix C t u v i j

module Plain = Coherent Higher.plain Higher.plain-coherent
module Winding = Coherent Higher.winding Higher.winding-coherent

-- A uniform choice has a checked interpretation with all four local coherence laws.
data Choice : Set where
  plain-choice winding-choice : Choice

interpret-choice : Choice → AtomicInterchange Higher.target
interpret-choice plain-choice = Higher.plain
interpret-choice winding-choice = Higher.winding

choice-coherence : (choice : Choice) → Coherence Higher.target Higher.actions (interpret-choice choice) Higher.alignments
choice-coherence plain-choice = Higher.plain-coherent
choice-coherence winding-choice = Higher.winding-coherent

module Selected (choice : Choice) = Coherent (interpret-choice choice) (choice-coherence choice)

module AtTerm {n : Nat} (term : Term n) where
  module Source = Higher.IdentitySubstitution term
  open Source using (left-atom; right-atom)

  selected : Choice → AtomicSquare Combined.target left-atom right-atom
  selected choice = choose (interpret-choice choice) left-atom right-atom refl

  choices-distinct : selected winding-choice ≡ selected plain-choice → Empty
  choices-distinct equal = turn-distinct (λ i j → Higher.head (equal i j right))

  TwistedCoherence : Set
  TwistedCoherence = LocalCoherence.substitution Combined.target combined-actions param left-atom right-atom
    (Alignments.substitution combined-alignments param left-atom right-atom)
    (choose Higher.twisted left-atom right-atom refl)
    (choose Higher.twisted (substituted-atom param left-atom) (substituted-atom param right-atom) refl)

  twisted-obstruction : TwistedCoherence → Empty
  twisted-obstruction chosen = Source.obstruction (λ i j → chosen i j right)

module MixedKinds {n : Nat} (term : Term n) where
  private
    inner = branch (lit true) term term
    middle = branch (lit true) inner inner

  first : Atom (true-route middle) (same-route middle)
  first = root middle

  second : Atom (collapse-first (lit true) (select-true term term))
    (reduce-copies (lit true) (select-true term term))
  second = duplicate (lit true) (select-true term term)

  private
    root-only : Kind → Set
    root-only root-kind = ⊤
    root-only duplicate-kind = Empty
    root-only erase-kind = Empty
    root-only exchange-kind = Empty

  not-admitted : Admitted first second → Empty
  not-admitted equal = along root-only equal tt

  no-square : AtomicSquare Combined.target first second → Empty
  no-square witness = not-admitted (project-admission first second witness)

no-unrestricted : AtomicInterchange Combined.target → Empty
no-unrestricted I = MixedKinds.no-square term
  (AtomicInterchange.commute I (MixedKinds.first term) (MixedKinds.second term))
  where
    term : Term zero
    term = lit true
