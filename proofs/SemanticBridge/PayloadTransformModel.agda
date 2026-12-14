{-# OPTIONS --safe --cubical #-}

module PayloadTransformModel where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Primitive.Cubical using (primTransp; primINeg; i0)
open import Payload using (refl; length; Region; Operands; regionWork)

private
  trans : {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
  trans {x = x} p q = primTransp (λ i → x ≡ q i) i0 p

  sym : {A : Set} {x y : A} → x ≡ y → y ≡ x
  sym p i = p (primINeg i)

infixr 5 _++_
_++_ : {A : Set} → List A → List A → List A
[] ++ right = right
(head ∷ tail) ++ right = head ∷ (tail ++ right)

++identity : {A : Set} → (values : List A) → values ++ [] ≡ values
++identity [] = refl
++identity (head ∷ tail) i = head ∷ ++identity tail i

++assoc : {A : Set} → (left middle right : List A) → (left ++ middle) ++ right ≡ left ++ (middle ++ right)
++assoc [] middle right = refl
++assoc (head ∷ tail) middle right i = head ∷ ++assoc tail middle right i

length-append : {A : Set} → (left right : List A) → length (left ++ right) ≡ length left + length right
length-append [] right = refl
length-append (head ∷ tail) right i = suc (length-append tail right i)

+identity : (n : Nat) → n + 0 ≡ n
+identity zero = refl
+identity (suc n) i = suc (+identity n i)

+assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
+assoc zero b c = refl
+assoc (suc a) b c i = suc (+assoc a b c i)

+suc : (a b : Nat) → a + suc b ≡ suc (a + b)
+suc zero b = refl
+suc (suc a) b i = suc (+suc a b i)

+comm : (a b : Nat) → a + b ≡ b + a
+comm zero b = sym (+identity b)
+comm (suc a) b = trans (λ i → suc (+comm a b i)) (sym (+suc b a))

negate : Bool → Bool
negate false = true
negate true = false

flipped : List Bool → List Bool
flipped [] = []
flipped (bit ∷ rest) = negate bit ∷ flipped rest

flatten : Region → List Nat
flatten [] = []
flatten (clause ∷ rest) = clause ++ flatten rest

prefix : List Nat → Region → Region
prefix left [] = []
prefix left (right ∷ rest) = (left ++ right) ∷ prefix left rest

cartesian : Region → Region → Region
cartesian [] right = []
cartesian (left ∷ rest) right = prefix left right ++ cartesian rest right

materialized : Operands → Region
materialized subject = Operands.lower subject ++ cartesian (Operands.extension subject) (Operands.input subject)

endsFrom : Nat → Region → List Nat
endsFrom start [] = []
endsFrom start (clause ∷ rest) = (start + length clause) ∷ endsFrom (start + length clause) rest

endsFrom-length : (start : Nat) → (clauses : Region) → length (endsFrom start clauses) ≡ length clauses
endsFrom-length start [] = refl
endsFrom-length start (clause ∷ rest) i = suc (endsFrom-length (start + length clause) rest i)

flipped-length : (bits : List Bool) → length (flipped bits) ≡ length bits
flipped-length [] = refl
flipped-length (bit ∷ rest) i = suc (flipped-length rest i)

record Prefix : Set where
  constructor written
  field
    ends atoms : List Nat
    bits : List Bool

appendClause : List Nat → Prefix → Prefix
appendClause clause (written ends atoms bits) =
  written (ends ++ (length (atoms ++ clause) ∷ [])) (atoms ++ clause) bits

appendRegion : Region → Prefix → Prefix
appendRegion [] before = before
appendRegion (clause ∷ rest) before = appendRegion rest (appendClause clause before)

appendBits : List Bool → Prefix → Prefix
appendBits bits (written ends atoms before) = written ends atoms (before ++ flipped bits)

fill : Operands → Prefix → Prefix
fill subject before = appendBits (Operands.bits subject) (appendRegion (materialized subject) before)

appendRegion-append : (left right : Region) → (before : Prefix) →
  appendRegion right (appendRegion left before) ≡ appendRegion (left ++ right) before
appendRegion-append [] right before = refl
appendRegion-append (clause ∷ rest) right before = appendRegion-append rest right (appendClause clause before)

appendRegion-shape : (clauses : Region) → (ends atoms : List Nat) → (bits : List Bool) →
  appendRegion clauses (written ends atoms bits) ≡
    written (ends ++ endsFrom (length atoms) clauses) (atoms ++ flatten clauses) bits
appendRegion-shape [] ends atoms bits i = written (++identity ends (primINeg i)) (++identity atoms (primINeg i)) bits
appendRegion-shape (clause ∷ rest) ends atoms bits =
  trans (appendRegion-shape rest (ends ++ (length (atoms ++ clause) ∷ [])) (atoms ++ clause) bits)
    (λ i → written
      (++assoc ends (length-append atoms clause i ∷ []) (endsFrom (length-append atoms clause i) rest) i)
      (++assoc atoms clause (flatten rest) i) bits)

fill-empty : (subject : Operands) → fill subject (written [] [] []) ≡
  written (endsFrom 0 (materialized subject)) (flatten (materialized subject)) (flipped (Operands.bits subject))
fill-empty subject i = appendBits (Operands.bits subject)
  (appendRegion-shape (materialized subject) [] [] [] i)

productWork : Region → Region → Nat
productWork [] right = 0
productWork (left ∷ rest) right = suc (regionWork (prefix left right) + productWork rest right)

transformWork : Operands → Nat
transformWork subject = suc (regionWork (Operands.lower subject) +
  (productWork (Operands.extension subject) (Operands.input subject) + (length (Operands.bits subject) + 1)))

regionWork-append : (left right : Region) → regionWork (left ++ right) ≡ regionWork left + regionWork right
regionWork-append [] right = refl
regionWork-append (clause ∷ rest) right = trans
  (λ i → suc (length clause + regionWork-append rest right i))
  (λ i → suc (+assoc (length clause) (regionWork rest) (regionWork right) (primINeg i)))

private
  move-first : (a b c : Nat) → a + (b + c) ≡ b + (a + c)
  move-first a b c = trans (sym (+assoc a b c))
    (trans (λ i → +comm a b i + c) (+assoc b a c))

productWork-count : (left right : Region) → productWork left right ≡ length left + regionWork (cartesian left right)
productWork-count [] right = refl
productWork-count (clause ∷ rest) right = trans
  (λ i → suc (regionWork (prefix clause right) + productWork-count rest right i))
  (trans (λ i → suc (move-first (regionWork (prefix clause right)) (length rest) (regionWork (cartesian rest right)) i))
    (λ i → suc (length rest + regionWork-append (prefix clause right) (cartesian rest right) (primINeg i))))

transformWork-count : (subject : Operands) → transformWork subject ≡
  2 + (length (Operands.extension subject) + (regionWork (materialized subject) + length (Operands.bits subject)))
transformWork-count subject = trans
  (λ i → suc (l + (productWork-count extension input i + (b + 1))))
  (trans (λ i → suc (l + +assoc e r (b + 1) i))
  (trans (λ i → suc (move-first l e (r + (b + 1)) i))
  (trans (λ i → suc (e + +assoc l r (b + 1) (primINeg i)))
  (trans (λ i → suc (e + (regionWork-append lower (cartesian extension input) (primINeg i) + (b + 1))))
  (trans (λ i → suc (e + (regionWork (materialized subject) + +comm b 1 i)))
  (trans (λ i → suc (e + +suc (regionWork (materialized subject)) b i))
    (λ i → suc (+suc e (regionWork (materialized subject) + b) i))))))))
  where
  lower = Operands.lower subject
  extension = Operands.extension subject
  input = Operands.input subject
  l = regionWork lower
  e = length extension
  r = regionWork (cartesian extension input)
  b = length (Operands.bits subject)

regionWork-count : (clauses : Region) → regionWork clauses ≡ length clauses + length (flatten clauses)
regionWork-count [] = refl
regionWork-count (clause ∷ rest) = trans
  (λ i → suc (length clause + regionWork-count rest i))
  (trans (λ i → suc (move-first (length clause) (length rest) (length (flatten rest)) i))
    (λ i → suc (length rest + length-append clause (flatten rest) (primINeg i))))

transformWork-occurrences : (subject : Operands) → transformWork subject ≡
  2 + (length (Operands.extension subject) + (length (materialized subject) +
    (length (flatten (materialized subject)) + length (Operands.bits subject))))
transformWork-occurrences subject = trans (transformWork-count subject)
  (trans (λ i → 2 + (length (Operands.extension subject) +
    (regionWork-count (materialized subject) i + length (Operands.bits subject))))
    (λ i → 2 + (length (Operands.extension subject) +
      +assoc (length (materialized subject)) (length (flatten (materialized subject))) (length (Operands.bits subject)) i)))
