{-# OPTIONS --safe --cubical #-}

module CappedWork where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _-_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Unit using (tt)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Primitive.Cubical using (primTransp; i0)
open import Payload using (_≤_; refl; Empty; absurd; ≤step; ≤trans)

record Bounded (maximum : Nat) : Set where
  constructor bounded
  field
    amount : Nat
    within : amount ≤ maximum
open Bounded public

data Count (maximum : Nat) : Set where
  small : Bounded maximum → Count maximum
  above : Count maximum

data Comparison (left right : Nat) : Set where
  fits : left ≤ right → Comparison left right
  exceeds : suc right ≤ left → Comparison left right

compare : (left right : Nat) → Comparison left right
compare zero right = fits tt
compare (suc left) zero = exceeds tt
compare (suc left) (suc right) with compare left right
... | fits proof = fits proof
... | exceeds proof = exceeds proof

cap : (maximum value : Nat) → Count maximum
cap maximum value with compare value maximum
... | fits proof = small (bounded value proof)
... | exceeds _ = above

private
  subst : {A : Set} → (F : A → Set) → {x y : A} → x ≡ y → F x → F y
  subst F path = primTransp (λ i → F (path i)) i0

  sym : {A : Set} {x y : A} → x ≡ y → y ≡ x
  sym path = subst (λ end → end ≡ _) path refl

  ≤unique : (left right : Nat) → (p q : left ≤ right) → p ≡ q
  ≤unique zero right tt tt = refl
  ≤unique (suc left) zero p q = absurd p
  ≤unique (suc left) (suc right) p q = ≤unique left right p q

  impossible : (left right : Nat) → left ≤ right → suc right ≤ left → Empty
  impossible zero right within beyond = beyond
  impossible (suc left) zero within beyond = within
  impossible (suc left) (suc right) within beyond = impossible left right within beyond

  +zero : (value : Nat) → value + 0 ≡ value
  +zero zero = refl
  +zero (suc value) i = suc (+zero value i)

  +suc : (left right : Nat) → left + suc right ≡ suc (left + right)
  +suc zero right = refl
  +suc (suc left) right i = suc (+suc left right i)

  sum-fits : (left right maximum : Nat) → right ≤ maximum → left ≤ maximum - right → left + right ≤ maximum
  sum-fits left zero maximum right-bound room = subst (_≤ maximum) (sym (+zero left)) room
  sum-fits left (suc right) zero right-bound room = absurd right-bound
  sum-fits left (suc right) (suc maximum) right-bound room =
    subst (_≤ suc maximum) (sym (+suc left right)) (sum-fits left right maximum right-bound room)

  sum-exceeds : (left right maximum : Nat) → right ≤ maximum → suc (maximum - right) ≤ left → suc maximum ≤ left + right
  sum-exceeds left zero maximum right-bound full = subst (suc maximum ≤_) (sym (+zero left)) full
  sum-exceeds left (suc right) zero right-bound full = absurd right-bound
  sum-exceeds left (suc right) (suc maximum) right-bound full =
    subst (suc (suc maximum) ≤_) (sym (+suc left right)) (sum-exceeds left right maximum right-bound full)

  left-bound : (left right : Nat) → left ≤ left + right
  left-bound zero right = tt
  left-bound (suc left) right = left-bound left right

  right-bound : (left right : Nat) → right ≤ left + right
  right-bound zero right = Payload.≤refl right
  right-bound (suc left) right = ≤step {right} {left + right} (right-bound left right)

  difference-bound : (budget cost : Nat) → budget - cost ≤ budget
  difference-bound budget zero = Payload.≤refl budget
  difference-bound zero (suc cost) = tt
  difference-bound (suc budget) (suc cost) = ≤step {budget - cost} {budget} (difference-bound budget cost)

cap-bounded : {maximum : Nat} → (value : Bounded maximum) → cap maximum (amount value) ≡ small value
cap-bounded {maximum} (bounded value within) with compare value maximum
... | fits proof = λ i → small (bounded value (≤unique value maximum proof within i))
... | exceeds proof = absurd (impossible value maximum within proof)

cap-above : (maximum value : Nat) → suc maximum ≤ value → cap maximum value ≡ above
cap-above maximum value beyond with compare value maximum
... | fits proof = absurd (impossible value maximum proof beyond)
... | exceeds proof = refl

increment : {maximum : Nat} → Count maximum → Count maximum
increment above = above
increment {maximum} (small (bounded value within)) with compare maximum value
... | fits _ = above
... | exceeds room = small (bounded (suc value) room)

add : {maximum : Nat} → Count maximum → Count maximum → Count maximum
add above right = above
add (small left) above = above
add {maximum} (small (bounded left left-bound)) (small (bounded right right-bound)) with compare left (maximum - right)
... | fits room = small (bounded (left + right) (sum-fits left right maximum right-bound room))
... | exceeds _ = above

private
  increment-small : {maximum : Nat} → (value : Bounded maximum) →
    increment (small value) ≡ cap maximum (suc (amount value))
  increment-small {maximum} (bounded value within) with compare maximum value
  ... | fits full = sym (cap-above maximum (suc value) full)
  ... | exceeds room = sym (cap-bounded (bounded (suc value) room))

  add-small : {maximum : Nat} → (left right : Bounded maximum) →
    add (small left) (small right) ≡ cap maximum (amount left + amount right)
  add-small {maximum} (bounded left left-bound) (bounded right right-bound) with compare left (maximum - right)
  ... | fits room = sym (cap-bounded (bounded (left + right) (sum-fits left right maximum right-bound room)))
  ... | exceeds full = sym (cap-above maximum (left + right) (sum-exceeds left right maximum right-bound full))

increment-cap : (maximum value : Nat) → increment (cap maximum value) ≡ cap maximum (suc value)
increment-cap maximum value with compare value maximum
... | fits proof = increment-small (bounded value proof)
... | exceeds proof = sym (cap-above maximum (suc value) (≤step {suc maximum} {value} proof))

add-cap : (maximum left right : Nat) → add (cap maximum left) (cap maximum right) ≡ cap maximum (left + right)
add-cap maximum left right with compare left maximum | compare right maximum
... | fits left-proof | fits right-proof = add-small (bounded left left-proof) (bounded right right-proof)
... | exceeds proof | _ = sym (cap-above maximum (left + right)
  (≤trans {suc maximum} {left} {left + right} proof (left-bound left right)))
... | fits _ | exceeds proof = sym (cap-above maximum (left + right)
  (≤trans {suc maximum} {right} {left + right} proof (right-bound left right)))

pay : {maximum : Nat} → Count maximum → Bounded maximum → Maybe (Bounded maximum)
pay above budget = nothing
pay {maximum} (small (bounded cost cost-bound)) (bounded budget budget-bound) with compare cost budget
... | fits _ = just (bounded (budget - cost) (≤trans {budget - cost} {budget} {maximum} (difference-bound budget cost) budget-bound))
... | exceeds _ = nothing

remaining : {maximum : Nat} → Maybe (Bounded maximum) → Maybe Nat
remaining nothing = nothing
remaining (just value) = just (amount value)
