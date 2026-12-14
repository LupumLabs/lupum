{-# OPTIONS --safe --cubical #-}
module VavAlignedTransport where

open import Agda.Primitive.Cubical using (i0; i1; primHComp; primTransp)
  renaming (primIMin to _∧_)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Cubical.Transport using (refl; compose; inverse; along-compose; along-cong)
open import VavSquareCoherence using (Alignment; module Aligned; reindex)

private
  -- Path induction keeps endpoint alignment evidence explicit.
  J : {A : Set} {x : A} → (P : (y : A) → x ≡ y → Set) →
    P x refl → {y : A} → (p : x ≡ y) → P y p
  J P base p = primTransp (λ i → P (p i) (λ j → p (i ∧ j))) i0 base

  left-unit : {A : Set} {x y : A} → (p : x ≡ y) → compose refl p ≡ p
  left-unit {x = x} {y} p i j = primHComp
    (λ k → λ { (j = i0) → x; (j = i1) → y; (i = i1) → p j }) (p j)

  right-unit : {A : Set} {x y : A} → (p : x ≡ y) → compose p refl ≡ p
  right-unit = J (λ _ p → compose p refl ≡ p) (left-unit refl)

  map-compose : {A B : Set} → (f : A → B) → {x y z : A} →
    (p : x ≡ y) → (q : y ≡ z) →
    (λ i → f (compose p q i)) ≡ compose (λ i → f (p i)) (λ i → f (q i))
  map-compose {A} f p q = J (λ y p → {z : A} → (q : y ≡ z) →
    (λ i → f (compose p q i)) ≡ compose (λ i → f (p i)) (λ i → f (q i)))
    (λ q → compose (λ i j → f (left-unit q i j)) (inverse (left-unit (λ i → f (q i))))) p q

compose-left-unit : {A : Set} {x y : A} → (p : x ≡ y) → compose refl p ≡ p
compose-left-unit = left-unit

reflexive : {A B : Set} → (f : A → B) → (x y : A) → Alignment f x y (f x) (f y)
Alignment.first (reflexive f x y) = refl
Alignment.last (reflexive f x y) = refl

compose-alignment : {A B C : Set} {f : A → B} {g : B → C}
  {x y : A} {x′ y′ : B} {x″ y″ : C} →
  Alignment f x y x′ y′ → Alignment g x′ y′ x″ y″ → Alignment (λ a → g (f a)) x y x″ y″
Alignment.first (compose-alignment {g = g} α β) = compose (λ i → g (Alignment.first α i)) (Alignment.first β)
Alignment.last (compose-alignment {g = g} α β) = compose (λ i → g (Alignment.last α i)) (Alignment.last β)

reflexive-path : {A B : Set} (f : A → B) {x y : A} (w : x ≡ y) →
  Aligned.path (reflexive f x y) w ≡ (λ i → f (w i))
reflexive-path f w = compose (left-unit _) (right-unit (λ i → f (w i)))

module Composition {A B C : Set} (f : A → B) (g : B → C) {x y : A} (w : x ≡ y) where
  Law : {x′ y′ : B} {x″ y″ : C} →
    Alignment f x y x′ y′ → Alignment g x′ y′ x″ y″ → Set
  Law α β = Aligned.path β (Aligned.path α w) ≡ Aligned.path (compose-alignment α β) w

  private
    base : Law (reflexive f x y) (reflexive g (f x) (f y))
    base = compose
      (compose (reflexive-path g (Aligned.path (reflexive f x y) w))
        (λ i j → g (reflexive-path f w i j)))
      (inverse (compose
        (λ i → Aligned.path (record { first = left-unit refl i; last = left-unit refl i }) w)
        (reflexive-path (λ a → g (f a)) w)))

    last-next : {y″ : C} → (q : g (f y) ≡ y″) →
      Law (reflexive f x y) (record { first = refl; last = q })
    last-next = J (λ _ q → Law (reflexive f x y) (record { first = refl; last = q })) base

    first-next : {x″ : C} → (p : g (f x) ≡ x″) → {y″ : C} → (q : g (f y) ≡ y″) →
      Law (reflexive f x y) (record { first = p; last = q })
    first-next = J (λ _ p → {y″ : C} → (q : g (f y) ≡ y″) →
      Law (reflexive f x y) (record { first = p; last = q })) last-next

    last-first : {y′ : B} → (q : f y ≡ y′) → {x″ y″ : C} →
      (p′ : g (f x) ≡ x″) → (q′ : g y′ ≡ y″) →
      Law (record { first = refl; last = q }) (record { first = p′; last = q′ })
    last-first = J (λ y′ q → {x″ y″ : C} → (p′ : g (f x) ≡ x″) → (q′ : g y′ ≡ y″) →
      Law (record { first = refl; last = q }) (record { first = p′; last = q′ })) (λ p′ q′ → first-next p′ q′)

    first-first : {x′ : B} → (p : f x ≡ x′) → {y′ : B} → (q : f y ≡ y′) →
      {x″ y″ : C} → (p′ : g x′ ≡ x″) → (q′ : g y′ ≡ y″) →
      Law (record { first = p; last = q }) (record { first = p′; last = q′ })
    first-first = J (λ x′ p → {y′ : B} → (q : f y ≡ y′) →
      {x″ y″ : C} → (p′ : g x′ ≡ x″) → (q′ : g y′ ≡ y″) →
      Law (record { first = p; last = q }) (record { first = p′; last = q′ })) last-first

  coherent : {x′ y′ : B} {x″ y″ : C} →
    (α : Alignment f x y x′ y′) → (β : Alignment g x′ y′ x″ y″) → Law α β
  coherent α β = first-first (Alignment.first α) (Alignment.last α) (Alignment.first β) (Alignment.last β)

identity-alignment : {A : Set} → (x y : A) → Alignment (λ a → a) x y x y
identity-alignment = reflexive (λ a → a)

identity-path : {A : Set} {x y : A} → (w : x ≡ y) →
  Aligned.Coherent (identity-alignment x y) w w
identity-path = reflexive-path (λ a → a)

compose-coherence : {A B C : Set} {f : A → B} {g : B → C}
  {x y : A} {x′ y′ : B} {x″ y″ : C} →
  (α : Alignment f x y x′ y′) → (β : Alignment g x′ y′ x″ y″) →
  {w : x ≡ y} {chosen : x′ ≡ y′} {final : x″ ≡ y″} →
  Aligned.Coherent α w chosen → Aligned.Coherent β chosen final →
  Aligned.Coherent (compose-alignment α β) w final
compose-coherence {f = f} {g} α β {w} first second =
  compose (inverse (Composition.coherent f g w α β))
    (compose (λ i → Aligned.path β (first i)) second)

reindex-compose : {A : Set} → (Hom : A → A → Set) → {p p′ p″ q q′ q″ : A} →
  (left : p ≡ p′) → (right : q ≡ q′) → (left′ : p′ ≡ p″) → (right′ : q′ ≡ q″) →
  (value : Hom p q) →
  reindex Hom (compose left left′) (compose right right′) value ≡
    reindex Hom left′ right′ (reindex Hom left right value)
reindex-compose {A} Hom left right left′ right′ value =
  compose (along-cong Family (inverse pairs) value) (along-compose Family first second value)
  where
    Family : Σ A (λ _ → A) → Set
    Family ends = Hom (fst ends) (snd ends)
    first = λ i → left i , right i
    second = λ i → left′ i , right′ i
    pairs : compose first second ≡ (λ i → compose left left′ i , compose right right′ i)
    pairs i j = map-compose fst first second i j , map-compose snd first second i j

private
  inverse-left : {A : Set} {x y : A} → (p : x ≡ y) → compose (inverse p) p ≡ refl
  inverse-left = J (λ _ p → compose (inverse p) p ≡ refl) (left-unit refl)

homotopy-alignment : {A B : Set} → (f g : A → B) → ((x : A) → f x ≡ g x) →
  (x y : A) → Alignment f x y (g x) (g y)
Alignment.first (homotopy-alignment f g h x y) = h x
Alignment.last (homotopy-alignment f g h x y) = h y

-- The endpoint homotopy determines the witness comparison; no path uniqueness is used.
homotopy-path : {A B : Set} → (f g : A → B) → (h : (x : A) → f x ≡ g x) →
  {x y : A} → (w : x ≡ y) →
  Aligned.path (homotopy-alignment f g h x y) w ≡ (λ i → g (w i))
homotopy-path f g h {x} = J
  (λ y w → Aligned.path (homotopy-alignment f g h x y) w ≡ (λ i → g (w i)))
  (compose (λ i → compose (inverse (h x)) (left-unit (h x) i)) (inverse-left (h x)))
