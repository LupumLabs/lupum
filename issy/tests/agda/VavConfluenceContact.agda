{-# OPTIONS --safe --cubical #-}

module VavConfluenceContact where

open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Vav.Target using (Term; lit; param; branch; fzero)
open import Vav.Boolean using (true; false)
open import Cubical.Transport using (refl)
open import VavRewriteSpec
import VavResiduals as R
import VavTermination as T
import VavConfluence as C
import VavGenerated as Generated

private
  arity : {n : Nat} → Term n → Nat
  arity {n} t = n

  diagonal : Substitution 1 (arity Generated.term)
  diagonal x = param fzero

  term : Term 1
  term = substitute diagonal Generated.term
  condition = param {1} fzero
  redex = branch (lit true) term term
  step = select-true term term

root-true : R.Join term term
root-true = R.local-confluence (select-true term term) (same-branches (lit true) term)

root-false : R.Join term term
root-false = R.local-confluence (select-false term term) (same-branches (lit false) term)

keep-true : R.Join redex (branch (lit true) term (lit false))
keep-true = R.local-confluence (select-true redex (lit false)) (in-yes (lit true) (lit false) step)

keep-false : R.Join redex (branch (lit false) (lit true) term)
keep-false = R.local-confluence (select-false (lit true) redex) (in-no (lit false) (lit true) step)

erase-true : R.Join term (branch (lit true) term term)
erase-true = R.local-confluence (select-true term redex) (in-no (lit true) term step)

erase-false : R.Join term (branch (lit false) term term)
erase-false = R.local-confluence (select-false redex term) (in-yes (lit false) term step)

erase-condition : R.Join term (branch term term term)
erase-condition = R.local-confluence (same-branches redex term) (in-condition term term step)

duplicate-yes : R.Join redex (branch condition term redex)
duplicate-yes = R.local-confluence (same-branches condition redex) (in-yes condition redex step)

duplicate-no : R.Join redex (branch condition redex term)
duplicate-no = R.local-confluence (same-branches condition redex) (in-no condition redex step)

exchange-condition-yes : R.Join (branch term redex term) (branch redex term term)
exchange-condition-yes = R.local-confluence (in-condition redex term step) (in-yes redex term step)

exchange-condition-no : R.Join (branch term term redex) (branch redex term term)
exchange-condition-no = R.local-confluence (in-condition term redex step) (in-no redex term step)

exchange-yes-no : R.Join (branch condition term redex) (branch condition redex term)
exchange-yes-no = R.local-confluence (in-yes condition redex step) (in-no condition redex step)

private
  nested : Context 1
  nested = condition-context
    (yes-context condition (no-context condition (lit false) hole) (lit true)) (lit false) term

nested-peak : R.Join (plug nested redex) (plug nested (branch condition term redex))
nested-peak = R.local-confluence (under-step nested (same-branches condition redex))
  (under-step nested (in-yes condition redex step))

successive : R.Join (branch condition term term) (branch condition redex term)
successive = C.confluence
  (next (in-yes condition redex step) (R.single-step (in-no condition term step)))
  (R.single-step (in-no condition redex step))

synchronized-tail-length : T.length (R.right (R.duplicate-yes condition step)) ≡ 2
synchronized-tail-length = refl

size-decrease : T.size term T.< T.size redex
size-decrease = T.step-decreases step

path-bound : T.length (reduce-copies condition step) T.≤ T.size (branch condition redex redex)
path-bound = T.length-bound (reduce-copies condition step)

terminating : T.Accessible (plug nested (branch condition redex redex))
terminating = T.terminating _

private
  expand : Substitution 2 1
  expand x = branch (param fzero) (lit true) (lit false)

substituted-join : R.Join (substitute expand redex) (substitute expand (branch condition term redex))
substituted-join = C.substitute-join expand duplicate-yes

literal-normal : {n : Nat} → C.Normal (lit {n} true)
literal-normal ()

normal-unique : lit {0} true ≡ lit true
normal-unique = C.normal-unique (true-route (lit true)) (same-route (lit true)) literal-normal literal-normal

retained-routes : true-route term ≡ same-route term → Empty
retained-routes = routes-distinct term
