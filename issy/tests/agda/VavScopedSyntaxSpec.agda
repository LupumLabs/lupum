{-# OPTIONS --safe --cubical #-}

module VavScopedSyntaxSpec where

open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.Sigma using (_,_)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Vav.Boolean using (true; false)
open import Vav.Target using (Term; lit; param; branch; eval; [])
open import Vav.Function using (curry)
open import Vav.Encoding using (erase; numbered-function; function-corresponds)
open import Vav.Scope using
  (Scoped; ofScoped; ofScoped-encodes; encodes-scoped;
   encodes-unique; ofScoped-independent; erase-ofScoped; erase-scoped; ofScoped-erase)
open import Cubical.Transport using (along; inverse; along-inverse-right)
open import VavFunctionSpec using (numbered-meet; target-meet; encoding)

scope : Scoped 2 numbered-meet
scope = tt , tt , tt

canonical : Term 2
canonical = ofScoped numbered-meet scope

canonical-contact : canonical ≡ target-meet
canonical-contact = encodes-unique (ofScoped-encodes numbered-meet scope) encoding

scope-independent : canonical ≡ ofScoped numbered-meet (encodes-scoped encoding)
scope-independent = ofScoped-independent numbered-meet scope (encodes-scoped encoding)

original-numbering : erase canonical ≡ numbered-meet
original-numbering = erase-ofScoped {arity = 2} numbered-meet scope

original-target : ofScoped (erase target-meet) (erase-scoped target-meet) ≡ target-meet
original-target = ofScoped-erase target-meet

function-contact : numbered-function {2} numbered-meet ≡ curry (eval canonical)
function-contact = function-corresponds (ofScoped-encodes numbered-meet scope)

private
  data Empty : Set where

BranchRoot : {arity : Nat} → Term arity → Set
BranchRoot (lit value) = Empty
BranchRoot (param position) = Empty
BranchRoot (branch condition yes no) = ⊤

canonical-root : BranchRoot canonical
canonical-root = along BranchRoot (inverse canonical-contact) tt

root-roundtrip : along BranchRoot canonical-contact canonical-root ≡ tt
root-roundtrip = along-inverse-right BranchRoot canonical-contact tt

-- Equal evaluation leaves these syntax-sensitive fibres different.
redundant : Term 0
redundant = branch (lit true) (lit false) (lit true)

same-value : eval redundant [] ≡ eval (lit false) []
same-value i = false

redundant-root : BranchRoot redundant
redundant-root = tt
