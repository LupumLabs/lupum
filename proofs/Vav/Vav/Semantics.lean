import Vav.Types

/-! Mathematical interpretations of Vav's admitted source and conditional target. -/

namespace Vav

open vav_core.core

def sourceScoped (arity : Nat) : Expression → Prop
  | .Literal _ => True
  | .Parameter index => index.val < arity
  | .Not value => sourceScoped arity value
  | .And left right | .Or left right => sourceScoped arity left ∧ sourceScoped arity right
  | .If condition yes no =>
      sourceScoped arity condition ∧ sourceScoped arity yes ∧ sourceScoped arity no

def targetScoped (arity : Nat) : Term → Prop
  | .Literal _ => True
  | .Parameter index => index.val < arity
  | .Choose condition yes no =>
      targetScoped arity condition ∧ targetScoped arity yes ∧ targetScoped arity no

def sourceMeaning : Expression → (Nat → Bool) → Bool
  | .Literal value, _ => value
  | .Parameter index, inputs => inputs index.val
  | .Not value, inputs => !(sourceMeaning value inputs)
  | .And left right, inputs => sourceMeaning left inputs && sourceMeaning right inputs
  | .Or left right, inputs => sourceMeaning left inputs || sourceMeaning right inputs
  | .If condition yes no, inputs =>
      if sourceMeaning condition inputs then sourceMeaning yes inputs else sourceMeaning no inputs

def targetMeaning : Term → (Nat → Bool) → Bool
  | .Literal value, _ => value
  | .Parameter index, inputs => inputs index.val
  | .Choose condition yes no, inputs =>
      if targetMeaning condition inputs then targetMeaning yes inputs else targetMeaning no inputs

def sourceNodes : Expression → Nat
  | .Literal _ | .Parameter _ => 1
  | .Not value => 1 + sourceNodes value
  | .And left right | .Or left right => 1 + sourceNodes left + sourceNodes right
  | .If condition yes no => 1 + sourceNodes condition + sourceNodes yes + sourceNodes no

def targetNodes : Term → Nat
  | .Literal _ | .Parameter _ => 1
  | .Choose condition yes no => 1 + targetNodes condition + targetNodes yes + targetNodes no

end Vav
