import MinervaOrder.RankedProgram

/-!
# Flat ranked expressions

Indices address an already evaluated prefix. Decoding builds the existing tree
semantics; evaluation stores only values. Both read one immutable state. This
natural-number model is independent of Rust extraction and machine arithmetic.
-/

namespace MinervaOrder.RankedForest

open MinervaOrder.EnvelopeExpr MinervaOrder.RankedProgram

inductive Numeric where
  | constant : ℕ → Numeric
  | coordinate : ℕ → Numeric
  | min : ℕ → ℕ → Numeric
  | max : ℕ → ℕ → Numeric
  | satAdd : ℕ → ℕ → ℕ → Numeric
  deriving DecidableEq, Repr

inductive Boolean where
  | constant : Bool → Boolean
  | le : ℕ → ℕ → Boolean
  | eq : ℕ → ℕ → Boolean
  | not : ℕ → Boolean
  | and : ℕ → ℕ → Boolean
  | or : ℕ → ℕ → Boolean
  deriving DecidableEq, Repr

/-- Every successful lookup addresses the prefix, excluding forward edges. -/
def scan {α β : Type*} (node : α → List β → Option β) :
    List α → List β → Option (List β)
  | [], values => some values
  | head :: tail, values => do
      let value ← node head values
      scan node tail (values ++ [value])

private theorem scan_map {α β γ : Type*} (decode : α → List β → Option β)
    (eval : α → List γ → Option γ) (f : β → γ)
    (step : ∀ node prior, eval node (prior.map f) = (decode node prior).map f)
    (nodes : List α) (prior : List β) :
    scan eval nodes (prior.map f) = (scan decode nodes prior).map (List.map f) := by
  induction nodes generalizing prior with
  | nil => rfl
  | cons head tail ih =>
    simp only [scan, step]
    cases hd : decode head prior with
    | none => rfl
    | some value => simpa [List.map_append] using ih (prior ++ [value])

private theorem scan_length {α β : Type*} (node : α → List β → Option β)
    (nodes : List α) (prior result : List β) (h : scan node nodes prior = some result) :
    result.length = prior.length + nodes.length := by
  induction nodes generalizing prior with
  | nil =>
    have he : prior = result := Option.some.inj h
    simp [← he]
  | cons head tail ih =>
    simp only [scan] at h
    cases hn : node head prior with
    | none => simp [hn] at h
    | some value =>
      have ht := ih (prior ++ [value]) (by simpa [hn] using h)
      simp only [List.length_append, List.length_cons, List.length_nil] at *
      omega

def Numeric.decode (n : ℕ) : Numeric → List (Expr (Fin n)) → Option (Expr (Fin n))
  | .constant value, _ => some (.constant value)
  | .coordinate i, _ => if h : i < n then some (.coordinate ⟨i, h⟩) else none
  | .min a b, prior => return .min (← prior[a]?) (← prior[b]?)
  | .max a b, prior => return .max (← prior[a]?) (← prior[b]?)
  | .satAdd a b cap, prior => return .satAdd cap (← prior[a]?) (← prior[b]?)

def Numeric.eval {n : ℕ} (s : Fin n → ℕ) : Numeric → List ℕ → Option ℕ
  | .constant value, _ => some value
  | .coordinate i, _ => if h : i < n then some (s ⟨i, h⟩) else none
  | .min a b, prior => return Nat.min (← prior[a]?) (← prior[b]?)
  | .max a b, prior => return Nat.max (← prior[a]?) (← prior[b]?)
  | .satAdd a b cap, prior => return Nat.min cap ((← prior[a]?) + (← prior[b]?))

private theorem Numeric.eval_decode {n : ℕ} (s : Fin n → ℕ)
    (node : Numeric) (prior : List (Expr (Fin n))) :
    node.eval s (prior.map (·.eval s)) = (node.decode n prior).map (·.eval s) := by
  cases node <;> simp [Numeric.eval, Numeric.decode, List.getElem?_map, Expr.eval, Option.bind_map]

/-- The table evaluator agrees with every decoded tree, including refusal paths. -/
theorem numeric_eval_decode {n : ℕ} (nodes : List Numeric) (s : Fin n → ℕ) :
    scan (Numeric.eval s) nodes [] =
      (scan (Numeric.decode n) nodes []).map (List.map (·.eval s)) :=
  scan_map _ _ _ (Numeric.eval_decode s) nodes []

theorem numeric_decode_length {n : ℕ} (nodes : List Numeric) (trees : List (Expr (Fin n)))
    (h : scan (Numeric.decode n) nodes [] = some trees) : trees.length = nodes.length := by
  simpa using scan_length (Numeric.decode n) nodes [] trees h

def Boolean.decode {n : ℕ} (numeric : List (Expr (Fin n))) :
    Boolean → List (Guard (Fin n)) → Option (Guard (Fin n))
  | .constant value, _ => some (.constant value)
  | .le a b, _ => return .le (← numeric[a]?) (← numeric[b]?)
  | .eq a b, _ => return .eq (← numeric[a]?) (← numeric[b]?)
  | .not a, prior => return .not (← prior[a]?)
  | .and a b, prior => return .and (← prior[a]?) (← prior[b]?)
  | .or a b, prior => return .or (← prior[a]?) (← prior[b]?)

def Boolean.eval (numeric : List ℕ) : Boolean → List Bool → Option Bool
  | .constant value, _ => some value
  | .le a b, _ => return decide ((← numeric[a]?) ≤ (← numeric[b]?))
  | .eq a b, _ => return decide ((← numeric[a]?) = (← numeric[b]?))
  | .not a, prior => return !(← prior[a]?)
  | .and a b, prior => return (← prior[a]?) && (← prior[b]?)
  | .or a b, prior => return (← prior[a]?) || (← prior[b]?)

private theorem Boolean.eval_decode {n : ℕ} (s : Fin n → ℕ)
    (numeric : List (Expr (Fin n))) (node : Boolean) (prior : List (Guard (Fin n))) :
    node.eval (numeric.map (·.eval s)) (prior.map (·.eval s)) =
      (node.decode numeric prior).map (·.eval s) := by
  cases node <;> simp [Boolean.eval, Boolean.decode, List.getElem?_map, Guard.eval, Option.bind_map]

/-- Guards share the numeric table and the same pre-step state as demands. -/
theorem boolean_eval_decode {n : ℕ} (nodes : List Boolean)
    (numeric : List (Expr (Fin n))) (s : Fin n → ℕ) :
    scan (Boolean.eval (numeric.map (·.eval s))) nodes [] =
      (scan (Boolean.decode numeric) nodes []).map (List.map (·.eval s)) :=
  scan_map _ _ _ (Boolean.eval_decode s numeric) nodes []

theorem boolean_decode_length {n : ℕ} (nodes : List Boolean)
    (numeric : List (Expr (Fin n))) (trees : List (Guard (Fin n)))
    (h : scan (Boolean.decode numeric) nodes [] = some trees) : trees.length = nodes.length := by
  simpa using scan_length (Boolean.decode numeric) nodes [] trees h

end MinervaOrder.RankedForest

/-- info: 'MinervaOrder.RankedForest.numeric_eval_decode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RankedForest.numeric_eval_decode

/-- info: 'MinervaOrder.RankedForest.numeric_decode_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RankedForest.numeric_decode_length

/-- info: 'MinervaOrder.RankedForest.boolean_eval_decode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RankedForest.boolean_eval_decode

/-- info: 'MinervaOrder.RankedForest.boolean_decode_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RankedForest.boolean_decode_length
