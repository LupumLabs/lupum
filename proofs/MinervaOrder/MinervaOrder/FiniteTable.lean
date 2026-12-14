import Mathlib.Data.List.FinRange

namespace MinervaOrder.FiniteTable

universe u v

/-- Comparison consumes entry codes; interpretation belongs only to its specification. -/
def compare {n : Nat} {Code : Fin n → Type u}
    (equal : ∀ i, Code i → Code i → Bool) (left right : ∀ i, Code i) : Bool :=
  (List.finRange n).all (fun i => equal i (left i) (right i))

theorem compare_eq_true {n : Nat} {Code : Fin n → Type u} {Value : Fin n → Type v}
    (decode : ∀ i, Code i → Value i) (equal : ∀ i, Code i → Code i → Bool)
    (reflects : ∀ i a b, equal i a b = true ↔ decode i a = decode i b)
    (left right : ∀ i, Code i) :
    compare equal left right = true ↔ ∀ i, decode i (left i) = decode i (right i) := by
  simp only [compare, List.all_eq_true, List.mem_finRange, forall_const, reflects]

theorem compare_empty {Code : Fin 0 → Type u}
    (equal : ∀ i, Code i → Code i → Bool) (left right : ∀ i, Code i) :
    compare equal left right = true := rfl

/-- Alignment selects a source entry before its dependent code transport runs. -/
def transport {m n : Nat} {Source : Fin m → Type u} {Target : Fin n → Type v}
    (align : Fin n → Fin m) (entry : ∀ i, Source (align i) → Target i)
    (table : ∀ i, Source i) : ∀ i, Target i :=
  fun i => entry i (table (align i))

end MinervaOrder.FiniteTable

/-- info: 'MinervaOrder.FiniteTable.compare' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FiniteTable.compare

/-- info: 'MinervaOrder.FiniteTable.compare_eq_true' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiniteTable.compare_eq_true

/-- info: 'MinervaOrder.FiniteTable.compare_empty' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FiniteTable.compare_empty

/-- info: 'MinervaOrder.FiniteTable.transport' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FiniteTable.transport
