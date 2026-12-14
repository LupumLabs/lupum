import MinervaOrder.FutureEvidenceCoefficientConstraints

/-!
# One fresh generator per negative clause

A single substitution compresses every coefficient simultaneously. It fixes
static generators and retains both selected separating valuations and the
all-zero fresh valuation. No independent choice of coefficient solutions is
permitted.
-/

namespace MinervaOrder.FutureEvidence.Polynomial.Coefficients

variable {static fresh arity clauses : Nat}

def joinSelectors (selected : Fin clauses → Bool) : List (Fin clauses) → Formula static clauses
  | [] => .empty
  | j :: rest => .union (if selected j then .var j else .empty) (joinSelectors selected rest)

theorem joinSelectors_eval (selected : Fin clauses → Bool) (indices : List (Fin clauses))
    (fixed : Fin static → Bool) (input : Fin clauses → Bool) :
    (joinSelectors selected indices).eval fixed input =
      indices.any (fun j => selected j && input j) := by
  induction indices with
  | nil => rfl
  | cons j rest ih =>
    cases same : selected j <;>
      simp [joinSelectors, Formula.eval, Expr.truth, same, ← ih]

def selector (witness : Fin clauses → Fin fresh → Bool) (i : Fin fresh) :
    Formula static clauses :=
  joinSelectors (fun j => witness j i) (List.finRange clauses)

theorem selector_eval_zero (witness : Fin clauses → Fin fresh → Bool) (i : Fin fresh)
    (fixed : Fin static → Bool) :
    (selector witness i).eval fixed (fun _ => false) = false := by
  simp [selector, joinSelectors_eval]

theorem selector_eval_single (witness : Fin clauses → Fin fresh → Bool) (i : Fin fresh)
    (fixed : Fin static → Bool) (j : Fin clauses) :
    (selector witness i).eval fixed (fun k => decide (k = j)) = witness j i := by
  rw [selector, joinSelectors_eval]
  apply Bool.eq_iff_iff.mpr
  simp

def compress (witness : Fin clauses → Fin fresh → Bool)
    (coefficients : Fin arity → Formula static fresh) : Fin arity → Formula static clauses :=
  fun i => (coefficients i).substitute (selector witness)

theorem compress_eval (witness : Fin clauses → Fin fresh → Bool)
    (coefficients : Fin arity → Formula static fresh) (i : Fin arity)
    (fixed : Fin static → Bool) (input : Fin clauses → Bool) :
    (compress witness coefficients i).eval fixed input =
      (coefficients i).eval fixed (fun k => (selector witness k).eval fixed input) :=
  Formula.eval_substitute _ _ _ _

theorem compress_eval_zero (witness : Fin clauses → Fin fresh → Bool)
    (coefficients : Fin arity → Formula static fresh) (i : Fin arity)
    (fixed : Fin static → Bool) :
    (compress witness coefficients i).eval fixed (fun _ => false) =
      (coefficients i).eval fixed (fun _ => false) := by
  simp only [compress_eval, selector_eval_zero]

theorem compress_eval_single (witness : Fin clauses → Fin fresh → Bool)
    (coefficients : Fin arity → Formula static fresh) (i : Fin arity)
    (fixed : Fin static → Bool) (j : Fin clauses) :
    (compress witness coefficients i).eval fixed (fun k => decide (k = j)) =
      (coefficients i).eval fixed (witness j) := by
  simp only [compress_eval, selector_eval_single]

theorem Equation.holds_compress (e : Equation static arity)
    (witness : Fin clauses → Fin fresh → Bool)
    (coefficients : Fin arity → Formula static fresh) (holds : e.Holds coefficients) :
    e.Holds (compress witness coefficients) :=
  e.holds_substitute coefficients (selector witness) holds

theorem System.Realizes.exists_compressed (system : System static arity clauses)
    (coefficients : Fin arity → Formula static fresh) (realizes : system.Realizes coefficients) :
    ∃ compressed : Fin arity → Formula static clauses,
      system.Realizes compressed ∧
      ∀ i fixed, (compressed i).eval fixed (fun _ => false) =
        (coefficients i).eval fixed (fun _ => false) := by
  classical
  choose equations member different using realizes.negative
  have separated := fun j => (Equation.not_holds_iff (equations j) coefficients).mp (different j)
  choose fixed witness separate using separated
  refine ⟨compress witness coefficients, ⟨?_, ?_, ?_⟩, compress_eval_zero witness coefficients⟩
  · intro e he
    exact e.holds_compress witness coefficients (realizes.equations e he)
  · intro j
    refine ⟨equations j, member j, ?_⟩
    apply (Equation.not_holds_iff _ _).mpr
    refine ⟨fixed j, fun k => decide (k = j), ?_⟩
    simpa only [compress_eval_single] using separate j
  · intro observation member
    rw [compress_eval_zero]
    exact realizes.current observation member

theorem System.realizable_iff_bounded (system : System static arity clauses) :
    (∃ fresh, ∃ coefficients : Fin arity → Formula static fresh, system.Realizes coefficients) ↔
      ∃ coefficients : Fin arity → Formula static clauses, system.Realizes coefficients := by
  constructor
  · rintro ⟨fresh, coefficients, realizes⟩
    obtain ⟨compressed, valid, _⟩ := realizes.exists_compressed system coefficients
    exact ⟨compressed, valid⟩
  · rintro ⟨coefficients, realizes⟩
    exact ⟨clauses, coefficients, realizes⟩

end MinervaOrder.FutureEvidence.Polynomial.Coefficients

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.joinSelectors_eval' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.joinSelectors_eval

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.selector_eval_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.selector_eval_zero

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.selector_eval_single' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.selector_eval_single

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.compress_eval' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.compress_eval

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.compress_eval_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.compress_eval_zero

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.compress_eval_single' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.compress_eval_single

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Equation.holds_compress' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Equation.holds_compress

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.System.Realizes.exists_compressed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.System.Realizes.exists_compressed

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.System.realizable_iff_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.System.realizable_iff_bounded
