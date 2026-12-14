import MinervaOrder.FutureEvidenceCoefficientNative

/-!
# Boundary cases for joint coefficient realization
-/

namespace MinervaOrder.FutureEvidence.Polynomial.Coefficients.Examples

def properInterval : System 0 1 2 where
  equations := []
  negative := Fin.cases [⟨.var 0, .empty⟩] (fun _ => [⟨.var 0, .const none⟩])
  current := [(0, false)]

theorem properInterval_realizes :
    properInterval.Realizes (fun _ => (.var 0 : Formula 0 1)) := by
  refine ⟨by simp [properInterval], ?_, ?_⟩
  · intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · refine ⟨⟨.var 0, .empty⟩, by simp [properInterval], ?_⟩
      apply (Equation.not_holds_iff _ _).mpr
      exact ⟨Fin.elim0, fun _ => true, by decide⟩
    · refine ⟨⟨.var 0, .const none⟩, by simp [properInterval], ?_⟩
      apply (Equation.not_holds_iff _ _).mpr
      exact ⟨Fin.elim0, fun _ => false, by decide⟩
  · intro observation member
    obtain rfl := List.mem_singleton.mp member
    rfl

theorem properInterval_requires_fresh :
    ¬ ∃ coefficients : Fin 1 → Formula 0 0, properInterval.Realizes coefficients := by
  rintro ⟨coefficients, valid⟩
  have nonzero : ¬ (Equation.mk (.var 0) .empty : Equation 0 1).Holds coefficients := by
    simpa [properInterval] using valid.negative 0
  have nontop : ¬ (Equation.mk (.var 0) (.const none) : Equation 0 1).Holds coefficients := by
    have member := valid.negative (Fin.succ 0)
    change ∃ e ∈ [Equation.mk (.var 0) (.const none)], ¬ e.Holds coefficients at member
    simpa using member
  obtain ⟨fixed₀, input₀, low⟩ := (Equation.not_holds_iff _ _).mp nonzero
  obtain ⟨fixed₁, input₁, high⟩ := (Equation.not_holds_iff _ _).mp nontop
  have fixed : fixed₁ = fixed₀ := by funext i; exact Fin.elim0 i
  have input : input₁ = input₀ := by funext i; exact Fin.elim0 i
  simp only [fixed, input, Formula.eval, Expr.truth, constantBits] at low high
  cases value : (coefficients 0).truth (constantBits fixed₀) input₀ <;> simp_all

theorem zero_clauses_remove_all_fresh (p : Formula 0 1) :
    Formula.eval (p.substitute (selector (clauses := 0) Fin.elim0)) Fin.elim0 Fin.elim0 =
      p.eval Fin.elim0 (fun _ => false) := by
  have empty : (fun _ : Fin 0 => false) = Fin.elim0 := by funext i; exact Fin.elim0 i
  simpa only [compress, empty] using
    compress_eval_zero (arity := 1) (clauses := 0) Fin.elim0 (fun _ => p) 0 Fin.elim0

def triangle : System 0 3 2 where
  equations := [⟨.inter (.var 0) (.var 1), .var 2⟩]
  negative := Fin.cases [⟨.var 0, .var 2⟩] (fun _ => [⟨.var 1, .var 2⟩])
  current := [(0, false), (1, false), (2, false)]

def triangleCoefficients : Fin 3 → Formula 0 2 :=
  Fin.cases (.var 0) (Fin.cases (.var 1) (fun _ => .inter (.var 0) (.var 1)))

theorem triangle_realizes : triangle.Realizes triangleCoefficients := by
  refine ⟨?_, ?_, ?_⟩
  · intro e member
    obtain rfl := List.mem_singleton.mp member
    intro fixed input
    rfl
  · intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · refine ⟨⟨.var 0, .var 2⟩, by simp [triangle], ?_⟩
      apply (Equation.not_holds_iff _ _).mpr
      exact ⟨Fin.elim0, Fin.cases true (fun _ => false), by decide⟩
    · refine ⟨⟨.var 1, .var 2⟩, by simp [triangle], ?_⟩
      apply (Equation.not_holds_iff _ _).mpr
      exact ⟨Fin.elim0, Fin.cases false (fun _ => true), by decide⟩
  · intro observation member
    simp only [triangle, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> rfl

theorem emitted_occurrences_before_deduplication {Atom : Type*} [DecidableEq Atom]
    {root : Finset Atom} (layout : Layout Atom 1 1 root) :
    (Formula.word (.inter (.union (.const (some 0)) (.var 0))
      (.union (.const (some 0)) (.var 0))) layout).length = 4 := by
  rw [Formula.word_length]
  rfl

end MinervaOrder.FutureEvidence.Polynomial.Coefficients.Examples

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Examples.properInterval_realizes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Examples.properInterval_realizes

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Examples.properInterval_requires_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Examples.properInterval_requires_fresh

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Examples.zero_clauses_remove_all_fresh' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Examples.zero_clauses_remove_all_fresh

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Examples.triangle_realizes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Examples.triangle_realizes

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Examples.emitted_occurrences_before_deduplication' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Examples.emitted_occurrences_before_deduplication
