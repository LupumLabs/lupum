import MinervaOrder.FutureEvidenceCoefficientNative

/-!
# Common static bounds for simultaneous coefficient solutions

The same selector valuation chooses a whole static tuple. In particular, two
active selectors choose the common upper tuple rather than joining middle
tuples that need not remain solutions of the equations.
-/

namespace MinervaOrder.FutureEvidence.Polynomial.Coefficients

variable {static fresh arity clauses : Nat}

theorem Formula.eval_mono (p : Formula static fresh) (fixed : Fin static → Bool)
    {lower upper : Fin fresh → Bool} (below : ∀ i, lower i ≤ upper i) :
    p.eval fixed lower ≤ p.eval fixed upper := by
  induction p with
  | var i => exact below i
  | empty | const _ => exact le_refl _
  | union p q hp hq => exact sup_le_sup hp hq
  | inter p q hp hq => exact inf_le_inf hp hq

def Formula.specializeFresh (p : Formula static fresh) (input : Fin fresh → Bool) :
    Formula static 0 :=
  p.substitute (fun i => if input i then .const none else .empty)

theorem Formula.eval_specializeFresh (p : Formula static fresh) (input : Fin fresh → Bool)
    (fixed : Fin static → Bool) (empty : Fin 0 → Bool) :
    (p.specializeFresh input).eval fixed empty = p.eval fixed input := by
  rw [specializeFresh, Formula.eval_substitute]
  congr 1
  funext i
  cases input i <;> rfl

def Formula.lift (p : Formula static 0) : Formula static fresh := p.substitute Fin.elim0

theorem Formula.eval_lift (p : Formula static 0) (fixed : Fin static → Bool)
    (input : Fin fresh → Bool) :
    (p.lift : Formula static fresh).eval fixed input = p.eval fixed Fin.elim0 := by
  rw [lift, Formula.eval_substitute]
  congr 1
  funext i
  exact Fin.elim0 i

def Formula.Below (p q : Formula static 0) : Prop :=
  ∀ fixed, p.eval fixed Fin.elim0 ≤ q.eval fixed Fin.elim0

structure CommonBounds (system : System static arity clauses) where
  low : Fin arity → Formula static 0
  high : Fin arity → Formula static 0
  middle : Fin clauses → Fin arity → Formula static 0
  low_equations : ∀ e ∈ system.equations, e.Holds low
  high_equations : ∀ e ∈ system.equations, e.Holds high
  middle_equations : ∀ j e, e ∈ system.equations → e.Holds (middle j)
  low_high : ∀ i, (low i).Below (high i)
  low_middle : ∀ j i, (low i).Below (middle j i)
  middle_high : ∀ j i, (middle j i).Below (high i)
  negative : ∀ j, ∃ e ∈ system.negative j, ¬ e.Holds (middle j)
  current : ∀ observation ∈ system.current,
    (low observation.1).eval (fun _ => false) Fin.elim0 = observation.2

theorem System.Realizes.exists_commonBounds (system : System static arity clauses)
    (coefficients : Fin arity → Formula static fresh) (valid : system.Realizes coefficients) :
    Nonempty (CommonBounds system) := by
  classical
  choose equation member different using valid.negative
  have separated := fun j => (Equation.not_holds_iff (equation j) coefficients).mp (different j)
  choose fixed witness separate using separated
  let specialized (input : Fin fresh → Bool) := fun i => (coefficients i).specializeFresh input
  have equations (input : Fin fresh → Bool) : ∀ e ∈ system.equations, e.Holds (specialized input) := by
    intro e member
    exact e.holds_substitute coefficients _ (valid.equations e member)
  refine ⟨⟨specialized (fun _ => false), specialized (fun _ => true), fun j => specialized (witness j),
    equations _, equations _, fun j => equations (witness j), ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i fixed
    simp only [specialized, Formula.eval_specializeFresh]
    exact (coefficients i).eval_mono fixed (fun _ => Bool.false_le _)
  · intro j i fixed
    simp only [specialized, Formula.eval_specializeFresh]
    exact (coefficients i).eval_mono fixed (fun _ => Bool.false_le _)
  · intro j i fixed
    simp only [specialized, Formula.eval_specializeFresh]
    exact (coefficients i).eval_mono fixed (fun _ => Bool.le_true _)
  · intro j
    refine ⟨equation j, member j, (Equation.not_holds_iff _ _).mpr ?_⟩
    refine ⟨fixed j, Fin.elim0, ?_⟩
    simpa only [specialized, Formula.eval_specializeFresh] using separate j
  · intro observation member
    simpa only [specialized, Formula.eval_specializeFresh] using valid.current observation member

def joinTerms {count : Nat} (terms : Fin count → Formula static fresh) : Formula static fresh :=
  (joinSelectors (fun _ => true) (List.finRange count)).substitute terms

theorem joinTerms_eval {count : Nat} (terms : Fin count → Formula static fresh)
    (fixed : Fin static → Bool) (input : Fin fresh → Bool) :
    (joinTerms terms).eval fixed input =
      (List.finRange count).any (fun i => (terms i).eval fixed input) := by
  rw [joinTerms, Formula.eval_substitute, joinSelectors_eval]
  simp

def twoSelectors : Formula static clauses :=
  joinTerms (fun i : Fin clauses => joinTerms (fun j : Fin clauses =>
    if i < j then .inter (.var i) (.var j) else .empty))

def TwoActive (input : Fin clauses → Bool) : Prop :=
  ∃ i j, i < j ∧ input i = true ∧ input j = true

theorem twoSelectors_eval (fixed : Fin static → Bool) (input : Fin clauses → Bool) :
    (twoSelectors : Formula static clauses).eval fixed input = true ↔ TwoActive input := by
  simp only [twoSelectors, joinTerms_eval, List.any_eq_true, List.mem_finRange, true_and]
  simp only [TwoActive]
  apply exists_congr
  intro i
  apply exists_congr
  intro j
  split_ifs <;> simp_all [Formula.eval, Expr.truth]

theorem selector_cases (input : Fin clauses → Bool) :
    input = (fun _ => false) ∨ (∃ j, input = fun i => decide (i = j)) ∨ TwoActive input := by
  classical
  by_cases pair : TwoActive input
  · exact Or.inr (Or.inr pair)
  by_cases active : ∃ j, input j = true
  · obtain ⟨j, present⟩ := active
    refine Or.inr (Or.inl ⟨j, ?_⟩)
    funext i
    by_cases same : i = j
    · subst i
      simp [present]
    · have absent : input i = false := by
        cases value : input i with
        | false => rfl
        | true =>
          apply False.elim
          rcases lt_or_gt_of_ne same with before | after
          · exact pair ⟨i, j, before, value, present⟩
          · exact pair ⟨j, i, after, present, value⟩
      simp [same, absent]
  · apply Or.inl
    funext i
    cases value : input i with
    | false => rfl
    | true => exact False.elim (active ⟨i, value⟩)

variable {system : System static arity clauses}

def CommonBounds.code (bounds : CommonBounds system) (i : Fin arity) : Formula static clauses :=
  .union (.union (bounds.low i).lift
    (joinTerms (fun j => .inter (.var j) (bounds.middle j i).lift)))
    (.inter twoSelectors (bounds.high i).lift)

theorem CommonBounds.code_eval (bounds : CommonBounds system) (i : Fin arity)
    (fixed : Fin static → Bool) (input : Fin clauses → Bool) :
    (bounds.code i).eval fixed input =
      ((bounds.low i).eval fixed Fin.elim0 ||
        (List.finRange clauses).any (fun j => input j && (bounds.middle j i).eval fixed Fin.elim0) ||
        ((twoSelectors : Formula static clauses).eval fixed input && (bounds.high i).eval fixed Fin.elim0)) := by
  change ((bounds.low i).lift.eval fixed input ||
    (joinTerms (fun j => .inter (.var j) (bounds.middle j i).lift)).eval fixed input ||
    ((twoSelectors : Formula static clauses).eval fixed input && (bounds.high i).lift.eval fixed input)) = _
  rw [Formula.eval_lift, Formula.eval_lift, joinTerms_eval]
  congr 2
  apply congrArg (List.any (List.finRange clauses))
  funext j
  change (input j && (bounds.middle j i).lift.eval fixed input) = _
  rw [Formula.eval_lift]

theorem CommonBounds.code_zero (bounds : CommonBounds system) (i : Fin arity)
    (fixed : Fin static → Bool) :
    (bounds.code i).eval fixed (fun _ => false) = (bounds.low i).eval fixed Fin.elim0 := by
  have zero : (twoSelectors : Formula static clauses).eval fixed (fun _ => false) = false := by
    apply Bool.eq_false_iff.mpr
    simp [twoSelectors_eval, TwoActive]
  simp [code_eval, zero]

theorem CommonBounds.code_single (bounds : CommonBounds system) (i : Fin arity)
    (fixed : Fin static → Bool) (j : Fin clauses) :
    (bounds.code i).eval fixed (fun k => decide (k = j)) = (bounds.middle j i).eval fixed Fin.elim0 := by
  have zero : (twoSelectors : Formula static clauses).eval fixed (fun k => decide (k = j)) = false := by
    apply Bool.eq_false_iff.mpr
    simp [twoSelectors_eval, TwoActive]
  rw [code_eval, zero]
  have selected : (List.finRange clauses).any
      (fun k => decide (k = j) && (bounds.middle k i).eval fixed Fin.elim0) =
      (bounds.middle j i).eval fixed Fin.elim0 := by
    apply Bool.eq_iff_iff.mpr
    simp
  rw [selected]
  simp only [Bool.false_and, Bool.or_false]
  exact sup_eq_right.mpr (bounds.low_middle j i fixed)

theorem CommonBounds.code_pair (bounds : CommonBounds system) (i : Fin arity)
    (fixed : Fin static → Bool) (input : Fin clauses → Bool) (pair : TwoActive input) :
    (bounds.code i).eval fixed input = (bounds.high i).eval fixed Fin.elim0 := by
  have high := (twoSelectors_eval fixed input).mpr pair
  rw [code_eval, high, Bool.true_and]
  apply sup_eq_right.mpr
  apply sup_le (bounds.low_high i fixed)
  apply Bool.le_iff_imp.mpr
  intro active
  obtain ⟨j, _, bits⟩ := List.any_eq_true.mp active
  exact Bool.le_iff_imp.mp (bounds.middle_high j i fixed) (Bool.and_eq_true_iff.mp bits).2

theorem CommonBounds.realizes (bounds : CommonBounds system) : system.Realizes bounds.code := by
  refine ⟨?_, ?_, ?_⟩
  · intro e member fixed input
    rcases selector_cases input with rfl | ⟨j, rfl⟩ | pair
    · simpa only [code_zero] using bounds.low_equations e member fixed Fin.elim0
    · simpa only [code_single] using bounds.middle_equations j e member fixed Fin.elim0
    · simpa only [bounds.code_pair _ _ _ pair] using bounds.high_equations e member fixed Fin.elim0
  · intro j
    obtain ⟨e, member, different⟩ := bounds.negative j
    obtain ⟨fixed, empty, separate⟩ := (Equation.not_holds_iff _ _).mp different
    have unique : empty = Fin.elim0 := by funext i; exact Fin.elim0 i
    subst empty
    refine ⟨e, member, (Equation.not_holds_iff _ _).mpr ⟨fixed, fun k => decide (k = j), ?_⟩⟩
    simpa only [code_single] using separate
  · intro observation member
    rw [code_zero]
    exact bounds.current observation member

theorem System.realizable_iff_commonBounds (system : System static arity clauses) :
    (∃ fresh, ∃ coefficients : Fin arity → Formula static fresh, system.Realizes coefficients) ↔
      Nonempty (CommonBounds system) := by
  constructor
  · rintro ⟨fresh, coefficients, valid⟩
    exact valid.exists_commonBounds system coefficients
  · rintro ⟨bounds⟩
    exact ⟨clauses, bounds.code, bounds.realizes⟩

theorem CommonBounds.native_realizes {Atom : Type*} [DecidableEq Atom] {root : Finset Atom}
    (bounds : CommonBounds system) (layout : Layout Atom static clauses root) :
    system.NativeRealizes bounds.code layout :=
  (system.nativeRealizes_iff bounds.code layout).mpr bounds.realizes

end MinervaOrder.FutureEvidence.Polynomial.Coefficients

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Formula.eval_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Formula.eval_mono

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Formula.eval_specializeFresh' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Formula.eval_specializeFresh

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Formula.eval_lift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Formula.eval_lift

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.System.Realizes.exists_commonBounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.System.Realizes.exists_commonBounds

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.joinTerms_eval' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.joinTerms_eval

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.twoSelectors_eval' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.twoSelectors_eval

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.selector_cases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.selector_cases

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CommonBounds.code_eval' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CommonBounds.code_eval

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CommonBounds.code_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CommonBounds.code_zero

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CommonBounds.code_single' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CommonBounds.code_single

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CommonBounds.code_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CommonBounds.code_pair

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CommonBounds.realizes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CommonBounds.realizes

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.System.realizable_iff_commonBounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.System.realizable_iff_commonBounds

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CommonBounds.native_realizes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CommonBounds.native_realizes

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CommonBounds.code' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CommonBounds.code
