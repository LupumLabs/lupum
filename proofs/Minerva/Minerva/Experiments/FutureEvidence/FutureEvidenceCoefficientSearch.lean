import Minerva.Experiments.FutureEvidence.FutureEvidenceCoefficientSections

/-!
# Complete finite search for joint coefficient solutions

Candidates carry raw static formulas. Validation supplies the common-bounds
proofs without changing those formulas. Exhaustive search uses a finite covering
list; its size is a mathematical count, not a machine resource guarantee.
-/

namespace MinervaOrder.FutureEvidence.Polynomial.Coefficients

variable {static arity clauses : Nat}

structure BoundsCandidate (static arity clauses : Nat) where
  low : Fin arity → Formula static 0
  high : Fin arity → Formula static 0
  middle : Fin clauses → Fin arity → Formula static 0

def BoundsCandidate.Valid (candidate : BoundsCandidate static arity clauses)
    (system : System static arity clauses) : Prop :=
  (∀ e ∈ system.equations, e.Holds candidate.low) ∧
  (∀ e ∈ system.equations, e.Holds candidate.high) ∧
  (∀ j e, e ∈ system.equations → e.Holds (candidate.middle j)) ∧
  (∀ i, (candidate.low i).Below (candidate.high i)) ∧
  (∀ j i, (candidate.low i).Below (candidate.middle j i)) ∧
  (∀ j i, (candidate.middle j i).Below (candidate.high i)) ∧
  (∀ j, ∃ e ∈ system.negative j, ¬ e.Holds (candidate.middle j)) ∧
  (∀ observation ∈ system.current,
    (candidate.low observation.1).eval (fun _ => false) Fin.elim0 = observation.2)

instance BoundsCandidate.validDecidable (candidate : BoundsCandidate static arity clauses)
    (system : System static arity clauses) : Decidable (candidate.Valid system) := by
  unfold BoundsCandidate.Valid Equation.Holds Formula.Below
  infer_instance

def BoundsCandidate.attach {system : System static arity clauses}
    (candidate : BoundsCandidate static arity clauses) (valid : candidate.Valid system) :
    CommonBounds system where
  low := candidate.low
  high := candidate.high
  middle := candidate.middle
  low_equations := valid.1
  high_equations := valid.2.1
  middle_equations := valid.2.2.1
  low_high := valid.2.2.2.1
  low_middle := valid.2.2.2.2.1
  middle_high := valid.2.2.2.2.2.1
  negative := valid.2.2.2.2.2.2.1
  current := valid.2.2.2.2.2.2.2

def CommonBounds.candidate {system : System static arity clauses} (bounds : CommonBounds system) :
    BoundsCandidate static arity clauses := ⟨bounds.low, bounds.high, bounds.middle⟩

theorem BoundsCandidate.attach_erases {system : System static arity clauses}
    (candidate : BoundsCandidate static arity clauses) (valid : candidate.Valid system) :
    (candidate.attach valid).candidate = candidate := rfl

theorem CommonBounds.candidate_valid {system : System static arity clauses}
    (bounds : CommonBounds system) : bounds.candidate.Valid system :=
  ⟨bounds.low_equations, bounds.high_equations, bounds.middle_equations,
    bounds.low_high, bounds.low_middle, bounds.middle_high, bounds.negative, bounds.current⟩

def BoundsCandidate.normalize (candidate : BoundsCandidate static arity clauses) :
    BoundsCandidate static arity clauses where
  low i := StaticSections.normalize (candidate.low i)
  high i := StaticSections.normalize (candidate.high i)
  middle j i := StaticSections.normalize (candidate.middle j i)

theorem BoundsCandidate.normalize_valid (candidate : BoundsCandidate static arity clauses)
    (system : System static arity clauses) : candidate.normalize.Valid system ↔ candidate.Valid system := by
  simp only [Valid, Equation.Holds, Formula.Below, normalize, StaticSections.normalize_eval]

namespace CoefficientSearch

def tuples {α : Type*} (values : List α) : (size : Nat) → List (Fin size → α)
  | 0 => [Fin.elim0]
  | size + 1 => values.flatMap fun head =>
      (tuples values size).map (Fin.cases head)

theorem mem_tuples {α : Type*} (values : List α) {size : Nat} (tuple : Fin size → α) :
    tuple ∈ tuples values size ↔ ∀ i, tuple i ∈ values := by
  induction size with
  | zero =>
    have same : tuple = Fin.elim0 := by funext i; exact Fin.elim0 i
    simp [tuples, same]
  | succ size ih =>
    constructor
    · intro member i
      obtain ⟨head, head_mem, mapped_mem⟩ := List.mem_flatMap.mp member
      obtain ⟨tail, tail_mem, same⟩ := List.mem_map.mp mapped_mem
      subst tuple
      refine Fin.cases head_mem (fun i => (ih tail).mp tail_mem i) i
    · intro member
      apply List.mem_flatMap.mpr
      refine ⟨tuple 0, member 0, List.mem_map.mpr ?_⟩
      refine ⟨fun i => tuple i.succ, (ih _).mpr (fun i => member i.succ), ?_⟩
      funext i
      exact Fin.cases rfl (fun _ => rfl) i

theorem tuples_length {α : Type*} (values : List α) (size : Nat) :
    (tuples values size).length = values.length ^ size := by
  induction size with
  | zero => rfl
  | succ size ih => simp [tuples, List.length_flatMap, ih, pow_succ, Nat.mul_comm]

def enumerate (static arity clauses : Nat) : List (BoundsCandidate static arity clauses) :=
  let sections := tuples (StaticSections.enumerate static) arity
  sections.flatMap fun low => sections.flatMap fun high =>
    (tuples sections clauses).map fun middle => ⟨low, high, middle⟩

theorem mem_enumerate (candidate : BoundsCandidate static arity clauses) :
    candidate ∈ enumerate static arity clauses ↔
      (∀ i, candidate.low i ∈ StaticSections.enumerate static) ∧
      (∀ i, candidate.high i ∈ StaticSections.enumerate static) ∧
      (∀ j i, candidate.middle j i ∈ StaticSections.enumerate static) := by
  simp only [enumerate, List.mem_flatMap, List.mem_map, mem_tuples]
  constructor
  · rintro ⟨low, low_mem, high, high_mem, middle, middle_mem, same⟩
    subst candidate
    exact ⟨low_mem, high_mem, middle_mem⟩
  · rintro ⟨low_mem, high_mem, middle_mem⟩
    exact ⟨candidate.low, low_mem, candidate.high, high_mem, candidate.middle, middle_mem, rfl⟩

theorem normalize_mem (candidate : BoundsCandidate static arity clauses) :
    candidate.normalize ∈ enumerate static arity clauses := by
  apply (mem_enumerate _).mpr
  exact ⟨fun i => StaticSections.normalize_mem _, fun i => StaticSections.normalize_mem _,
    fun j i => StaticSections.normalize_mem _⟩

theorem enumerate_complete (system : System static arity clauses) :
    Nonempty (CommonBounds system) ↔
      ∃ candidate ∈ enumerate static arity clauses, candidate.Valid system := by
  constructor
  · rintro ⟨bounds⟩
    exact ⟨bounds.candidate.normalize, normalize_mem _,
      (bounds.candidate.normalize_valid system).mpr bounds.candidate_valid⟩
  · rintro ⟨candidate, _, valid⟩
    exact ⟨candidate.attach valid⟩

theorem enumerate_length (static arity clauses : Nat) :
    (enumerate static arity clauses).length =
      (2 ^ (2 ^ static)) ^ (arity * (clauses + 2)) := by
  simp [enumerate, List.length_flatMap, tuples_length, StaticSections.enumerate_length,
    Nat.mul_add, pow_add, pow_mul, pow_succ, Nat.mul_assoc, Nat.mul_comm]

def find (system : System static arity clauses) :
    List (BoundsCandidate static arity clauses) → Option (CommonBounds system)
  | [] => none
  | candidate :: rest => if valid : candidate.Valid system then some (candidate.attach valid)
      else find system rest

theorem find_isSome (system : System static arity clauses)
    (candidates : List (BoundsCandidate static arity clauses)) :
    (find system candidates).isSome = true ↔ ∃ candidate ∈ candidates, candidate.Valid system := by
  induction candidates with
  | nil => simp [find]
  | cons candidate rest ih =>
    by_cases valid : candidate.Valid system <;> simp [find, valid, ih]

end CoefficientSearch

def System.solve (system : System static arity clauses) : Option (CommonBounds system) :=
  CoefficientSearch.find system (CoefficientSearch.enumerate static arity clauses)

theorem System.solve_isSome (system : System static arity clauses) :
    system.solve.isSome = true ↔
      ∃ fresh, ∃ coefficients : Fin arity → Formula static fresh, system.Realizes coefficients := by
  rw [solve, CoefficientSearch.find_isSome, ← CoefficientSearch.enumerate_complete,
    system.realizable_iff_commonBounds]

theorem System.solve_eq_none (system : System static arity clauses) :
    system.solve = none ↔
      ¬ ∃ fresh, ∃ coefficients : Fin arity → Formula static fresh, system.Realizes coefficients := by
  rw [← system.solve_isSome]
  cases system.solve <;> simp

end MinervaOrder.FutureEvidence.Polynomial.Coefficients

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.BoundsCandidate.attach_erases' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.BoundsCandidate.attach_erases

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CommonBounds.candidate_valid' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CommonBounds.candidate_valid

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.BoundsCandidate.normalize_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.BoundsCandidate.normalize_valid

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CoefficientSearch.mem_tuples' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CoefficientSearch.mem_tuples

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CoefficientSearch.tuples_length' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CoefficientSearch.tuples_length

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CoefficientSearch.mem_enumerate' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CoefficientSearch.mem_enumerate

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CoefficientSearch.normalize_mem' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CoefficientSearch.normalize_mem

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CoefficientSearch.enumerate_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CoefficientSearch.enumerate_complete

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CoefficientSearch.enumerate_length' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CoefficientSearch.enumerate_length

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CoefficientSearch.find_isSome' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CoefficientSearch.find_isSome

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.System.solve_isSome' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.System.solve_isSome

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.System.solve_eq_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.System.solve_eq_none

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.BoundsCandidate.validDecidable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.BoundsCandidate.validDecidable

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.BoundsCandidate.attach' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.BoundsCandidate.attach

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CoefficientSearch.find' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CoefficientSearch.find

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.System.solve' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.System.solve
