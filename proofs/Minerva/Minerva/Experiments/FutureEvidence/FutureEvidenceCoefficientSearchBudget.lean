import Minerva.Experiments.FutureEvidence.FutureEvidenceCoefficientSearch

/-!
# Candidate-limited coefficient search

A limit counts candidate validations only. Exhausting it carries no assertion
of unsatisfiability. Enumeration, formula evaluation, and allocation require
separate resource accounting in a generated implementation.
-/

namespace MinervaOrder.FutureEvidence.Polynomial.Coefficients

variable {static arity clauses : Nat}

namespace CoefficientSearch

inductive ScanResult (system : System static arity clauses)
    (candidates : List (BoundsCandidate static arity clauses)) where
  | found (bounds : CommonBounds system)
  | finished (invalid : ∀ candidate ∈ candidates, ¬ candidate.Valid system)
  | limitReached

def ScanResult.isLimited {system : System static arity clauses}
    {candidates : List (BoundsCandidate static arity clauses)} : ScanResult system candidates → Bool
  | .limitReached => true
  | .found _ | .finished _ => false

def scan (system : System static arity clauses) :
    Nat → (candidates : List (BoundsCandidate static arity clauses)) → ScanResult system candidates
  | _, [] => .finished (by simp)
  | 0, _ :: _ => .limitReached
  | limit + 1, candidate :: rest =>
      if valid : candidate.Valid system then .found (candidate.attach valid)
      else match scan system limit rest with
        | .found bounds => .found bounds
        | .finished invalid => .finished (by
            intro entry member
            rcases List.mem_cons.mp member with rfl | member
            · exact valid
            · exact invalid entry member)
        | .limitReached => .limitReached

theorem scan_agrees_find (system : System static arity clauses)
    (candidates : List (BoundsCandidate static arity clauses)) (limit : Nat) :
    match scan system limit candidates with
    | .found bounds => find system candidates = some bounds
    | .finished _ => find system candidates = none
    | .limitReached => True := by
  induction candidates generalizing limit with
  | nil => simp [scan, find]
  | cons candidate rest ih =>
    cases limit with
    | zero => trivial
    | succ limit =>
      by_cases valid : candidate.Valid system
      · simp [scan, find, valid]
      · simp only [scan, find, valid, ↓reduceDIte]
        have agree := ih limit
        cases result : scan system limit rest <;> simp_all

theorem scan_not_limited (system : System static arity clauses)
    (candidates : List (BoundsCandidate static arity clauses)) (limit : Nat)
    (enough : candidates.length ≤ limit) : (scan system limit candidates).isLimited = false := by
  induction candidates generalizing limit with
  | nil => simp [scan, ScanResult.isLimited]
  | cons candidate rest ih =>
    cases limit with
    | zero => simp at enough
    | succ limit =>
      have tail := ih limit (Nat.le_of_succ_le_succ enough)
      by_cases valid : candidate.Valid system
      · simp [scan, valid, ScanResult.isLimited]
      · simp only [scan, valid, ↓reduceDIte]
        cases scanned : scan system limit rest <;>
          simp_all [ScanResult.isLimited]

end CoefficientSearch

inductive SearchOutcome (system : System static arity clauses) where
  | found (bounds : CommonBounds system)
  | unsatisfiable (impossible :
      ¬ ∃ fresh, ∃ coefficients : Fin arity → Formula static fresh, system.Realizes coefficients)
  | limitReached

def SearchOutcome.isLimited {system : System static arity clauses} : SearchOutcome system → Bool
  | .limitReached => true
  | .found _ | .unsatisfiable _ => false

def System.search (system : System static arity clauses) (candidateLimit : Nat) : SearchOutcome system :=
  match CoefficientSearch.scan system candidateLimit (CoefficientSearch.enumerate static arity clauses) with
  | .found bounds => .found bounds
  | .finished invalid => .unsatisfiable (by
      intro solvable
      obtain ⟨candidate, member, valid⟩ := (CoefficientSearch.enumerate_complete system).mp
        (system.realizable_iff_commonBounds.mp solvable)
      exact invalid candidate member valid)
  | .limitReached => .limitReached

theorem System.search_found_agrees (system : System static arity clauses) (candidateLimit : Nat)
    (bounds : CommonBounds system) (returned : system.search candidateLimit = .found bounds) :
    system.solve = some bounds := by
  have agree := CoefficientSearch.scan_agrees_find system
    (CoefficientSearch.enumerate static arity clauses) candidateLimit
  unfold search at returned
  cases result : CoefficientSearch.scan system candidateLimit
      (CoefficientSearch.enumerate static arity clauses) with
  | found chosen =>
    simp only [result, SearchOutcome.found.injEq] at returned
    subst chosen
    simpa [solve, result] using agree
  | finished _ => simp [result] at returned
  | limitReached => simp [result] at returned

theorem System.search_not_limited (system : System static arity clauses) (candidateLimit : Nat)
    (enough : (CoefficientSearch.enumerate static arity clauses).length ≤ candidateLimit) :
    (system.search candidateLimit).isLimited = false := by
  have scanned := CoefficientSearch.scan_not_limited system _ candidateLimit enough
  unfold search
  cases outcome : CoefficientSearch.scan system candidateLimit
      (CoefficientSearch.enumerate static arity clauses) <;>
    simp_all [SearchOutcome.isLimited, CoefficientSearch.ScanResult.isLimited]

theorem System.search_complete (system : System static arity clauses) (candidateLimit : Nat)
    (enough : (CoefficientSearch.enumerate static arity clauses).length ≤ candidateLimit) :
    (∃ bounds, system.search candidateLimit = .found bounds) ↔
      ∃ fresh, ∃ coefficients : Fin arity → Formula static fresh, system.Realizes coefficients := by
  constructor
  · rintro ⟨bounds, _⟩
    exact ⟨clauses, bounds.code, bounds.realizes⟩
  · intro solvable
    have not_limited := system.search_not_limited candidateLimit enough
    cases outcome : system.search candidateLimit with
    | found bounds => exact ⟨bounds, rfl⟩
    | unsatisfiable impossible => exact False.elim (impossible solvable)
    | limitReached => simp [outcome, SearchOutcome.isLimited] at not_limited

end MinervaOrder.FutureEvidence.Polynomial.Coefficients

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CoefficientSearch.scan_agrees_find' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CoefficientSearch.scan_agrees_find

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CoefficientSearch.scan_not_limited' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CoefficientSearch.scan_not_limited

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.System.search_found_agrees' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.System.search_found_agrees

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.System.search_not_limited' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.System.search_not_limited

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.System.search_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.System.search_complete

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CoefficientSearch.scan' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CoefficientSearch.scan

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.System.search' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.System.search
