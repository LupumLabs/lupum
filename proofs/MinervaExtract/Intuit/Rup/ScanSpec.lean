import Intuit.Rup.Literal

/-! A left-to-right residual scan preserves the kernel's propagation specification. -/

namespace Intuit.Rup

open Aeneas Aeneas.Std Result intuit MinervaOrder.Intuitionistic.Finite

def residual : rup.replay.Residual → CNF.Rup.Residual
  | .Conflict => .conflict
  | .Unit literal => .unit (Cnf.decode literal)
  | .Multiple => .multiple
  | .Satisfied => .satisfied

def accumulate (state : CNF.Rup.Partial) (current : CNF.Rup.Residual) (literal : CNF.Rup.Lit) : CNF.Rup.Residual :=
  match CNF.Rup.partialValue state literal with
  | some true => .satisfied
  | some false => current
  | none =>
    match current with
    | .conflict => .unit literal
    | .unit other => if literal = other then .unit other else .multiple
    | .multiple => .multiple
    | .satisfied => .satisfied

theorem accumulate_spec (state : CNF.Rup.Partial) (clause : List CNF.Rup.Lit)
    (current : CNF.Rup.Residual) (literal : CNF.Rup.Lit)
    (valid : CNF.Rup.ScanSpec state clause current) :
    CNF.Rup.ScanSpec state (clause ++ [literal]) (accumulate state current literal) := by
  cases known : CNF.Rup.partialValue state literal with
  | none =>
    simp only [accumulate, known]
    cases current with
    | conflict =>
      refine ⟨known, by simp, ?_⟩
      intro other member
      rcases List.mem_append.mp member with previous | appended
      · exact Or.inr (valid other previous)
      · exact Or.inl (by simpa only [List.mem_singleton] using appended)
    | unit other =>
      by_cases same : literal = other
      · simp only [if_pos same]
        refine ⟨valid.1, List.mem_append_left _ valid.2.1, ?_⟩
        intro next member
        rcases List.mem_append.mp member with previous | appended
        · exact valid.2.2 next previous
        · exact Or.inl ((List.mem_singleton.mp appended).trans same)
      · simp only [if_neg same]
        trivial
    | multiple => trivial
    | satisfied =>
      obtain ⟨other, member, truth⟩ := valid
      exact ⟨other, List.mem_append_left _ member, truth⟩
  | some value =>
    cases value with
    | true =>
      simp only [accumulate, known]
      exact ⟨literal, by simp, known⟩
    | false =>
      simp only [accumulate, known]
      cases current with
      | conflict =>
        intro other member
        rcases List.mem_append.mp member with previous | appended
        · exact valid other previous
        · simpa only [List.mem_singleton.mp appended] using known
      | unit other =>
        refine ⟨valid.1, List.mem_append_left _ valid.2.1, ?_⟩
        intro next member
        rcases List.mem_append.mp member with previous | appended
        · exact valid.2.2 next previous
        · exact Or.inr (by simpa only [List.mem_singleton.mp appended] using known)
      | multiple => trivial
      | satisfied =>
        obtain ⟨other, member, truth⟩ := valid
        exact ⟨other, List.mem_append_left _ member, truth⟩

theorem residual_conflict (state : CNF.Rup.Partial) (values : ℕ → Bool) (clause : List CNF.Rup.Lit)
    (valid : CNF.Rup.ScanSpec state clause .conflict) (agrees : CNF.Rup.Compatible state values) :
    ¬∃ literal ∈ clause, literal.value values = true := by
  rintro ⟨literal, member, truth⟩
  have falsity := CNF.Rup.partial_value state values agrees literal false (valid literal member)
  simp [truth] at falsity

theorem residual_unit (state : CNF.Rup.Partial) (values : ℕ → Bool) (clause : List CNF.Rup.Lit)
    (literal : CNF.Rup.Lit) (valid : CNF.Rup.ScanSpec state clause (.unit literal))
    (agrees : CNF.Rup.Compatible state values) (models : ∃ other ∈ clause, other.value values = true) :
    CNF.Rup.partialValue state literal = none ∧ literal.value values = true := by
  obtain ⟨other, member, truth⟩ := models
  refine ⟨valid.1, ?_⟩
  rcases valid.2.2 other member with rfl | falsity
  · exact truth
  · have impossible := CNF.Rup.partial_value state values agrees other false falsity
    simp [truth] at impossible

end Intuit.Rup

/-- info: 'Intuit.Rup.accumulate_spec' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Rup.accumulate_spec

/-- info: 'Intuit.Rup.residual_conflict' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Rup.residual_conflict

/-- info: 'Intuit.Rup.residual_unit' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Rup.residual_unit
