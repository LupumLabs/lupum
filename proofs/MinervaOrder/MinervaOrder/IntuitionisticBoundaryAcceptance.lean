import MinervaOrder.IntuitionisticBoundaryCircuitDefects

/-! An unsatisfiable boundary circuit proves the universal root claim. -/

namespace MinervaOrder.Intuitionistic.Finite.BoundaryCircuit

open BoundaryAssignment

variable {a n k : ℕ} {F : Frame n}
variable (P : Presentation F) (M : Model F (Fin a)) (code : Program (Fin a) k)
  (root : Fin k) (world : Fin n) (request : RootClaim) (D : List (Signature a code))
  (assignment : Assignment P code)

theorem value_final (s : ℕ) (hs : s < 8) :
    value P M code root world request D assignment (finalBase n k code.impCount D.length + s) =
      (finalGate code root world request D.length ⟨s, hs⟩).eval (atoms P code assignment)
        (value P M code root world request D assignment) := by
  have := value_gate P M code root world request D assignment (.inr (.inr (.inr (.inr (.inr ⟨s, hs⟩)))))
  rwa [pos_final] at this

/-- The four admitted reasons: one of them covers the assignment. -/
def Covered : Prop :=
  rows P M code assignment root world = request.value ∨
    (∃ w, ¬Signature.Local code (profile P M code assignment w)) ∨
    (∃ w v, F.access w v = true ∧
      ¬Signature.Includes code (profile P M code assignment w) (profile P M code assignment v)) ∨
    ∃ w, profile P M code assignment w ∈ D

theorem wrong_root_iff :
    value P M code root world request D assignment
        (if request.value = true then finalBase n k code.impCount D.length + 0
          else finalBase n k code.impCount D.length + 1) = true ↔
      rows P M code assignment root world ≠ request.value := by
  cases request with
  | forced =>
    simp only [RootClaim.value, ↓reduceIte]
    rw [value_final P M code root world .forced D assignment 0 (by omega)]
    simp only [finalGate, ↓reduceIte, Gate.eval, value_valuePos, value_zero, Bool.or_false]
    cases rows P M code assignment root world <;> simp
  | notForced =>
    simp only [RootClaim.value, Bool.false_eq_true, ↓reduceIte]
    rw [value_final P M code root world .notForced D assignment 1 (by omega)]
    simp only [finalGate, Nat.one_ne_zero, ↓reduceIte, Gate.eval]
    rw [value_final P M code root world .notForced D assignment 0 (by omega)]
    simp only [finalGate, ↓reduceIte, Gate.eval, value_valuePos, value_zero, Bool.or_false]
    cases rows P M code assignment root world <;> simp

/-- The circuit root is true exactly on the uncovered assignments. -/
theorem root_true_iff :
    value P M code root world request D assignment (size n k code.impCount D.length - 1) = true ↔
      ¬Covered P M code root world request D assignment := by
  have last : size n k code.impCount D.length - 1 = finalBase n k code.impCount D.length + 7 := by
    simp only [size, finalBase]
    omega
  rw [last, value_final P M code root world request D assignment 7 (by omega)]
  simp only [finalGate, Nat.reduceEqDiff, ↓reduceIte, Gate.eval]
  rw [value_final P M code root world request D assignment 5 (by omega),
    value_final P M code root world request D assignment 6 (by omega)]
  simp only [finalGate, Nat.reduceEqDiff, ↓reduceIte, Gate.eval]
  rw [value_final P M code root world request D assignment 2 (by omega),
    value_final P M code root world request D assignment 3 (by omega),
    value_final P M code root world request D assignment 4 (by omega)]
  simp only [finalGate, Nat.reduceEqDiff, ↓reduceIte, Gate.eval, value_zero, Bool.or_false,
    Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true]
  rw [wrong_root_iff, Bool.eq_false_iff, Bool.eq_false_iff, Bool.eq_false_iff]
  simp only [ne_eq]
  rw [nonlocal_result, edge_result, member_result, nonlocal_iff, edge_iff, member_iff]
  simp only [Covered, not_or]
  tauto

theorem root_false_iff :
    value P M code root world request D assignment (size n k code.impCount D.length - 1) = false ↔
      Covered P M code root world request D assignment := by
  rw [Bool.eq_false_iff, ne_eq, root_true_iff, not_not]

/-- The root position as an index into the program. -/
def rootPosition : Fin (gates P M code root world request D).length :=
  ⟨size n k code.impCount D.length - 1, by rw [length_gates]; simp only [size]; omega⟩

/-- Unsatisfiability of the asserted circuit is coverage of every boundary assignment. -/
theorem unsatisfiable_iff_covered :
    CNF.Unsatisfiable ((program P M code root world request D).asserted
        (rootPosition P M code root world request D)) ↔
      ∀ assignment, Covered P M code root world request D assignment := by
  rw [program, Gates.asserted_unsatisfiable_iff]
  constructor
  · intro falsity assignment
    have := falsity (word P code assignment)
    rw [← root_false_iff]
    exact this
  · intro coverage values
    have := (root_false_iff P M code root world request D (ofWord P code values)).mpr (coverage _)
    unfold value atoms at this
    rwa [word_ofWord] at this

/-- Every listed profile is realized by no admissible completion. -/
def Excluded : Prop :=
  ∀ t ∈ D, ∀ C : Completion (P.exploration M), ∀ w, profile P M code (actual P M code C) w ≠ t

theorem excluded_of_valid (records : Signature.Exclusions code)
    (valid : Signature.ValidExclusions code records)
    (listed : ∀ t ∈ D, ∃ lawful : Signature.Local code t, records ⟨t, lawful⟩ ≠ none) :
    Excluded P M code D := by
  intro t member C w same
  obtain ⟨lawful, present⟩ := listed t member
  apply present
  have survives := actual_survives P M code C records valid w (same ▸ lawful)
  convert survives using 2
  exact Subtype.ext same.symm

/-- Coverage of every assignment with sound exclusions proves the requested universal claim. -/
theorem covered_universal (excluded : Excluded P M code D)
    (coverage : ∀ assignment, Covered P M code root world request D assignment)
    (C : Completion (P.exploration M)) :
    request.claim.Holds C.model ⟨C.embed world⟩ (code.formulas root) := by
  have truth := actual_rows P M code C root world
  rcases coverage (actual P M code C) with conclusion | ⟨w, nonlocal⟩ | ⟨w, v, access, broken⟩ |
      ⟨w, member⟩
  · cases request with
    | forced => exact truth.mp conclusion
    | notForced =>
      intro forced
      exact Bool.false_ne_true (conclusion.symm.trans (truth.mpr forced))
  · exact absurd (actual_local P M code C w) nonlocal
  · apply absurd _ broken
    rw [actual_profile, actual_profile]
    exact Signature.actual_includes code C.model (C.reach ((P.access_iff_reach w v).mp access))
  · exact absurd rfl (excluded _ member C w)

/-- Universal acceptance from an unsatisfiable asserted boundary CNF. -/
theorem unsatisfiable_universal (excluded : Excluded P M code D)
    (unsat : CNF.Unsatisfiable ((program P M code root world request D).asserted
        (rootPosition P M code root world request D)))
    (C : Completion (P.exploration M)) :
    request.claim.Holds C.model ⟨C.embed world⟩ (code.formulas root) :=
  covered_universal P M code root world request D excluded
    ((unsatisfiable_iff_covered P M code root world request D).mp unsat) C

/-- The asserted CNF is linear in the circuit: at most `3 * size + 1` clauses. -/
theorem asserted_size :
    ((program P M code root world request D).asserted (rootPosition P M code root world request D)).length ≤
        3 * size n k code.impCount D.length + 1 ∧
      CNF.literalCount ((program P M code root world request D).asserted
        (rootPosition P M code root world request D)) ≤ 7 * size n k code.impCount D.length + 1 := by
  obtain ⟨clauses, literals⟩ := Gates.asserted_bounds _ _ (gates_bounded P M code root world request D)
    (rootPosition P M code root world request D)
  have len := length_gates P M code root world request D
  exact ⟨clauses.trans (by rw [len]), literals.trans (by rw [len])⟩

end MinervaOrder.Intuitionistic.Finite.BoundaryCircuit

/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.root_true_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.root_true_iff
/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.root_false_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.root_false_iff
/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.unsatisfiable_iff_covered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.unsatisfiable_iff_covered
/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.excluded_of_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.excluded_of_valid
/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.covered_universal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.covered_universal
/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.unsatisfiable_universal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.unsatisfiable_universal
/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.asserted_size' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.asserted_size

/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.value_final' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.value_final
/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.wrong_root_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.wrong_root_iff
