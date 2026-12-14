import MinervaOrder.IntuitionisticCNF

/-! Ordered propagation preserves every model of the retained clause context. -/

namespace MinervaOrder.Intuitionistic.Finite.CNF.Rup

abbrev Lit := Literal ℕ
abbrev Partial := ℕ → Option Bool

def Compatible (state : Partial) (values : ℕ → Bool) : Prop :=
  ∀ index value, state index = some value → values index = value

def partialValue (state : Partial) : Lit → Option Bool
  | .pos index => state index
  | .neg index => (state index).map Bool.not

inductive Residual
  | conflict
  | unit (literal : Lit)
  | multiple
  | satisfied
  deriving DecidableEq

def scan (state : Partial) : List Lit → Residual
  | [] => .conflict
  | literal :: rest =>
    match partialValue state literal with
    | some true => .satisfied
    | some false => scan state rest
    | none =>
      match scan state rest with
      | .conflict => .unit literal
      | .unit other => if literal = other then .unit literal else .multiple
      | .multiple => .multiple
      | .satisfied => .satisfied

/-- Only conflict and unit results authorize propagation. -/
def ScanSpec (state : Partial) (clause : List Lit) : Residual → Prop
  | .conflict => ∀ literal ∈ clause, partialValue state literal = some false
  | .unit unit => partialValue state unit = none ∧ unit ∈ clause ∧
      ∀ literal ∈ clause, literal = unit ∨ partialValue state literal = some false
  | .multiple => True
  | .satisfied => ∃ literal ∈ clause, partialValue state literal = some true

theorem scan_spec (state : Partial) (clause : List Lit) : ScanSpec state clause (scan state clause) := by
  induction clause with
  | nil => simp [scan, ScanSpec]
  | cons literal rest ih =>
    cases known : partialValue state literal with
    | none =>
      cases previous : scan state rest with
      | conflict =>
        simp only [previous, ScanSpec] at ih
        rw [scan, known, previous]
        exact ⟨known, by simp, fun other member => by
          rcases List.mem_cons.mp member with rfl | inside
          · exact Or.inl rfl
          · exact Or.inr (ih other inside)⟩
      | unit other =>
        simp only [previous, ScanSpec] at ih
        by_cases same : literal = other
        · subst other
          simp only [scan, known, previous, ↓reduceIte]
          exact ⟨known, by simp, fun other member => by
            rcases List.mem_cons.mp member with rfl | inside
            · exact Or.inl rfl
            · exact ih.2.2 other inside⟩
        · simp [scan, known, previous, same, ScanSpec]
      | multiple => simp [scan, known, previous, ScanSpec]
      | satisfied =>
        simp only [previous, ScanSpec] at ih
        obtain ⟨other, member, truth⟩ := ih
        rw [scan, known, previous]
        exact ⟨other, by simp [member], truth⟩
    | some truth =>
      cases truth with
      | false =>
        cases previous : scan state rest <;> simp only [previous, ScanSpec] at ih <;>
          rw [scan, known, previous]
        · exact fun other member => by
            rcases List.mem_cons.mp member with rfl | inside
            · exact known
            · exact ih other inside
        · rename_i unit
          exact ⟨ih.1, by simp [ih.2.1], fun other member => by
            rcases List.mem_cons.mp member with rfl | inside
            · exact Or.inr known
            · exact ih.2.2 other inside⟩
        · trivial
        · obtain ⟨other, member, truth⟩ := ih
          exact ⟨other, by simp [member], truth⟩
      | true =>
        rw [scan, known]
        exact ⟨literal, by simp, known⟩

theorem partial_value (state : Partial) (values : ℕ → Bool) (agrees : Compatible state values)
    (literal : Lit) (value : Bool) (known : partialValue state literal = some value) :
    literal.value values = value := by
  cases literal with
  | pos index => exact agrees index value known
  | neg index =>
    cases stored : state index with
    | none => simp [partialValue, stored] at known
    | some bit =>
      have equal := agrees index bit stored
      simpa [partialValue, stored, Literal.value, equal] using known

theorem scan_conflict (state : Partial) (values : ℕ → Bool) (clause : List Lit)
    (agrees : Compatible state values) (scanned : scan state clause = .conflict) :
    ¬∃ literal ∈ clause, literal.value values = true := by
  have spec := scan_spec state clause
  rw [scanned] at spec
  rintro ⟨literal, member, truth⟩
  have falsity := partial_value state values agrees literal false (spec literal member)
  simp [truth] at falsity

theorem scan_unit (state : Partial) (values : ℕ → Bool) (clause : List Lit) (unit : Lit)
    (agrees : Compatible state values) (scanned : scan state clause = .unit unit)
    (satisfied : ∃ literal ∈ clause, literal.value values = true) :
    partialValue state unit = none ∧ unit.value values = true := by
  have spec := scan_spec state clause
  rw [scanned] at spec
  obtain ⟨literal, member, truth⟩ := satisfied
  refine ⟨spec.1, ?_⟩
  rcases spec.2.2 literal member with rfl | falsity
  · exact truth
  · have impossible := partial_value state values agrees literal false falsity
    simp [truth] at impossible

def force (state : Partial) : Lit → Partial
  | .pos index => Function.update state index (some true)
  | .neg index => Function.update state index (some false)

theorem force_compatible (state : Partial) (values : ℕ → Bool) (literal : Lit)
    (agrees : Compatible state values) (truth : literal.value values = true) :
    Compatible (force state literal) values := by
  cases literal with
  | pos index =>
    intro other value stored
    by_cases same : other = index
    · subst other
      exact truth.trans (by simpa [force] using stored)
    · exact agrees other value (by simpa [force, Function.update, same] using stored)
  | neg index =>
    intro other value stored
    by_cases same : other = index
    · subst other
      have falsity : values index = false := by simpa [Literal.value] using truth
      simpa [force, falsity] using stored.symm
    · exact agrees other value (by simpa [force, Function.update, same] using stored)

def assign (state : Partial) (literal : Lit) : Option Partial :=
  match partialValue state literal with
  | some false => none
  | some true => some state
  | none => some (force state literal)

theorem assign_compatible (state : Partial) (values : ℕ → Bool) (literal : Lit)
    (agrees : Compatible state values) (truth : literal.value values = true) :
    ∃ next, assign state literal = some next ∧ Compatible next values := by
  cases known : partialValue state literal with
  | none => exact ⟨_, by simp [assign, known], force_compatible state values literal agrees truth⟩
  | some bit =>
    cases bit with
    | true => exact ⟨_, by simp [assign, known], agrees⟩
    | false =>
      have impossible := partial_value state values agrees literal false known
      simp [truth] at impossible

def opposite : Lit → Lit
  | .pos index => .neg index
  | .neg index => .pos index

def negate (state : Partial) : List Lit → Option Partial
  | [] => some state
  | literal :: rest => (assign state (opposite literal)).bind (fun next => negate next rest)

theorem negate_compatible (state : Partial) (values : ℕ → Bool) (clause : List Lit)
    (agrees : Compatible state values) (falsity : ∀ literal ∈ clause, literal.value values = false) :
    ∃ next, negate state clause = some next ∧ Compatible next values := by
  induction clause generalizing state with
  | nil => exact ⟨state, rfl, agrees⟩
  | cons literal rest ih =>
    have falseLiteral := falsity literal (by simp)
    have trueOpposite : (opposite literal).value values = true := by
      cases literal <;> simpa [opposite, Literal.value] using falseLiteral
    obtain ⟨next, assigned, compatible⟩ := assign_compatible state values (opposite literal) agrees trueOpposite
    obtain ⟨finalState, negated, finalCompatible⟩ := ih next compatible (fun l hl => falsity l (by simp [hl]))
    exact ⟨finalState, by simp [negate, assigned, negated], finalCompatible⟩

def lookup (database : Clauses ℕ) (id : ℕ) : Option (List Lit) :=
  if id = 0 then none else database[id - 1]?

def propagate (database : Clauses ℕ) (state : Partial) : List ℕ → Bool
  | [] => false
  | id :: rest =>
    match lookup database id with
    | none => false
    | some clause =>
      match scan state clause with
      | .conflict => rest.isEmpty
      | .unit literal => propagate database (force state literal) rest
      | .multiple | .satisfied => false

theorem propagate_no_model (database : Clauses ℕ) (state : Partial) (hints : List ℕ)
    (values : ℕ → Bool) (models : Satisfies database values) (agrees : Compatible state values) :
    propagate database state hints = false := by
  induction hints generalizing state with
  | nil => rfl
  | cons id rest ih =>
    cases found : lookup database id with
    | none => simp [propagate, found]
    | some clause =>
      have member : clause ∈ database := by
        unfold lookup at found
        split at found
        · contradiction
        · exact List.mem_of_getElem? found
      cases scanned : scan state clause with
      | conflict => exact False.elim (scan_conflict state values clause agrees scanned (models clause member))
      | unit literal =>
        have truth := scan_unit state values clause literal agrees scanned (models clause member)
        simpa [propagate, found, scanned] using ih (force state literal)
          (force_compatible state values literal agrees truth.2)
      | multiple | satisfied => simp [propagate, found, scanned]

def checkAddition (database : Clauses ℕ) (baseline : Partial) (candidate : List Lit) (hints : List ℕ) : Bool :=
  match negate baseline candidate with
  | none => hints.isEmpty
  | some state => propagate database state hints

theorem addition_sound (database : Clauses ℕ) (baseline : Partial) (candidate : List Lit) (hints : List ℕ)
    (accepted : checkAddition database baseline candidate hints = true)
    (values : ℕ → Bool) (models : Satisfies database values) (agrees : Compatible baseline values) :
    ∃ literal ∈ candidate, literal.value values = true := by
  by_contra absent
  have falsity : ∀ literal ∈ candidate, literal.value values = false := by
    simpa using absent
  obtain ⟨state, negated, compatible⟩ := negate_compatible baseline values candidate agrees falsity
  have rejected := propagate_no_model database state hints values models compatible
  simp [checkAddition, negated, rejected] at accepted

structure Addition where
  clause : List Lit
  hints : List ℕ

def check (database : Clauses ℕ) (baseline : Partial) : List Addition → Bool
  | [] => false
  | addition :: rest =>
    if checkAddition database baseline addition.clause addition.hints then
      if addition.clause.isEmpty then rest.isEmpty
      else check (database ++ [addition.clause]) baseline rest
    else false

theorem check_no_model (database : Clauses ℕ) (baseline : Partial) (proof : List Addition)
    (accepted : check database baseline proof = true) :
    ¬∃ values, Satisfies database values ∧ Compatible baseline values := by
  induction proof generalizing database with
  | nil => simp [check] at accepted
  | cons addition rest ih =>
    simp only [check] at accepted
    split at accepted
    · rename_i checked
      rintro ⟨values, models, agrees⟩
      have consequence := addition_sound database baseline addition.clause addition.hints checked values models agrees
      split at accepted
      · rename_i emptyClause
        have empty : addition.clause = [] := List.isEmpty_iff.mp emptyClause
        simp [empty] at consequence
      · apply ih (database ++ [addition.clause]) accepted
        refine ⟨values, ?_, agrees⟩
        rw [satisfies_append]
        exact ⟨models, by simpa [Satisfies] using consequence⟩
    · contradiction

theorem check_unsatisfiable (database : Clauses ℕ) (proof : List Addition)
    (accepted : check database (fun _ => none) proof = true) : Unsatisfiable database := by
  intro values models
  apply check_no_model database (fun _ => none) proof accepted
  exact ⟨values, models, fun _ _ impossible => by cases impossible⟩

theorem conflict_requires_final_hint (database : Clauses ℕ) (state : Partial)
    (id next : ℕ) (rest : List ℕ) (clause : List Lit)
    (found : lookup database id = some clause) (scanned : scan state clause = .conflict) :
    propagate database state (id :: next :: rest) = false := by
  simp [propagate, found, scanned]

theorem empty_clause_requires_final_addition (database : Clauses ℕ) (baseline : Partial)
    (hints : List ℕ) (next : Addition) (rest : List Addition) :
    check database baseline (⟨[], hints⟩ :: next :: rest) = false := by
  simp [check]

namespace Examples

private def unknown : Partial := fun _ => none
private def chain : Clauses ℕ := [[.pos 0], [.neg 0, .pos 1], [.neg 1]]
private def branching : Clauses ℕ :=
  [[.pos 0, .pos 1], [.pos 0, .neg 1], [.neg 0, .pos 2], [.neg 0, .neg 2]]

theorem duplicates_are_unit : scan unknown [.pos 0, .pos 0] = .unit (.pos 0) := by decide

theorem complements_are_not_unit : scan unknown [.pos 0, .neg 0] = .multiple := by decide

theorem ordered_hints_refute : check chain unknown [⟨[], [1, 2, 3]⟩] = true := by decide

theorem wrong_order_rejects : check chain unknown [⟨[], [2, 1, 3]⟩] = false := by decide

theorem learned_clause_reused :
    check branching unknown [⟨[.pos 0], [1, 2]⟩, ⟨[], [5, 3, 4]⟩] = true := by decide

theorem unpublished_clause_rejects :
    check branching unknown [⟨[.pos 0], [5]⟩, ⟨[], [5, 3, 4]⟩] = false := by decide

theorem zero_id_rejects : check chain unknown [⟨[], [0, 1, 2, 3]⟩] = false := by decide

theorem empty_hints_reject : check chain unknown [⟨[], []⟩] = false := by decide

theorem missing_final_empty_rejects : check branching unknown [⟨[.pos 0], [1, 2]⟩] = false := by decide

theorem satisfied_hint_rejects : check chain unknown [⟨[], [1, 1, 2, 3]⟩] = false := by decide

theorem initial_conflict_requires_no_hints :
    checkAddition [] (fun _ => some true) [.pos 0] [] = true ∧
    checkAddition [] (fun _ => some true) [.pos 0] [1] = false := by decide

theorem baseline_reuse_rechecks :
    check [[.neg 0]] (fun index => if index = 0 then some true else none) [⟨[], [1]⟩] = true ∧
    check [[.neg 0]] unknown [⟨[], [1]⟩] = false := by decide

theorem tautological_candidate_is_semantically_valid :
    checkAddition [] unknown [.pos 0, .neg 0] [] = true := by decide

end Examples

end MinervaOrder.Intuitionistic.Finite.CNF.Rup

/-- info: 'MinervaOrder.Intuitionistic.Finite.CNF.Rup.scan_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CNF.Rup.scan_spec

/-- info: 'MinervaOrder.Intuitionistic.Finite.CNF.Rup.partial_value' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CNF.Rup.partial_value

/-- info: 'MinervaOrder.Intuitionistic.Finite.CNF.Rup.scan_conflict' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CNF.Rup.scan_conflict

/-- info: 'MinervaOrder.Intuitionistic.Finite.CNF.Rup.scan_unit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CNF.Rup.scan_unit

/-- info: 'MinervaOrder.Intuitionistic.Finite.CNF.Rup.force_compatible' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CNF.Rup.force_compatible

/-- info: 'MinervaOrder.Intuitionistic.Finite.CNF.Rup.assign_compatible' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CNF.Rup.assign_compatible

/-- info: 'MinervaOrder.Intuitionistic.Finite.CNF.Rup.negate_compatible' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CNF.Rup.negate_compatible

/-- info: 'MinervaOrder.Intuitionistic.Finite.CNF.Rup.propagate_no_model' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CNF.Rup.propagate_no_model

/-- info: 'MinervaOrder.Intuitionistic.Finite.CNF.Rup.addition_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CNF.Rup.addition_sound

/-- info: 'MinervaOrder.Intuitionistic.Finite.CNF.Rup.check_no_model' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CNF.Rup.check_no_model

/-- info: 'MinervaOrder.Intuitionistic.Finite.CNF.Rup.check_unsatisfiable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CNF.Rup.check_unsatisfiable

/-- info: 'MinervaOrder.Intuitionistic.Finite.CNF.Rup.conflict_requires_final_hint' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CNF.Rup.conflict_requires_final_hint

/-- info: 'MinervaOrder.Intuitionistic.Finite.CNF.Rup.empty_clause_requires_final_addition' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CNF.Rup.empty_clause_requires_final_addition

/-- info: 'MinervaOrder.Intuitionistic.Finite.CNF.Rup.Examples.duplicates_are_unit' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CNF.Rup.Examples.duplicates_are_unit

/-- info: 'MinervaOrder.Intuitionistic.Finite.CNF.Rup.Examples.complements_are_not_unit' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CNF.Rup.Examples.complements_are_not_unit

/-- info: 'MinervaOrder.Intuitionistic.Finite.CNF.Rup.Examples.ordered_hints_refute' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CNF.Rup.Examples.ordered_hints_refute

/-- info: 'MinervaOrder.Intuitionistic.Finite.CNF.Rup.Examples.wrong_order_rejects' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CNF.Rup.Examples.wrong_order_rejects

/-- info: 'MinervaOrder.Intuitionistic.Finite.CNF.Rup.Examples.learned_clause_reused' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CNF.Rup.Examples.learned_clause_reused

/-- info: 'MinervaOrder.Intuitionistic.Finite.CNF.Rup.Examples.unpublished_clause_rejects' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CNF.Rup.Examples.unpublished_clause_rejects

/-- info: 'MinervaOrder.Intuitionistic.Finite.CNF.Rup.Examples.zero_id_rejects' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CNF.Rup.Examples.zero_id_rejects

/-- info: 'MinervaOrder.Intuitionistic.Finite.CNF.Rup.Examples.empty_hints_reject' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CNF.Rup.Examples.empty_hints_reject

/-- info: 'MinervaOrder.Intuitionistic.Finite.CNF.Rup.Examples.missing_final_empty_rejects' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CNF.Rup.Examples.missing_final_empty_rejects

/-- info: 'MinervaOrder.Intuitionistic.Finite.CNF.Rup.Examples.satisfied_hint_rejects' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CNF.Rup.Examples.satisfied_hint_rejects

/-- info: 'MinervaOrder.Intuitionistic.Finite.CNF.Rup.Examples.initial_conflict_requires_no_hints' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CNF.Rup.Examples.initial_conflict_requires_no_hints

/-- info: 'MinervaOrder.Intuitionistic.Finite.CNF.Rup.Examples.baseline_reuse_rechecks' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CNF.Rup.Examples.baseline_reuse_rechecks
/-- info: 'MinervaOrder.Intuitionistic.Finite.CNF.Rup.Examples.tautological_candidate_is_semantically_valid' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CNF.Rup.Examples.tautological_candidate_is_semantically_valid
