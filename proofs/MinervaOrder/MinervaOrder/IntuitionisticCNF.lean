import MinervaOrder.IntuitionisticProgram
import MinervaOrder.IntuitionisticTerminal

/-! Definitional CNF preserves one auxiliary variable per instruction and every original assignment. -/

namespace MinervaOrder.Intuitionistic.Finite

universe u v

namespace CNF

inductive Literal (Var : Type u)
  | pos (name : Var)
  | neg (name : Var)
  deriving DecidableEq

abbrev Clauses (Var : Type u) := List (List (Literal Var))

def Literal.value {Var : Type u} (assignment : Var → Bool) : Literal Var → Bool
  | .pos name => assignment name
  | .neg name => !(assignment name)

def Literal.map {Var : Type u} {Other : Type v} (rename : Var → Other) : Literal Var → Literal Other
  | .pos name => .pos (rename name)
  | .neg name => .neg (rename name)

def Satisfies {Var : Type u} (clauses : Clauses Var) (assignment : Var → Bool) : Prop :=
  ∀ clause ∈ clauses, ∃ literal ∈ clause, literal.value assignment = true

def Unsatisfiable {Var : Type u} (clauses : Clauses Var) : Prop :=
  ∀ assignment, ¬Satisfies clauses assignment

def rename {Var : Type u} {Other : Type v} (f : Var → Other) (clauses : Clauses Var) : Clauses Other :=
  clauses.map (List.map (Literal.map f))

theorem satisfies_append {Var : Type u} (left right : Clauses Var) (assignment : Var → Bool) :
    Satisfies (left ++ right) assignment ↔ Satisfies left assignment ∧ Satisfies right assignment := by
  simp only [Satisfies, List.mem_append, or_imp, forall_and]

theorem satisfies_rename {Var : Type u} {Other : Type v} (f : Var → Other)
    (clauses : Clauses Var) (assignment : Other → Bool) :
    Satisfies (rename f clauses) assignment ↔ Satisfies clauses (assignment ∘ f) := by
  have mapped (literal : Literal Var) :
      (literal.map f).value assignment = literal.value (assignment ∘ f) := by
    cases literal <;> rfl
  simp [Satisfies, rename, mapped]

def literalCount {Var : Type u} (clauses : Clauses Var) : ℕ :=
  (clauses.map List.length).sum

theorem literalCount_append {Var : Type u} (left right : Clauses Var) :
    literalCount (left ++ right) = literalCount left + literalCount right := by
  simp [literalCount]

theorem literalCount_rename {Var : Type u} {Other : Type v} (f : Var → Other)
    (clauses : Clauses Var) : literalCount (rename f clauses) = literalCount clauses := by
  simp [literalCount, rename, List.map_map, Function.comp_def]

end CNF

variable {Atom : Type u} {k : ℕ}

namespace Instruction

def classical (atoms : Atom → Bool) (prior : Fin k → Bool) : Instruction Atom k → Bool
  | .atom a => atoms a
  | .bot => false
  | .top => true
  | .and left right => prior left && prior right
  | .or left right => prior left || prior right
  | .imp left right => !(prior left) || prior right

theorem classical_formula (atoms : Atom → Bool) (formulas : Fin k → Formula Atom)
    (node : Instruction Atom k) :
    node.classical atoms (fun i => (formulas i).classicalValue atoms) =
      (node.formula formulas).classicalValue atoms := by
  cases node <;> simp [classical, formula, Formula.classicalValue, Formula.classicalValue_top]

open CNF Literal

def clauses {Var : Type v} (atoms : Atom → Var) (prior : Fin k → Var) (output : Var) :
    Instruction Atom k → Clauses Var
  | .atom a => [[neg output, pos (atoms a)], [pos output, neg (atoms a)]]
  | .bot => [[neg output]]
  | .top => [[pos output]]
  | .and left right =>
    [[neg output, pos (prior left)], [neg output, pos (prior right)],
      [pos output, neg (prior left), neg (prior right)]]
  | .or left right =>
    [[pos output, neg (prior left)], [pos output, neg (prior right)],
      [neg output, pos (prior left), pos (prior right)]]
  | .imp left right =>
    [[pos output, pos (prior left)], [pos output, neg (prior right)],
      [neg output, neg (prior left), pos (prior right)]]

theorem clauses_iff {Var : Type v} (atoms : Atom → Var) (prior : Fin k → Var) (output : Var)
    (node : Instruction Atom k) (assignment : Var → Bool) :
    Satisfies (node.clauses atoms prior output) assignment ↔
      assignment output = node.classical (assignment ∘ atoms) (assignment ∘ prior) := by
  cases node with
  | atom atom => cases ho : assignment output <;> cases ha : assignment (atoms atom) <;>
      simp [clauses, Satisfies, Literal.value, classical, ho, ha]
  | bot | top => cases ho : assignment output <;>
      simp [clauses, Satisfies, Literal.value, classical, ho]
  | and left right | or left right | imp left right =>
    cases ho : assignment output <;> cases hl : assignment (prior left) <;> cases hr : assignment (prior right) <;>
      simp [clauses, Satisfies, Literal.value, classical, ho, hl, hr]

theorem clauses_bounds {Var : Type v} (atoms : Atom → Var) (prior : Fin k → Var) (output : Var)
    (node : Instruction Atom k) :
    (node.clauses atoms prior output).length ≤ 3 ∧
      literalCount (node.clauses atoms prior output) ≤ 7 ∧
      ∀ clause ∈ node.clauses atoms prior output, clause.length ≤ 3 := by
  cases node <;> simp [clauses, literalCount]

end Instruction

namespace Program

open CNF

def classical (atoms : Atom → Bool) : {k : ℕ} → Program Atom k → Fin k → Bool
  | _, .nil => Fin.elim0
  | _, .snoc prior node => Fin.lastCases (node.classical atoms (prior.classical atoms)) (prior.classical atoms)

theorem classical_eq (atoms : Atom → Bool) (program : Program Atom k) (i : Fin k) :
    program.classical atoms i = (program.formulas i).classicalValue atoms := by
  induction program with
  | nil => exact Fin.elim0 i
  | snoc prior node ih =>
    induction i using Fin.lastCases with
    | last =>
      simp only [classical, formulas, Fin.lastCases_last]
      rw [show prior.classical atoms = fun i => (prior.formulas i).classicalValue atoms from funext ih]
      exact node.classical_formula atoms prior.formulas
    | cast i => simpa only [classical, formulas, Fin.lastCases_castSucc] using ih i

-- Original atoms and instruction outputs inhabit disjoint namespaces.
abbrev Variable (Atom : Type u) (k : ℕ) := Sum Atom (Fin k)

def clauses : {k : ℕ} → Program Atom k → Clauses (Variable Atom k)
  | _, .nil => []
  | k + 1, .snoc prior node =>
    rename (Sum.map id Fin.castSucc) prior.clauses ++
      node.clauses Sum.inl (fun i => Sum.inr i.castSucc) (Sum.inr (Fin.last k))

theorem clauses_iff (program : Program Atom k) (atoms : Atom → Bool) (outputs : Fin k → Bool) :
    Satisfies program.clauses (Sum.elim atoms outputs) ↔ outputs = program.classical atoms := by
  induction program with
  | nil => simp [clauses, Satisfies, funext_iff]
  | @snoc k prior node ih =>
    rw [clauses, satisfies_append, satisfies_rename, Instruction.clauses_iff]
    have lifted : Sum.elim atoms outputs ∘ Sum.map id Fin.castSucc =
        Sum.elim atoms (fun i => outputs i.castSucc) := by
      funext name
      cases name <;> rfl
    rw [lifted]
    change (Satisfies prior.clauses (Sum.elim atoms (fun i => outputs i.castSucc)) ∧
      outputs (Fin.last k) = node.classical atoms (fun i => outputs i.castSucc)) ↔ _
    rw [ih]
    constructor
    · rintro ⟨earlier, last⟩
      apply funext
      intro i
      induction i using Fin.lastCases with
      | last => simpa only [classical, Fin.lastCases_last, earlier] using last
      | cast i => simpa only [classical, Fin.lastCases_castSucc] using congrFun earlier i
    · intro same
      subst outputs
      simp [classical]

def asserted (program : Program Atom k) (root : Fin k) : Clauses (Variable Atom k) :=
  program.clauses ++ [[.pos (.inr root)]]

theorem extension_iff (program : Program Atom k) (root : Fin k) (atoms : Atom → Bool) :
    (∃ outputs, Satisfies (program.asserted root) (Sum.elim atoms outputs)) ↔
      (program.formulas root).classicalValue atoms = true := by
  simp only [asserted, satisfies_append, clauses_iff]
  simp [Satisfies, Literal.value, classical_eq]

theorem projection (program : Program Atom k) (root : Fin k) (assignment : Variable Atom k → Bool)
    (satisfied : Satisfies (program.asserted root) assignment) :
    (program.formulas root).classicalValue (assignment ∘ Sum.inl) = true := by
  apply (extension_iff program root _).mp
  refine ⟨assignment ∘ Sum.inr, ?_⟩
  convert satisfied using 1
  funext name
  cases name <;> rfl

theorem clauses_bounds (program : Program Atom k) :
    program.clauses.length ≤ 3 * k ∧ literalCount program.clauses ≤ 7 * k := by
  induction program with
  | nil => simp [clauses, literalCount]
  | @snoc k prior node ih =>
    have bound := node.clauses_bounds (Var := Variable Atom (k + 1))
      Sum.inl (fun i => Sum.inr i.castSucc) (Sum.inr (Fin.last k))
    simp only [clauses, List.length_append, literalCount_append, literalCount_rename]
    simp only [rename, List.length_map]
    omega

theorem asserted_bounds (program : Program Atom k) (root : Fin k) :
    (program.asserted root).length ≤ 3 * k + 1 ∧
      literalCount (program.asserted root) ≤ 7 * k + 1 := by
  have bound := program.clauses_bounds
  simp only [asserted, List.length_append, List.length_cons, List.length_nil,
    literalCount_append]
  change _ ∧ literalCount program.clauses + 1 ≤ _
  omega

end Program

end MinervaOrder.Intuitionistic.Finite

/-- info: 'MinervaOrder.Intuitionistic.Finite.CNF.satisfies_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CNF.satisfies_append

/-- info: 'MinervaOrder.Intuitionistic.Finite.CNF.satisfies_rename' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CNF.satisfies_rename

/-- info: 'MinervaOrder.Intuitionistic.Finite.CNF.literalCount_append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CNF.literalCount_append

/-- info: 'MinervaOrder.Intuitionistic.Finite.CNF.literalCount_rename' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CNF.literalCount_rename

/-- info: 'MinervaOrder.Intuitionistic.Finite.Instruction.classical_formula' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Instruction.classical_formula

/-- info: 'MinervaOrder.Intuitionistic.Finite.Instruction.clauses_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Instruction.clauses_iff

/-- info: 'MinervaOrder.Intuitionistic.Finite.Instruction.clauses_bounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Instruction.clauses_bounds

/-- info: 'MinervaOrder.Intuitionistic.Finite.Program.classical_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Program.classical_eq

/-- info: 'MinervaOrder.Intuitionistic.Finite.Program.clauses_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Program.clauses_iff

/-- info: 'MinervaOrder.Intuitionistic.Finite.Program.extension_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Program.extension_iff

/-- info: 'MinervaOrder.Intuitionistic.Finite.Program.projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Program.projection

/-- info: 'MinervaOrder.Intuitionistic.Finite.Program.clauses_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Program.clauses_bounds

/-- info: 'MinervaOrder.Intuitionistic.Finite.Program.asserted_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Program.asserted_bounds
