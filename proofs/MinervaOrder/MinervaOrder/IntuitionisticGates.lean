import MinervaOrder.IntuitionisticCNF
import Mathlib.Data.List.GetD

/-! Flat gate lists read earlier positions; their positional values decode to a typed program. -/

namespace MinervaOrder.Intuitionistic.Finite

inductive Gate
  | atom (index : ℕ)
  | bot
  | top
  | and (left right : ℕ)
  | or (left right : ℕ)
  | imp (left right : ℕ)
  deriving DecidableEq

namespace Gate

def eval (atoms prior : ℕ → Bool) : Gate → Bool
  | .atom index => atoms index
  | .bot => false
  | .top => true
  | .and left right => prior left && prior right
  | .or left right => prior left || prior right
  | .imp left right => !prior left || prior right

/-- Operands precede `position`; atom indices lie below `atoms`. -/
def Bounded (atoms position : ℕ) : Gate → Prop
  | .atom index => index < atoms
  | .bot | .top => True
  | .and left right | .or left right | .imp left right => left < position ∧ right < position

theorem eval_congr {atoms prior other : ℕ → Bool} {bound position : ℕ} (gate : Gate)
    (bounded : gate.Bounded bound position) (agree : ∀ j < position, prior j = other j) :
    gate.eval atoms prior = gate.eval atoms other := by
  cases gate with
  | atom index => rfl
  | bot => rfl
  | top => rfl
  | and left right =>
    have ⟨hl, hr⟩ : left < position ∧ right < position := bounded
    simp [eval, agree left hl, agree right hr]
  | or left right =>
    have ⟨hl, hr⟩ : left < position ∧ right < position := bounded
    simp [eval, agree left hl, agree right hr]
  | imp left right =>
    have ⟨hl, hr⟩ : left < position ∧ right < position := bounded
    simp [eval, agree left hl, agree right hr]

def toInstruction {atoms position : ℕ} : (gate : Gate) → gate.Bounded atoms position →
    Instruction (Fin atoms) position
  | .atom index, bounded => .atom ⟨index, bounded⟩
  | .bot, _ => .bot
  | .top, _ => .top
  | .and left right, bounded => .and ⟨left, bounded.1⟩ ⟨right, bounded.2⟩
  | .or left right, bounded => .or ⟨left, bounded.1⟩ ⟨right, bounded.2⟩
  | .imp left right, bounded => .imp ⟨left, bounded.1⟩ ⟨right, bounded.2⟩

/-- A typed assignment read at every natural index; indices outside the vocabulary read false. -/
def extend {atoms : ℕ} (values : Fin atoms → Bool) (index : ℕ) : Bool :=
  if h : index < atoms then values ⟨index, h⟩ else false

theorem extend_lt {atoms : ℕ} (values : Fin atoms → Bool) (index : ℕ) (h : index < atoms) :
    extend values index = values ⟨index, h⟩ := by
  simp [extend, h]

theorem classical_toInstruction {atoms position : ℕ} (gate : Gate)
    (bounded : gate.Bounded atoms position) (values : Fin atoms → Bool)
    (prior : Fin position → Bool) (extended : ℕ → Bool)
    (agree : ∀ j : Fin position, extended j = prior j) :
    (gate.toInstruction bounded).classical values prior = gate.eval (extend values) extended := by
  cases gate with
  | atom index => simp [toInstruction, Instruction.classical, eval, extend_lt values index bounded]
  | bot => rfl
  | top => rfl
  | and left right =>
    have ⟨hl, hr⟩ : left < position ∧ right < position := bounded
    simp [toInstruction, Instruction.classical, eval, agree ⟨left, hl⟩, agree ⟨right, hr⟩]
  | or left right =>
    have ⟨hl, hr⟩ : left < position ∧ right < position := bounded
    simp [toInstruction, Instruction.classical, eval, agree ⟨left, hl⟩, agree ⟨right, hr⟩]
  | imp left right =>
    have ⟨hl, hr⟩ : left < position ∧ right < position := bounded
    simp [toInstruction, Instruction.classical, eval, agree ⟨left, hl⟩, agree ⟨right, hr⟩]

end Gate

namespace Gates

/-- Values accumulate in list order; each gate reads the values written before it. -/
def runFrom (atoms : ℕ → Bool) : List Bool → List Gate → List Bool
  | values, [] => values
  | values, gate :: rest =>
    runFrom atoms (values ++ [gate.eval atoms (fun j => values.getD j false)]) rest

def run (atoms : ℕ → Bool) (gates : List Gate) : List Bool := runFrom atoms [] gates

def value (atoms : ℕ → Bool) (gates : List Gate) (position : ℕ) : Bool :=
  (run atoms gates).getD position false

theorem runFrom_append (atoms : ℕ → Bool) (values : List Bool) (gates rest : List Gate) :
    runFrom atoms values (gates ++ rest) = runFrom atoms (runFrom atoms values gates) rest := by
  induction gates generalizing values with
  | nil => rfl
  | cons gate gates ih =>
    simp only [List.cons_append, runFrom]
    exact ih _

theorem length_runFrom (atoms : ℕ → Bool) (values : List Bool) (gates : List Gate) :
    (runFrom atoms values gates).length = values.length + gates.length := by
  induction gates generalizing values with
  | nil => simp [runFrom]
  | cons gate gates ih =>
    simp only [runFrom, List.length_cons]
    rw [ih]
    simp only [List.length_append, List.length_singleton]
    omega

theorem runFrom_getD (atoms : ℕ → Bool) (values : List Bool) (gates : List Gate) (j : ℕ)
    (h : j < values.length) :
    (runFrom atoms values gates).getD j false = values.getD j false := by
  induction gates generalizing values with
  | nil => rfl
  | cons gate gates ih =>
    simp only [runFrom]
    rw [ih _ (by simp only [List.length_append, List.length_singleton]; omega)]
    exact List.getD_append _ _ _ _ h

theorem length_run (atoms : ℕ → Bool) (gates : List Gate) : (run atoms gates).length = gates.length := by
  simp [run, length_runFrom]

theorem value_append (atoms : ℕ → Bool) (gates rest : List Gate) (position : ℕ)
    (h : position < gates.length) :
    value atoms (gates ++ rest) position = value atoms gates position := by
  unfold value run
  rw [runFrom_append]
  exact runFrom_getD _ _ _ _ (by rw [length_runFrom]; simpa using h)

theorem value_beyond (atoms : ℕ → Bool) (gates : List Gate) (position : ℕ)
    (h : gates.length ≤ position) : value atoms gates position = false := by
  unfold value
  exact List.getD_eq_default _ _ (by rw [length_run]; exact h)

theorem value_snoc (atoms : ℕ → Bool) (gates : List Gate) (gate : Gate) (position : ℕ)
    (h : gates.length = position) :
    value atoms (gates ++ [gate]) position = gate.eval atoms (value atoms gates) := by
  unfold value run
  rw [runFrom_append]
  simp only [runFrom]
  rw [List.getD_append_right _ _ _ _ (by simp [length_runFrom, h])]
  simp [length_runFrom, h]

/-- Every gate reads only positions below its own. -/
def Bounded (atoms : ℕ) (gates : List Gate) : Prop :=
  ∀ i (h : i < gates.length), gates[i].Bounded atoms i

theorem value_fix (atoms : ℕ → Bool) {bound : ℕ} (gates : List Gate) (position : ℕ)
    (h : position < gates.length) (bounded : gates[position].Bounded bound position) :
    value atoms gates position = gates[position].eval atoms (value atoms gates) := by
  have split : gates = gates.take position ++ (gates[position] :: gates.drop (position + 1)) := by
    rw [← List.drop_eq_getElem_cons, List.take_append_drop]
  have prefixLength : (gates.take position).length = position := List.length_take_of_le h.le
  have prefixValue : ∀ j < position, value atoms (gates.take position) j = value atoms gates j := by
    intro j hj
    conv_rhs => rw [split]
    rw [value_append _ _ _ _ (by rw [prefixLength]; exact hj)]
  have step : value atoms gates position =
      value atoms (gates.take position ++ [gates[position]]) position := by
    conv_lhs => rw [split]
    rw [show gates[position] :: gates.drop (position + 1) =
        [gates[position]] ++ gates.drop (position + 1) from rfl, ← List.append_assoc]
    exact value_append _ _ _ _ (by simp only [List.length_append, List.length_singleton]; omega)
  rw [step, value_snoc _ _ _ _ prefixLength]
  exact Gate.eval_congr _ bounded prefixValue

def toProgram (atoms : ℕ) (gates : List Gate) (bounded : Bounded atoms gates) :
    (k : ℕ) → k ≤ gates.length → Program (Fin atoms) k
  | 0, _ => .nil
  | k + 1, h => .snoc (toProgram atoms gates bounded k (by omega))
      (gates[k].toInstruction (bounded k (by omega)))

/-- The typed program of a bounded gate list, one instruction per position. -/
def program (atoms : ℕ) (gates : List Gate) (bounded : Bounded atoms gates) :
    Program (Fin atoms) gates.length :=
  toProgram atoms gates bounded gates.length le_rfl

theorem classical_toProgram (atoms : ℕ) (gates : List Gate) (bounded : Bounded atoms gates)
    (values : Fin atoms → Bool) (k : ℕ) (h : k ≤ gates.length) (i : Fin k) :
    (toProgram atoms gates bounded k h).classical values i = value (Gate.extend values) gates i.val := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    induction i using Fin.lastCases with
    | last =>
      simp only [toProgram, Program.classical, Fin.lastCases_last, Fin.val_last]
      rw [value_fix (Gate.extend values) gates k (by omega) (bounded k (by omega))]
      exact Gate.classical_toInstruction _ _ _ _ _ (fun j => (ih (by omega) j).symm)
    | cast i =>
      simpa only [toProgram, Program.classical, Fin.lastCases_castSucc, Fin.val_castSucc] using
        ih (by omega) i

theorem classical_program (atoms : ℕ) (gates : List Gate) (bounded : Bounded atoms gates)
    (values : Fin atoms → Bool) (i : Fin gates.length) :
    (program atoms gates bounded).classical values i = value (Gate.extend values) gates i.val :=
  classical_toProgram atoms gates bounded values _ le_rfl i

/-- The asserted definitional CNF is unsatisfiable exactly when the root reads false everywhere. -/
theorem asserted_unsatisfiable_iff (atoms : ℕ) (gates : List Gate) (bounded : Bounded atoms gates)
    (root : Fin gates.length) :
    CNF.Unsatisfiable ((program atoms gates bounded).asserted root) ↔
      ∀ values : Fin atoms → Bool, value (Gate.extend values) gates root.val = false := by
  constructor
  · intro unsat values
    apply Bool.eq_false_iff.mpr
    intro truth
    rw [← classical_program atoms gates bounded values root, Program.classical_eq] at truth
    obtain ⟨outputs, satisfied⟩ := (Program.extension_iff _ root values).mpr truth
    exact unsat _ satisfied
  · intro falsity assignment satisfied
    have split : assignment = Sum.elim (assignment ∘ Sum.inl) (assignment ∘ Sum.inr) := by
      funext name
      cases name <;> rfl
    rw [split] at satisfied
    have truth := (Program.extension_iff _ root (assignment ∘ Sum.inl)).mp ⟨_, satisfied⟩
    rw [← Program.classical_eq, classical_program, falsity] at truth
    exact Bool.false_ne_true truth

theorem asserted_bounds (atoms : ℕ) (gates : List Gate) (bounded : Bounded atoms gates)
    (root : Fin gates.length) :
    ((program atoms gates bounded).asserted root).length ≤ 3 * gates.length + 1 ∧
      CNF.literalCount ((program atoms gates bounded).asserted root) ≤ 7 * gates.length + 1 :=
  Program.asserted_bounds _ root

end Gates

end MinervaOrder.Intuitionistic.Finite

/-- info: 'MinervaOrder.Intuitionistic.Finite.Gate.classical_toInstruction' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Gate.classical_toInstruction
/-- info: 'MinervaOrder.Intuitionistic.Finite.Gates.value_fix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Gates.value_fix
/-- info: 'MinervaOrder.Intuitionistic.Finite.Gates.classical_program' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Gates.classical_program
/-- info: 'MinervaOrder.Intuitionistic.Finite.Gates.asserted_unsatisfiable_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Gates.asserted_unsatisfiable_iff
/-- info: 'MinervaOrder.Intuitionistic.Finite.Gates.asserted_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Gates.asserted_bounds

/-- info: 'MinervaOrder.Intuitionistic.Finite.Gate.eval_congr' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Gate.eval_congr
/-- info: 'MinervaOrder.Intuitionistic.Finite.Gate.extend_lt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Gate.extend_lt
/-- info: 'MinervaOrder.Intuitionistic.Finite.Gates.classical_toProgram' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Gates.classical_toProgram
/-- info: 'MinervaOrder.Intuitionistic.Finite.Gates.length_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Gates.length_run
/-- info: 'MinervaOrder.Intuitionistic.Finite.Gates.length_runFrom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Gates.length_runFrom
/-- info: 'MinervaOrder.Intuitionistic.Finite.Gates.runFrom_append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Gates.runFrom_append
/-- info: 'MinervaOrder.Intuitionistic.Finite.Gates.runFrom_getD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Gates.runFrom_getD
/-- info: 'MinervaOrder.Intuitionistic.Finite.Gates.value_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Gates.value_append
/-- info: 'MinervaOrder.Intuitionistic.Finite.Gates.value_beyond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Gates.value_beyond
/-- info: 'MinervaOrder.Intuitionistic.Finite.Gates.value_snoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Gates.value_snoc
