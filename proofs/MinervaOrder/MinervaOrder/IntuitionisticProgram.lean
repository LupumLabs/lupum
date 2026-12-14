import MinervaOrder.IntuitionisticFinite

/-!
# Typed finite formula programs

Each instruction refers only to earlier instructions. The semantic table
extends by one row per instruction and agrees with structural forcing.
-/

namespace MinervaOrder.Intuitionistic.Finite

universe u

inductive Instruction (Atom : Type u) (k : ℕ)
  | atom (a : Atom)
  | bot
  | top
  | and (left right : Fin k)
  | or (left right : Fin k)
  | imp (left right : Fin k)

inductive Program (Atom : Type u) : ℕ → Type u
  | nil : Program Atom 0
  | snoc {k} (prior : Program Atom k) (node : Instruction Atom k) : Program Atom (k + 1)

variable {Atom : Type u} {n k : ℕ} {F : Frame n}

namespace Instruction

def formula (prior : Fin k → Formula Atom) : Instruction Atom k → Formula Atom
  | .atom a => .atom a
  | .bot => .bot
  | .top => .top
  | .and a b => .and (prior a) (prior b)
  | .or a b => .or (prior a) (prior b)
  | .imp a b => .imp (prior a) (prior b)

def evaluate (M : Model F Atom) (prior : Fin k → Fin n → Bool) :
    Instruction Atom k → Fin n → Bool
  | .atom a, w => M.value a w
  | .bot, _ => false
  | .top, _ => true
  | .and a b, w => prior a w && prior b w
  | .or a b, w => prior a w || prior b w
  | .imp a b, w => futureImp F (prior a) (prior b) w

theorem evaluate_eq (M : Model F Atom) (formulas : Fin k → Formula Atom)
    (values : Fin k → Fin n → Bool)
    (h : ∀ i w, values i w = M.evaluate (formulas i) w)
    (node : Instruction Atom k) (w : Fin n) :
    node.evaluate M values w = M.evaluate (node.formula formulas) w := by
  cases node <;> simp [evaluate, formula, Model.evaluate, Formula.top, futureImp, h]

end Instruction

namespace Program

def formulas : {k : ℕ} → Program Atom k → Fin k → Formula Atom
  | _, .nil => Fin.elim0
  | _, .snoc prior node => Fin.lastCases (node.formula prior.formulas) prior.formulas

def evaluate (M : Model F Atom) : {k : ℕ} → Program Atom k → Fin k → Fin n → Bool
  | _, .nil => Fin.elim0
  | _, .snoc prior node => Fin.lastCases (node.evaluate M (prior.evaluate M)) (prior.evaluate M)

theorem evaluate_eq (M : Model F Atom) (P : Program Atom k) (i : Fin k) (w : Fin n) :
    P.evaluate M i w = M.evaluate (P.formulas i) w := by
  induction P generalizing w with
  | nil => exact Fin.elim0 i
  | snoc prior node ih =>
    induction i using Fin.lastCases with
    | last =>
      simpa [evaluate, formulas] using node.evaluate_eq M prior.formulas (prior.evaluate M) ih w
    | cast i => simpa [evaluate, formulas] using ih i w

theorem evaluate_iff_forces (M : Model F Atom) (P : Program Atom k) (i : Fin k) (w : Fin n) :
    P.evaluate M i w = true ↔ M.semantic.Forces ⟨w⟩ (P.formulas i) := by
  rw [evaluate_eq, Model.evaluate_iff_forces]

theorem evaluate_persistent (M : Model F Atom) (P : Program Atom k) (i : Fin k)
    {w v : Fin n} (h : F.access w v = true) :
    P.evaluate M i w = true → P.evaluate M i v = true := by
  rw [evaluate_eq, evaluate_eq]
  exact M.evaluate_mono _ h

end Program

end MinervaOrder.Intuitionistic.Finite

/-- info: 'MinervaOrder.Intuitionistic.Finite.Instruction.evaluate_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Instruction.evaluate_eq

/-- info: 'MinervaOrder.Intuitionistic.Finite.Program.evaluate_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Program.evaluate_eq

/-- info: 'MinervaOrder.Intuitionistic.Finite.Program.evaluate_iff_forces' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Program.evaluate_iff_forces

/-- info: 'MinervaOrder.Intuitionistic.Finite.Program.evaluate_persistent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Program.evaluate_persistent
