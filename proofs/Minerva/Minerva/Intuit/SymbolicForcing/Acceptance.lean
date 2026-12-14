import Minerva.Intuit.SymbolicForcing.Cutoffs
import Minerva.Intuit.Program

/-! Typed Program acceptance binds finite equations to all stored DAG nodes.
The accepted mathematical artifact has no forcing field or source oracle. -/

namespace Minerva.Intuit.SymbolicForcing

open WeightedObserver MinervaOrder.Intuitionistic MinervaOrder.Intuitionistic.Finite

universe u v r
variable {Atom : Type u} [Fintype Atom] [DecidableEq Atom]
variable (w : Cost Atom) (menu : WeightedObserver.Menu) (nonempty : menu.demands.Nonempty)

def atomRow (a : Atom) : Row menu nonempty Atom := fun S r =>
  if a ∈ S then ⊤ else finiteCut r.val

def bottomRow : Row menu nonempty Atom := fun _ r => finiteCut r.val

def topRow : Row menu nonempty Atom := fun _ _ => ⊤

omit [Fintype Atom] in
/-- Atomic rows obey the finite-residue convention. -/
theorem atomRow_valid (a : Atom) : (atomRow menu nonempty a).Valid menu nonempty := by
  intro S r
  unfold atomRow
  split
  · trivial
  · exact Nat.mod_eq_of_lt r.isLt

omit [Fintype Atom] [DecidableEq Atom] in
/-- The all-false cutoff is the residue itself. -/
theorem bottomRow_valid : (bottomRow menu nonempty (Atom := Atom)).Valid menu nonempty := by
  intro S r
  exact Nat.mod_eq_of_lt r.isLt

omit [Fintype Atom] [DecidableEq Atom] in
/-- Tagged infinity is the all-true cutoff. -/
theorem topRow_valid : (topRow menu nonempty (Atom := Atom)).Valid menu nonempty := by
  intro S r
  trivial

def NodeEquation (P : Phase) (C : NeutralCertificate menu nonempty) {g : Nat}
    (prior : Fin g → Row menu nonempty Atom) (B : Row menu nonempty Atom)
    (node : Instruction Atom g) : Prop :=
  match node with
  | .atom a => B = atomRow menu nonempty a
  | .bot => B = bottomRow menu nonempty
  | .top => B = topRow menu nonempty
  | .and a b => ∀ S r, B S r = min (prior a S r) (prior b S r)
  | .or a b => ∀ S r, B S r = max (prior a S r) (prior b S r)
  | .imp a b => ImpEquation menu nonempty w P C (prior a) (prior b) B

def ProgramEquations (P : Phase) (C : NeutralCertificate menu nonempty) :
    {g : Nat} → Program Atom g → (Fin g → Row menu nonempty Atom) → Prop
  | _, .nil, _ => True
  | g + 1, .snoc code node, rows =>
    ProgramEquations P C code (fun i => rows i.castSucc) ∧
      NodeEquation w menu nonempty P C (fun i => rows i.castSucc) (rows (Fin.last g)) node

structure Artifact (w : Cost Atom) (menu : WeightedObserver.Menu)
    (nonempty : menu.demands.Nonempty) {g : Nat} (code : Program Atom g) where
  phase : Phase
  neutral : NeutralCertificate menu nonempty
  rows : Fin g → Row menu nonempty Atom

def Artifact.Accepted {g : Nat} {code : Program Atom g} (A : Artifact w menu nonempty code) : Prop :=
  A.phase.Valid w menu ∧ A.neutral.Valid menu nonempty ∧
    (∀ i, (A.rows i).Valid menu nonempty) ∧
    ProgramEquations w menu nonempty A.phase A.neutral code A.rows

def Artifact.InScope {g : Nat} {code : Program Atom g} (A : Artifact w menu nonempty code)
    (S : Finset Atom) (k : Nat) : Prop := A.phase.InScope w menu S k

variable {State : Type v} {Return : Type r} (e : Execution Atom State Return)

private theorem node_correct (policy : e.GlobalMenu w menu) (uniform : e.Uniform w)
    (P : Phase) (pv : P.Valid w menu) (C : NeutralCertificate menu nonempty)
    (cv : C.Valid menu nonempty) {g : Nat} (formulas : Fin g → Formula Atom)
    (prior : Fin g → Row menu nonempty Atom) (B : Row menu nonempty Atom)
    (valid : ∀ i, (prior i).Valid menu nonempty)
    (correct : ∀ i, RowCorrect menu nonempty w P e policy.covered (formulas i) (prior i))
    (node : Instruction Atom g) (equation : NodeEquation w menu nonempty P C prior B node) :
    RowCorrect menu nonempty w P e policy.covered (node.formula formulas) B := by
  intro source scope
  let x := e.credit source / Menu.modulus menu
  have remainder : (residue menu nonempty x).val ≤ x := Nat.mod_le _ _
  cases node with
  | atom a =>
    rw [Instruction.formula, e.atom_iff w policy.covered]
    rw [show B = atomRow menu nonempty a from equation]
    unfold good atomRow
    by_cases present : a ∈ e.present source
    · simp [present, finiteCut]
    · rw [if_neg present]
      constructor
      · exact False.elim ∘ present
      · intro below
        exact (not_lt_of_ge ((WithTop.coe_le_coe (α := Nat)).mpr remainder) below).elim
  | bot =>
    rw [Instruction.formula, show B = bottomRow menu nonempty from equation]
    change False ↔ finiteCut x < finiteCut (residue menu nonempty x).val
    constructor
    · exact False.elim
    · intro below
      exact not_lt_of_ge ((WithTop.coe_le_coe (α := Nat)).mpr remainder) below
  | top =>
    rw [Instruction.formula, show B = topRow menu nonempty from equation]
    constructor
    · intro _; exact WithTop.coe_lt_top _
    · intro _; exact (e.model w policy.covered).forces_top _
  | and a b =>
    change ((e.model w policy.covered).Forces ⟨source⟩ (formulas a) ∧
      (e.model w policy.covered).Forces ⟨source⟩ (formulas b)) ↔ _
    rw [correct a source scope, correct b source scope]
    unfold good
    rw [show B (e.present source) (residue menu nonempty x) =
      min (prior a (e.present source) (residue menu nonempty x))
        (prior b (e.present source) (residue menu nonempty x)) from equation _ _, lt_min_iff]
  | or a b =>
    change ((e.model w policy.covered).Forces ⟨source⟩ (formulas a) ∨
      (e.model w policy.covered).Forces ⟨source⟩ (formulas b)) ↔ _
    rw [correct a source scope, correct b source scope]
    unfold good
    rw [show B (e.present source) (residue menu nonempty x) =
      max (prior a (e.present source) (residue menu nonempty x))
        (prior b (e.present source) (residue menu nonempty x)) from equation _ _, lt_max_iff]
  | imp a b =>
    exact imp_forces_iff menu nonempty w P e policy uniform pv C cv
      (formulas a) (formulas b) (prior a) (prior b) B (valid b) (correct a) (correct b)
      equation source scope

private theorem program_correct (policy : e.GlobalMenu w menu) (uniform : e.Uniform w)
    (P : Phase) (pv : P.Valid w menu) (C : NeutralCertificate menu nonempty)
    (cv : C.Valid menu nonempty) {g : Nat} (code : Program Atom g)
    (rows : Fin g → Row menu nonempty Atom) (valid : ∀ i, (rows i).Valid menu nonempty)
    (equations : ProgramEquations w menu nonempty P C code rows) :
    ∀ i, RowCorrect menu nonempty w P e policy.covered (code.formulas i) (rows i) := by
  induction code with
  | nil => intro i; exact Fin.elim0 i
  | @snoc g code node ih =>
    have old := ih (fun i => rows i.castSucc) (fun i => valid i.castSucc) equations.1
    intro i
    induction i using Fin.lastCases with
    | last =>
      simpa [Program.formulas] using node_correct w menu nonempty e policy uniform P pv C cv
        code.formulas (fun i => rows i.castSucc) (rows (Fin.last g))
        (fun i => valid i.castSucc) old node equations.2
    | cast i => simpa [Program.formulas] using old i

/-- Finite acceptance implies exact forcing for every node and every actual credit in scope. -/
theorem accepted_forces_iff (policy : e.GlobalMenu w menu) (uniform : e.Uniform w)
    {g : Nat} (code : Program Atom g) (A : Artifact w menu nonempty code)
    (accepted : A.Accepted w menu nonempty) (source : State)
    (scope : A.InScope w menu nonempty (e.present source) (e.credit source)) (i : Fin g) :
    (e.model w policy.covered).Forces ⟨source⟩ (code.formulas i) ↔
      good menu nonempty (A.rows i) (e.present source) (e.credit source / Menu.modulus menu) :=
  program_correct w menu nonempty e policy uniform A.phase accepted.1 A.neutral accepted.2.1
    code A.rows accepted.2.2.1 accepted.2.2.2 i source scope

/-- Nonforcing is the complementary cutoff inequality, not intuitionistic negation. -/
theorem accepted_notForced_iff (policy : e.GlobalMenu w menu) (uniform : e.Uniform w)
    {g : Nat} (code : Program Atom g) (A : Artifact w menu nonempty code)
    (accepted : A.Accepted w menu nonempty) (source : State)
    (scope : A.InScope w menu nonempty (e.present source) (e.credit source)) (i : Fin g) :
    ¬ (e.model w policy.covered).Forces ⟨source⟩ (code.formulas i) ↔
      A.rows i (e.present source) (residue menu nonempty (e.credit source / Menu.modulus menu)) ≤
        finiteCut (e.credit source / Menu.modulus menu) := by
  rw [accepted_forces_iff w menu nonempty e policy uniform code A accepted source scope i, good,
    not_lt]

def Artifact.query {g : Nat} {code : Program Atom g} (A : Artifact w menu nonempty code)
    (i : Fin g) (S : Finset Atom) (k : Nat) : Bool :=
  decide (finiteCut (k / Menu.modulus menu) <
    A.rows i S (residue menu nonempty (k / Menu.modulus menu)))

theorem accepted_query_iff (policy : e.GlobalMenu w menu) (uniform : e.Uniform w)
    {g : Nat} (code : Program Atom g) (A : Artifact w menu nonempty code)
    (accepted : A.Accepted w menu nonempty) (source : State)
    (scope : A.InScope w menu nonempty (e.present source) (e.credit source)) (i : Fin g) :
    A.query w menu nonempty i (e.present source) (e.credit source) = true ↔
      (e.model w policy.covered).Forces ⟨source⟩ (code.formulas i) := by
  rw [Artifact.query, decide_eq_true_eq]
  exact (accepted_forces_iff w menu nonempty e policy uniform code A accepted source scope i).symm

/-- A rejected implication yields an actual complete-return path and exact expenditure. -/
theorem accepted_imp_refutation (policy : e.GlobalMenu w menu) (uniform : e.Uniform w)
    {g : Nat} (code : Program Atom g) (A : Artifact w menu nonempty code)
    (accepted : A.Accepted w menu nonempty) (source : State)
    (scope : A.InScope w menu nonempty (e.present source) (e.credit source))
    (i a b : Fin g) (imp : code.formulas i = .imp (code.formulas a) (code.formulas b))
    (failed : A.rows i (e.present source)
      (residue menu nonempty (e.credit source / Menu.modulus menu)) ≤
        finiteCut (e.credit source / Menu.modulus menu)) :
    ∃ target receipts counts, e.calls.Path receipts source target ∧
      e.present source ⊆ e.present target ∧
      e.credit source = e.credit target + w.sum (e.present target \ e.present source) +
        menu.spend counts ∧
      (e.model w policy.covered).Forces ⟨target⟩ (code.formulas a) ∧
      ¬ (e.model w policy.covered).Forces ⟨target⟩ (code.formulas b) := by
  classical
  have failure := (accepted_notForced_iff w menu nonempty e policy uniform code A
    accepted source scope i).mpr failed
  rw [imp] at failure
  change ¬ (∀ target : e.World, e.calls.Reach source target.state →
    (e.model w policy.covered).Forces target (code.formulas a) →
      (e.model w policy.covered).Forces target (code.formulas b)) at failure
  obtain ⟨target, failure⟩ := not_forall.mp failure
  obtain ⟨future, failure⟩ := Classical.not_imp.mp failure
  obtain ⟨left, right⟩ := Classical.not_imp.mp failure
  obtain ⟨receipts, path⟩ := e.calls.reach_iff_path.mp future
  obtain ⟨nested, counts, budget⟩ := e.path_expenditure w menu policy path
  exact ⟨target.state, receipts, counts, path, nested, budget, left, right⟩

end Minerva.Intuit.SymbolicForcing

/-- info: 'Minerva.Intuit.SymbolicForcing.atomRow_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.SymbolicForcing.atomRow_valid
/-- info: 'Minerva.Intuit.SymbolicForcing.bottomRow_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.SymbolicForcing.bottomRow_valid
/-- info: 'Minerva.Intuit.SymbolicForcing.topRow_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.SymbolicForcing.topRow_valid
/-- info: 'Minerva.Intuit.SymbolicForcing.accepted_forces_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.SymbolicForcing.accepted_forces_iff
/-- info: 'Minerva.Intuit.SymbolicForcing.accepted_notForced_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.SymbolicForcing.accepted_notForced_iff
/-- info: 'Minerva.Intuit.SymbolicForcing.accepted_query_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.SymbolicForcing.accepted_query_iff
/-- info: 'Minerva.Intuit.SymbolicForcing.accepted_imp_refutation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.SymbolicForcing.accepted_imp_refutation
