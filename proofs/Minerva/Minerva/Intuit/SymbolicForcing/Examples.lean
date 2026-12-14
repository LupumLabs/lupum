import Minerva.Intuit.SymbolicForcing.Acceptance
import Minerva.Intuit.WeightedObserver.GlobalMenuExamples
import Mathlib.Tactic.FinCases

/-! Accepted and rejected finite artifacts. These controls stay outside public
imports and reuse the existing complete-return example execution. -/

namespace Minerva.Intuit.SymbolicForcing.Examples

open WeightedObserver MinervaOrder.Intuitionistic MinervaOrder.Intuitionistic.Finite

abbrev one := GlobalMenuExamples.one
abbrev menu23 := GlobalMenuExamples.spendTwoThree

def h23 : menu23.demands.Nonempty := by decide

def zeroPhase : Phase := ⟨0, 1⟩

def certificate23 : NeutralCertificate menu23 h23 where
  value r := if r.val = 0 then 0 else 3
  parent r := if r.val = 0 then none else some (residue menu23 h23 0, ⟨3, by decide⟩)

theorem normalization23 : Menu.modulus menu23 = 1 ∧ Menu.delta menu23 h23 = 2 := by decide

theorem certificate23_valid : certificate23.Valid menu23 h23 := by
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · intro r
    fin_cases r <;> decide
  · intro r nonzero
    fin_cases r
    · exact (nonzero rfl).elim
    · exact ⟨residue menu23 h23 0, ⟨3, by decide⟩, by decide, by decide, by decide⟩
  · intro r d
    have member : d.val = 2 ∨ d.val = 3 := by
      have member := d.property
      change d.val ∈ ({2, 3} : Finset Nat) at member
      simpa only [Finset.mem_insert, Finset.mem_singleton] using member
    obtain two | three := member
    · have equal : d = ⟨2, by decide⟩ := Subtype.ext two
      subst d
      fin_cases r <;> decide
    · have equal : d = ⟨3, by decide⟩ := Subtype.ext three
      subst d
      fin_cases r <;> decide

private theorem unit_mask (S : Finset Unit) : S = ∅ ∨ S = {()} := by
  by_cases present : () ∈ S
  · right
    apply Finset.eq_singleton_iff_unique_mem.mpr
    exact ⟨present, fun _ _ => rfl⟩
  · left
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a member
    exact present (by simpa using member)

theorem zeroPhase_valid : zeroPhase.Valid one menu23 := by
  refine ⟨by decide, by decide, ?_⟩
  intro S
  rfl

def negRow : Row menu23 h23 Unit := fun S r =>
  if () ∈ S then finiteCut r.val else if r.val = 0 then finiteCut 2 else finiteCut 1

def doubleNegRow : Row menu23 h23 Unit := fun S r =>
  if () ∈ S then ⊤ else if r.val = 0 then finiteCut 0 else finiteCut 3

def program : Program Unit 8 :=
  .snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc
    (.snoc .nil (.atom ())) .bot) (.imp 0 1)) (.imp 2 1))
      (.or 3 3)) (.and 4 3)) .top) (.imp 6 0)

def rows : Fin 8 → Row menu23 h23 Unit :=
  Fin.lastCases (atomRow menu23 h23 ())
    (Fin.lastCases (topRow menu23 h23)
      (Fin.lastCases doubleNegRow (Fin.lastCases doubleNegRow
        (Fin.lastCases doubleNegRow (Fin.lastCases negRow
          (Fin.lastCases (bottomRow menu23 h23)
            (Fin.lastCases (atomRow menu23 h23 ()) Fin.elim0)))))))

def artifact : Artifact one menu23 h23 program := ⟨zeroPhase, certificate23, rows⟩

private theorem row_valid_neg : negRow.Valid menu23 h23 := by
  intro S r
  obtain empty | present := unit_mask S
  · subst S
    fin_cases r
    · change 2 % Menu.delta menu23 h23 = 0
      decide
    · change 1 % Menu.delta menu23 h23 = 1
      decide
  · subst S
    fin_cases r
    · change 0 % Menu.delta menu23 h23 = 0
      decide
    · change 1 % Menu.delta menu23 h23 = 1
      decide

private theorem row_valid_doubleNeg : doubleNegRow.Valid menu23 h23 := by
  intro S r
  obtain empty | present := unit_mask S
  · subst S
    fin_cases r
    · change 0 % Menu.delta menu23 h23 = 0
      decide
    · change 3 % Menu.delta menu23 h23 = 1
      decide
  · subst S
    fin_cases r <;> exact True.intro

private theorem row_valid_atom : (atomRow menu23 h23 ()).Valid menu23 h23 :=
  atomRow_valid menu23 h23 ()

private theorem row_valid_bottom : (bottomRow menu23 h23 (Atom := Unit)).Valid menu23 h23 :=
  bottomRow_valid menu23 h23

private theorem row_valid_top : (topRow menu23 h23 (Atom := Unit)).Valid menu23 h23 :=
  topRow_valid menu23 h23

private theorem neg_equation : ImpEquation menu23 h23 one zeroPhase certificate23
    (atomRow menu23 h23 ()) (bottomRow menu23 h23) negRow := by
  intro S r
  obtain empty | present := unit_mask S
  · subst S; fin_cases r <;> decide
  · subst S; fin_cases r <;> decide

private theorem doubleNeg_equation : ImpEquation menu23 h23 one zeroPhase certificate23
    negRow (bottomRow menu23 h23) doubleNegRow := by
  intro S r
  obtain empty | present := unit_mask S
  · subst S; fin_cases r <;> decide
  · subst S; fin_cases r <;> decide

private theorem self_refutation_equation : ImpEquation menu23 h23 one zeroPhase certificate23
    (topRow menu23 h23) (atomRow menu23 h23 ()) (atomRow menu23 h23 ()) := by
  intro S r
  obtain empty | present := unit_mask S
  · subst S; fin_cases r <;> decide
  · subst S; fin_cases r <;> decide

/-- The artifact includes nontrivial implications and repeated earlier references. -/
theorem artifact_accepted : artifact.Accepted one menu23 h23 := by
  refine ⟨zeroPhase_valid, certificate23_valid, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact row_valid_atom
    · exact row_valid_bottom
    · exact row_valid_neg
    · exact row_valid_doubleNeg
    · exact row_valid_doubleNeg
    · exact row_valid_doubleNeg
    · exact row_valid_top
    · exact row_valid_atom
  · change ProgramEquations one menu23 h23 zeroPhase certificate23 program rows
    simp only [ProgramEquations, program, rows, NodeEquation, Fin.lastCases_last,
      Fin.lastCases_castSucc]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, neg_equation⟩, doubleNeg_equation⟩,
      fun _ _ => (max_self _).symm⟩, fun _ _ => (min_self _).symm⟩, True.intro⟩,
        self_refutation_equation⟩

abbrev execution := GlobalMenuExamples.execution one menu23

private theorem every_credit_scope (source : Canonical.State Unit) :
    artifact.InScope one menu23 h23 (execution.present source) (execution.credit source) := by
  change 0 ≤ phase one menu23 source.present source.credit ∧
    phase one menu23 source.present source.credit < 1
  exact ⟨Nat.zero_le _, by simpa only [normalization23.1] using
      (phase_lt one menu23 h23 source.present source.credit)⟩

/-- One accepted artifact covers every actual source and arbitrary natural credit. -/
theorem all_nodes_all_credits (source : Canonical.State Unit) (i : Fin 8) :
    artifact.query one menu23 h23 i source.present source.credit = true ↔
      (execution.model one (GlobalMenuExamples.policy one menu23).covered).Forces ⟨source⟩
        (program.formulas i) :=
  accepted_query_iff one menu23 h23 execution (GlobalMenuExamples.policy one menu23)
    (GlobalMenuExamples.uniform one menu23) program artifact artifact_accepted source
    (every_credit_scope source) i

/-- Credit one forces double negation; the neutral hole makes credit two fail it. -/
theorem neutral_hole :
    artifact.query one menu23 h23 3 ∅ 1 = true ∧
      artifact.query one menu23 h23 3 ∅ 2 = false ∧
      artifact.query one menu23 h23 3 ∅ 3 = false := by decide

/-- A NotForced atom need not have its intuitionistic negation forced. -/
theorem neither_atom_nor_negation :
    ¬ (execution.model one (GlobalMenuExamples.policy one menu23).covered).Forces ⟨⟨∅, 1⟩⟩
      (.atom ()) ∧
    ¬ (execution.model one (GlobalMenuExamples.policy one menu23).covered).Forces ⟨⟨∅, 1⟩⟩
      (Formula.neg (.atom ())) := by
  constructor
  · have checked := all_nodes_all_credits ⟨∅, 1⟩ 0
    exact fun forced => Bool.noConfusion (show artifact.query one menu23 h23 0 ∅ 1 = true from checked.mpr forced)
  · have checked := all_nodes_all_credits ⟨∅, 1⟩ 2
    exact fun forced => Bool.noConfusion (show artifact.query one menu23 h23 2 ∅ 1 = true from checked.mpr forced)


/-- A forged infinity row is rejected by the finite implication equation. -/
theorem forged_negation_rejected :
    ¬ ImpEquation menu23 h23 one zeroPhase certificate23
      (atomRow menu23 h23 ()) (bottomRow menu23 h23) (topRow menu23 h23) := by
  intro valid
  have checked := valid {()} (residue menu23 h23 0)
  have impossible : ¬ ((topRow menu23 h23 (Atom := Unit)) {()} (residue menu23 h23 0) =
      min (neutralPredecessor menu23 h23 certificate23 (atomRow menu23 h23 ())
        (bottomRow menu23 h23) {()} (residue menu23 h23 0))
        (acquisitionPredecessor menu23 h23 one zeroPhase (topRow menu23 h23)
          {()} (residue menu23 h23 0))) := by decide
  exact impossible checked

def badParents : NeutralCertificate menu23 h23 :=
  { certificate23 with parent := fun _ => none }

theorem missing_parent_rejected : ¬ badParents.Valid menu23 h23 := by
  intro valid
  obtain ⟨previous, demand, parent, _, _⟩ := valid.parent (residue menu23 h23 1) (by decide)
  change none = some (previous, demand) at parent
  contradiction

def badDistance : NeutralCertificate menu23 h23 :=
  { certificate23 with value := fun r => if r.val = 0 then 0 else 5 }

theorem wrong_distance_rejected : ¬ badDistance.Valid menu23 h23 := by
  intro valid
  have edge := valid.edge (residue menu23 h23 0) ⟨3, by decide⟩
  have impossible : ¬ (badDistance.value (residue menu23 h23
      ((residue menu23 h23 0).val + Menu.normalized menu23 ⟨3, by decide⟩)) ≤
        badDistance.value (residue menu23 h23 0) + Menu.normalized menu23 ⟨3, by decide⟩) := by decide
  exact impossible edge

def singletonMenu (d : Nat) (positive : 0 < d) : WeightedObserver.Menu where
  demands := {d}
  positive n member := by
    have equal : n = d := Finset.mem_singleton.mp member
    simpa [equal] using positive

def singletonNonempty (d : Nat) (positive : 0 < d) :
    (singletonMenu d positive).demands.Nonempty := by simp [singletonMenu]

theorem singleton_normalization (d : Nat) (positive : 0 < d) :
    Menu.modulus (singletonMenu d positive) = d ∧
      Menu.delta (singletonMenu d positive) (singletonNonempty d positive) = 1 := by
  simp [Menu.modulus, Menu.delta, singletonMenu, WeightedObserver.Menu.minimum,
    Nat.div_self positive]

theorem huge_singleton_normalization :
    Menu.delta (singletonMenu (2 ^ 1000) (Nat.pow_pos (by decide))) (singletonNonempty _ _) = 1 :=
  (singleton_normalization _ _).2

abbrev menu4 := singletonMenu 4 (by decide)
abbrev h4 := singletonNonempty 4 (by decide)
def phase4 : Phase := ⟨1, 3⟩

def certificate4 : NeutralCertificate menu4 h4 :=
  ⟨fun _ => 0, fun _ => none⟩

theorem certificate4_valid : certificate4.Valid menu4 h4 := by
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · intro r; fin_cases r; decide
  · intro r nonzero; fin_cases r; exact (nonzero rfl).elim
  · intro r d
    have equal : d = ⟨4, by decide⟩ := Subtype.ext (Finset.mem_singleton.mp d.property)
    subst d
    fin_cases r
    decide

/-- A homogeneous nonmaximal interval is sound. -/
theorem phase4_valid : phase4.Valid one menu4 := by
  refine ⟨by decide, by decide, ?_⟩
  intro S
  obtain empty | present := unit_mask S
  · subst S; decide
  · subst S; decide

/-- The upper endpoint is excluded; potential phase, not raw credit, is tested. -/
theorem phase_boundaries :
    phase4.InScope one menu4 ∅ 1 ∧ phase4.InScope one menu4 ∅ 2 ∧
      ¬ phase4.InScope one menu4 ∅ 0 ∧ ¬ phase4.InScope one menu4 ∅ 3 := by
  unfold Phase.InScope
  decide

theorem crossing_phase_rejected : ¬ (Phase.mk 0 2).Valid one menu4 := by
  intro valid
  have checked := valid.2.2 {()}
  have impossible : ¬ (level one menu4 0 {()} = level one menu4 1 {()}) := by decide
  exact impossible checked

/-- Positive raw acquisition weight can have normalized cost zero. -/
theorem acquisition_cost_zero : one.weight () = 1 ∧
    acquisitionCost menu4 one phase4 ∅ {()} = 0 := by decide

theorem potential_phase_differs_from_credit :
    phase one menu4 {()} 0 = 1 ∧ 0 % Menu.modulus menu4 = 0 := by decide

def program4 : Program Unit 3 := .snoc (.snoc (.snoc .nil (.atom ())) .bot) (.imp 0 1)

def rows4 : Fin 3 → Row menu4 h4 Unit :=
  Fin.lastCases (bottomRow menu4 h4)
    (Fin.lastCases (bottomRow menu4 h4) (Fin.lastCases (atomRow menu4 h4 ()) Fin.elim0))

def artifact4 : Artifact one menu4 h4 program4 := ⟨phase4, certificate4, rows4⟩

private theorem zero_cost_equation : ImpEquation menu4 h4 one phase4 certificate4
    (atomRow menu4 h4 ()) (bottomRow menu4 h4) (bottomRow menu4 h4) := by
  intro S r
  obtain empty | present := unit_mask S
  · subst S; fin_cases r; decide
  · subst S; fin_cases r; decide

theorem zero_cost_artifact_accepted : artifact4.Accepted one menu4 h4 := by
  refine ⟨phase4_valid, certificate4_valid, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact atomRow_valid menu4 h4 ()
    · exact bottomRow_valid menu4 h4
    · exact bottomRow_valid menu4 h4
  · change ProgramEquations one menu4 h4 phase4 certificate4 program4 rows4
    simp only [ProgramEquations, program4, rows4, NodeEquation, Fin.lastCases_last,
      Fin.lastCases_castSucc]
    exact ⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, zero_cost_equation⟩

def emptyCost : Cost Empty := ⟨Empty.elim, fun a => Empty.elim a⟩
def emptyProgram : Program Empty 0 := .nil

def emptyArtifact : Artifact emptyCost menu23 h23 emptyProgram :=
  ⟨zeroPhase, certificate23, Fin.elim0⟩

theorem empty_program_accepted : emptyArtifact.Accepted emptyCost menu23 h23 := by
  refine ⟨?_, certificate23_valid, (fun i => Fin.elim0 i), True.intro⟩
  refine ⟨by decide, by decide, ?_⟩
  intro S
  rfl

def emptyAtomsProgram : Program Empty 3 := .snoc (.snoc (.snoc .nil .bot) .top) (.imp 1 1)

def emptyAtomsArtifact : Artifact emptyCost menu23 h23 emptyAtomsProgram :=
  ⟨zeroPhase, certificate23,
    Fin.lastCases (topRow menu23 h23)
      (Fin.lastCases (topRow menu23 h23) (Fin.lastCases (bottomRow menu23 h23) Fin.elim0))⟩

theorem empty_atoms_accepted : emptyAtomsArtifact.Accepted emptyCost menu23 h23 := by
  refine ⟨?_, certificate23_valid, ?_, ?_⟩
  · refine ⟨by decide, by decide, ?_⟩
    intro S; rfl
  · intro i
    fin_cases i
    · exact bottomRow_valid menu23 h23
    · exact topRow_valid menu23 h23
    · exact topRow_valid menu23 h23
  · change ProgramEquations emptyCost menu23 h23 zeroPhase certificate23 emptyAtomsProgram
      (Fin.lastCases (topRow menu23 h23)
        (Fin.lastCases (topRow menu23 h23) (Fin.lastCases (bottomRow menu23 h23) Fin.elim0)))
    simp only [ProgramEquations, emptyAtomsProgram, NodeEquation, Fin.lastCases_last,
      Fin.lastCases_castSucc]
    refine ⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, ?_⟩
    intro S r
    have empty : S = ∅ := Finset.eq_empty_of_isEmpty S
    subst S
    fin_cases r <;> decide

/-- Empty menus have exact energy accounting without inventing a gcd/minimum table. -/
theorem empty_menu_energy (source : Canonical.State Unit) (T : Finset Unit) (j : Nat) :
    (∃ target receipts, (GlobalMenuExamples.execution one GlobalMenuExamples.noSpending).calls.Path
      receipts source target ∧ target.present = T ∧ target.credit = j) ↔
    (source.present ⊆ T ∧ source.credit = j + one.sum (T \ source.present)) :=
  (GlobalMenuExamples.execution one GlobalMenuExamples.noSpending).empty_menu_realize_iff
    one GlobalMenuExamples.noSpending (GlobalMenuExamples.policy one GlobalMenuExamples.noSpending)
    (GlobalMenuExamples.uniform one GlobalMenuExamples.noSpending) rfl source T j


/-- A cutoff failure supplies retained complete returns and original-demand counts. -/
theorem neutral_hole_returned_refutation :
    ∃ target receipts counts, execution.calls.Path receipts (⟨∅, 2⟩ : Canonical.State Unit) target ∧
      execution.present (⟨∅, 2⟩ : Canonical.State Unit) ⊆ execution.present target ∧
      execution.credit (⟨∅, 2⟩ : Canonical.State Unit) = execution.credit target +
        one.sum (execution.present target \ execution.present (⟨∅, 2⟩ : Canonical.State Unit)) +
          menu23.spend counts ∧
      (execution.model one (GlobalMenuExamples.policy one menu23).covered).Forces ⟨target⟩
        (program.formulas 2) ∧
      ¬ (execution.model one (GlobalMenuExamples.policy one menu23).covered).Forces ⟨target⟩
        (program.formulas 1) :=
  accepted_imp_refutation one menu23 h23 execution (GlobalMenuExamples.policy one menu23)
    (GlobalMenuExamples.uniform one menu23) program artifact artifact_accepted ⟨∅, 2⟩
      (every_credit_scope ⟨∅, 2⟩) 3 2 1 rfl (by decide)

/-- Empty atom domains still validate the empty acquisition fold and all credits. -/
theorem empty_atoms_all_credits (k : Nat) :
    ((GlobalMenuExamples.execution emptyCost menu23).model emptyCost
      (GlobalMenuExamples.policy emptyCost menu23).covered).Forces ⟨⟨∅, k⟩⟩
        (emptyAtomsProgram.formulas 2) := by
  apply (accepted_forces_iff emptyCost menu23 h23 (GlobalMenuExamples.execution emptyCost menu23)
    (GlobalMenuExamples.policy emptyCost menu23) (GlobalMenuExamples.uniform emptyCost menu23)
    emptyAtomsProgram emptyAtomsArtifact empty_atoms_accepted ⟨∅, k⟩ ?_ 2).mpr
  · exact WithTop.coe_lt_top _
  · change 0 ≤ phase emptyCost menu23 ∅ k ∧ phase emptyCost menu23 ∅ k < 1
    exact ⟨Nat.zero_le _, by simpa only [normalization23.1] using (phase_lt emptyCost menu23 h23 ∅ k)⟩


/-- The first all-false cutoff in residue one is one, not a zero sentinel. -/
theorem false_cutoff_is_residue :
    rows 1 ∅ (residue menu23 h23 1) = finiteCut 1 := by decide

/-- An incorrectly zeroed all-false table fails the finite payload check. -/
theorem zero_false_row_rejected :
    ¬ Row.Valid menu23 h23 (fun (_ : Finset Unit) (_ : Residue menu23 h23) => finiteCut 0) := by
  intro valid
  have checked := valid.finite_payload menu23 h23 ∅ (residue menu23 h23 1) 0 rfl
  have impossible : ¬ (0 % Menu.delta menu23 h23 = (residue menu23 h23 1).val) := by decide
  exact impossible checked

/-- Infinity remains all true at arbitrary credit. -/
theorem infinity_all_credits (k : Nat) : artifact.query one menu23 h23 6 ∅ k = true := by rfl

end Minerva.Intuit.SymbolicForcing.Examples

/-- info: 'Minerva.Intuit.SymbolicForcing.Examples.normalization23' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.SymbolicForcing.Examples.normalization23
/-- info: 'Minerva.Intuit.SymbolicForcing.Examples.certificate23_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.SymbolicForcing.Examples.certificate23_valid
/-- info: 'Minerva.Intuit.SymbolicForcing.Examples.zeroPhase_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.SymbolicForcing.Examples.zeroPhase_valid
/-- info: 'Minerva.Intuit.SymbolicForcing.Examples.artifact_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.SymbolicForcing.Examples.artifact_accepted
/-- info: 'Minerva.Intuit.SymbolicForcing.Examples.all_nodes_all_credits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.SymbolicForcing.Examples.all_nodes_all_credits
/-- info: 'Minerva.Intuit.SymbolicForcing.Examples.neutral_hole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.SymbolicForcing.Examples.neutral_hole
/-- info: 'Minerva.Intuit.SymbolicForcing.Examples.neither_atom_nor_negation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.SymbolicForcing.Examples.neither_atom_nor_negation
/-- info: 'Minerva.Intuit.SymbolicForcing.Examples.forged_negation_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.SymbolicForcing.Examples.forged_negation_rejected
/-- info: 'Minerva.Intuit.SymbolicForcing.Examples.missing_parent_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.SymbolicForcing.Examples.missing_parent_rejected
/-- info: 'Minerva.Intuit.SymbolicForcing.Examples.wrong_distance_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.SymbolicForcing.Examples.wrong_distance_rejected
/-- info: 'Minerva.Intuit.SymbolicForcing.Examples.singleton_normalization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.SymbolicForcing.Examples.singleton_normalization
/-- info: 'Minerva.Intuit.SymbolicForcing.Examples.huge_singleton_normalization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.SymbolicForcing.Examples.huge_singleton_normalization
/-- info: 'Minerva.Intuit.SymbolicForcing.Examples.certificate4_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.SymbolicForcing.Examples.certificate4_valid
/-- info: 'Minerva.Intuit.SymbolicForcing.Examples.phase4_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.SymbolicForcing.Examples.phase4_valid
/-- info: 'Minerva.Intuit.SymbolicForcing.Examples.phase_boundaries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.SymbolicForcing.Examples.phase_boundaries
/-- info: 'Minerva.Intuit.SymbolicForcing.Examples.crossing_phase_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.SymbolicForcing.Examples.crossing_phase_rejected
/-- info: 'Minerva.Intuit.SymbolicForcing.Examples.acquisition_cost_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.SymbolicForcing.Examples.acquisition_cost_zero
/-- info: 'Minerva.Intuit.SymbolicForcing.Examples.potential_phase_differs_from_credit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.SymbolicForcing.Examples.potential_phase_differs_from_credit
/-- info: 'Minerva.Intuit.SymbolicForcing.Examples.zero_cost_artifact_accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.SymbolicForcing.Examples.zero_cost_artifact_accepted
/-- info: 'Minerva.Intuit.SymbolicForcing.Examples.empty_program_accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.SymbolicForcing.Examples.empty_program_accepted
/-- info: 'Minerva.Intuit.SymbolicForcing.Examples.empty_atoms_accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.SymbolicForcing.Examples.empty_atoms_accepted
/-- info: 'Minerva.Intuit.SymbolicForcing.Examples.empty_menu_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.SymbolicForcing.Examples.empty_menu_energy
/-- info: 'Minerva.Intuit.SymbolicForcing.Examples.neutral_hole_returned_refutation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.SymbolicForcing.Examples.neutral_hole_returned_refutation
/-- info: 'Minerva.Intuit.SymbolicForcing.Examples.empty_atoms_all_credits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.SymbolicForcing.Examples.empty_atoms_all_credits
/-- info: 'Minerva.Intuit.SymbolicForcing.Examples.false_cutoff_is_residue' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.SymbolicForcing.Examples.false_cutoff_is_residue
/-- info: 'Minerva.Intuit.SymbolicForcing.Examples.zero_false_row_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.SymbolicForcing.Examples.zero_false_row_rejected
/-- info: 'Minerva.Intuit.SymbolicForcing.Examples.infinity_all_credits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.SymbolicForcing.Examples.infinity_all_credits
