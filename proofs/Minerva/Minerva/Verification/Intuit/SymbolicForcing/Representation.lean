import Minerva.Verification.Intuit.SymbolicForcing.Arithmetic
import Intuit.Formula
import Minerva.Intuit.SymbolicForcing.Acceptance

/-! The decoded mathematical subject retains the captured policy and table positions. -/

namespace Minerva.Verification.Intuit.SymbolicForcing.Representation

open Aeneas Aeneas.Std Result intuit
open Minerva.Intuit.WeightedObserver
open Minerva.Intuit.SymbolicForcing

def demandValues (layout : symbolic.check.Layout) : Finset Nat :=
  (layout.demands.val.map (fun value => value.val)).toFinset

structure Prepared (layout : symbolic.check.Layout) : Prop where
  formulaValid : Intuit.Formula.Valid layout.formula.atoms.val layout.formula.nodes
  codeNonempty : layout.formula.nodes.val.length ≠ 0
  weightsLength : layout.weights.val.length = layout.formula.atoms.val
  weightsPositive : ∀ value ∈ layout.weights.val, 0 < value.val
  weightsFit : (layout.weights.val.map (fun value => value.val)).sum ≤ Usize.max
  demandsNonempty : layout.demands.val ≠ []
  demandsPositive : ∀ value ∈ layout.demands.val, 0 < value.val
  demandsIncreasing : layout.demands.val.Pairwise (fun left right => left.val < right.val)
  modulusEq : layout.modulus.val = (demandValues layout).gcd id
  modulusPositive : 0 < layout.modulus.val
  deltaEq : layout.delta.val = (layout.demands.val.headD (0#usize)).val / layout.modulus.val
  deltaPositive : 0 < layout.delta.val
  masksEq : layout.masks.val = 2 ^ layout.formula.atoms.val
  cellsEq : layout.cells.val = layout.formula.nodes.val.length * layout.masks.val * layout.delta.val

structure Tables (layout : symbolic.check.Layout) (candidate : symbolic.SymbolicCandidate) : Prop where
  phaseEq : candidate.phase = layout.phase
  minimaLength : candidate.minima.val.length = layout.delta.val
  parentsLength : candidate.parents.val.length = layout.delta.val
  cutoffsLength : candidate.cutoffs.val.length = layout.cells.val

def cost {layout : symbolic.check.Layout} (prepared : Prepared layout) :
    Cost (Fin layout.formula.atoms.val) where
  weight atom := layout.weights.val[atom.val]'(by rw [prepared.weightsLength]; exact atom.isLt) |>.val
  positive atom := prepared.weightsPositive _ (List.getElem_mem _)

def menu {layout : symbolic.check.Layout} (prepared : Prepared layout) : Menu where
  demands := demandValues layout
  positive demand member := by
    simp only [demandValues, List.mem_toFinset, List.mem_map] at member
    obtain ⟨value, present, equal⟩ := member
    rw [← equal]
    exact prepared.demandsPositive value present

theorem menu_nonempty {layout : symbolic.check.Layout} (prepared : Prepared layout) :
    (menu prepared).demands.Nonempty := by
  cases values : layout.demands.val with
  | nil => exact False.elim (prepared.demandsNonempty values)
  | cons first tail =>
    refine ⟨first.val, ?_⟩
    simp [menu, demandValues, values]

theorem modulus_eq {layout : symbolic.check.Layout} (prepared : Prepared layout) :
    layout.modulus.val = Minerva.Intuit.SymbolicForcing.Menu.modulus (menu prepared) :=
  prepared.modulusEq

theorem minimum_eq {layout : symbolic.check.Layout} (prepared : Prepared layout) :
    (menu prepared).minimum (menu_nonempty prepared) =
      (layout.demands.val.headD (0#usize)).val := by
  cases values : layout.demands.val with
  | nil => exact False.elim (prepared.demandsNonempty values)
  | cons first tail =>
    have ordered : ∀ value ∈ tail, first.val < value.val :=
      (List.pairwise_cons.mp (by simpa only [values] using prepared.demandsIncreasing)).1
    simp only [List.headD_cons]
    change (menu prepared).demands.min' (menu_nonempty prepared) = first.val
    apply (Finset.min'_eq_iff (menu prepared).demands (menu_nonempty prepared) first.val).mpr
    constructor
    · simp [menu, demandValues, values]
    · intro demand member
      simp only [menu, demandValues, List.mem_toFinset, List.mem_map] at member
      obtain ⟨value, present, equal⟩ := member
      rw [← equal]
      simp only [values, List.mem_cons] at present
      rcases present with same | later
      · subst value
        exact le_rfl
      · exact Nat.le_of_lt (ordered value later)

theorem delta_eq {layout : symbolic.check.Layout} (prepared : Prepared layout) :
    layout.delta.val = Minerva.Intuit.SymbolicForcing.Menu.delta (menu prepared)
      (menu_nonempty prepared) := by
  rw [Minerva.Intuit.SymbolicForcing.Menu.delta, minimum_eq, ← modulus_eq]
  exact prepared.deltaEq

def demandAt {layout : symbolic.check.Layout} (prepared : Prepared layout)
    (index : Fin layout.demands.val.length) : (menu prepared).demands :=
  ⟨layout.demands.val[index.val].val, by
    simp only [menu, demandValues, List.mem_toFinset, List.mem_map]
    exact ⟨_, List.getElem_mem index.isLt, rfl⟩⟩

theorem demandAt_value {layout : symbolic.check.Layout} (prepared : Prepared layout)
    (index : Fin layout.demands.val.length) :
    (demandAt prepared index).val =
      (layout.demands.val.getD index.val (0#usize)).val := by
  simp [demandAt, List.getD, index.isLt]

theorem demandAt_normalized {layout : symbolic.check.Layout} (prepared : Prepared layout)
    (index : Fin layout.demands.val.length) :
    Menu.normalized (menu prepared) (demandAt prepared index) =
      (layout.demands.val.getD index.val (0#usize)).val / layout.modulus.val := by
  rw [Menu.normalized, demandAt_value, ← modulus_eq]

theorem demandAt_surjective {layout : symbolic.check.Layout} (prepared : Prepared layout) :
    Function.Surjective (demandAt prepared) := by
  intro demand
  have member := demand.property
  simp only [menu, demandValues, List.mem_toFinset, List.mem_map] at member
  obtain ⟨value, present, equal⟩ := member
  obtain ⟨index, bound, atIndex⟩ := List.mem_iff_getElem.mp present
  refine ⟨⟨index, bound⟩, ?_⟩
  apply Subtype.ext
  simp only [demandAt, atIndex]
  exact equal

def code {layout : symbolic.check.Layout} (prepared : Prepared layout) :=
  Intuit.Formula.program layout.formula.nodes prepared.formulaValid
    layout.formula.nodes.val.length le_rfl

theorem code_node {layout : symbolic.check.Layout} (prepared : Prepared layout)
    (index : Fin layout.formula.nodes.val.length) :
    (code prepared).formulas index =
      (Intuit.Formula.instruction layout.formula.nodes.val[index.val]
        (prepared.formulaValid index)).formula (fun earlier : Fin index.val =>
          (code prepared).formulas ⟨earlier.val, lt_trans earlier.isLt index.isLt⟩) :=
  Intuit.Formula.program_node layout.formula.nodes prepared.formulaValid index

def phase (layout : symbolic.check.Layout) : Minerva.Intuit.SymbolicForcing.Phase :=
  ⟨layout.phase.lo.val, layout.phase.hi.val⟩

def cutoff (layout : symbolic.check.Layout) (candidate : symbolic.SymbolicCandidate)
    (node mask residue : Nat) : symbolic.SymbolicCutoff :=
  candidate.cutoffs.val.getD ((node * layout.masks.val + mask) * layout.delta.val + residue) .Infinity

def neutral {layout : symbolic.check.Layout} {candidate : symbolic.SymbolicCandidate}
    (prepared : Prepared layout) (_tables : Tables layout candidate) :
    NeutralCertificate (menu prepared) (menu_nonempty prepared) where
  value residue := (candidate.minima.val.getD residue.val (0#usize)).val
  parent residue :=
    match candidate.parents.val.getD residue.val none with
    | none => none
    | some selected =>
      if bounds : selected.previous.val < layout.delta.val ∧
          selected.demand.val < layout.demands.val.length then
        some (⟨selected.previous.val, by rw [← delta_eq prepared]; exact bounds.1⟩,
          demandAt prepared ⟨selected.demand.val, bounds.2⟩)
      else none

theorem neutral_valid {layout : symbolic.check.Layout} {candidate : symbolic.SymbolicCandidate}
    (prepared : Prepared layout) (tables : Tables layout candidate)
    (zero : (candidate.minima.val.getD 0 (0#usize)).val = 0)
    (root : candidate.parents.val.getD 0 none = none)
    (congruent : ∀ r : Nat, r < layout.delta.val →
      (candidate.minima.val.getD r (0#usize)).val % layout.delta.val = r)
    (parents : ∀ r : Nat, r < layout.delta.val → r ≠ 0 →
      ∃ selected : symbolic.SymbolicParent,
        candidate.parents.val.getD r none = some selected ∧
        selected.previous.val < layout.delta.val ∧
        selected.demand.val < layout.demands.val.length ∧
        (selected.previous.val +
          (layout.demands.val.getD selected.demand.val (0#usize)).val / layout.modulus.val) %
            layout.delta.val = r ∧
        (candidate.minima.val.getD r (0#usize)).val =
          (candidate.minima.val.getD selected.previous.val (0#usize)).val +
            (layout.demands.val.getD selected.demand.val (0#usize)).val / layout.modulus.val)
    (edges : ∀ r d : Nat, r < layout.delta.val → d < layout.demands.val.length →
      (candidate.minima.val.getD ((r +
        (layout.demands.val.getD d (0#usize)).val / layout.modulus.val) % layout.delta.val)
          (0#usize)).val ≤ (candidate.minima.val.getD r (0#usize)).val +
            (layout.demands.val.getD d (0#usize)).val / layout.modulus.val) :
    (neutral prepared tables).Valid (menu prepared) (menu_nonempty prepared) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [neutral] using zero
  · simp only [neutral, residue_zero, root]
  · intro r
    simpa [neutral, ← delta_eq prepared] using congruent r.val (by
      rw [delta_eq prepared]; exact r.isLt)
  · intro r nonzero
    obtain ⟨selected, atResidue, previousBound, demandBound, congruentParent, valueParent⟩ :=
      parents r.val (by rw [delta_eq prepared]; exact r.isLt) nonzero
    let previous : Residue (menu prepared) (menu_nonempty prepared) :=
      ⟨selected.previous.val, by rw [← delta_eq prepared]; exact previousBound⟩
    let demand := demandAt prepared ⟨selected.demand.val, demandBound⟩
    refine ⟨previous, demand, ?_, ?_, ?_⟩
    · have selectedBounds : selected.previous.val < layout.delta.val ∧
          selected.demand.val < layout.demands.val.length := ⟨previousBound, demandBound⟩
      simp only [neutral, atResidue, dif_pos selectedBounds]
      rfl
    · apply Fin.ext
      simpa only [residue_val, demand, demandAt_normalized, ← delta_eq prepared] using
        congruentParent.symm
    · simpa only [neutral, demand, demandAt_normalized] using valueParent
  · intro r demand
    obtain ⟨index, rfl⟩ := demandAt_surjective prepared demand
    simpa only [neutral, residue_val, demandAt_normalized, ← delta_eq prepared] using
      edges r.val index.val (by rw [delta_eq prepared]; exact r.isLt) index.isLt

def row {layout : symbolic.check.Layout} {candidate : symbolic.SymbolicCandidate}
    (prepared : Prepared layout) (_tables : Tables layout candidate)
    (node : Fin layout.formula.nodes.val.length) :
    Row (menu prepared) (menu_nonempty prepared) (Fin layout.formula.atoms.val) :=
  fun atoms residue => Arithmetic.decodeCutoff
    (cutoff layout candidate node.val (Encoding.encodeMask atoms).val residue.val)

def artifact {layout : symbolic.check.Layout} {candidate : symbolic.SymbolicCandidate}
    (prepared : Prepared layout) (tables : Tables layout candidate) :
    Artifact (cost prepared) (menu prepared) (menu_nonempty prepared) (code prepared) where
  phase := phase layout
  neutral := neutral prepared tables
  rows := row prepared tables

theorem row_decode {layout : symbolic.check.Layout} {candidate : symbolic.SymbolicCandidate}
    (prepared : Prepared layout) (tables : Tables layout candidate)
    (node : Fin layout.formula.nodes.val.length) (mask : Fin (2 ^ layout.formula.atoms.val))
    (residue : Residue (menu prepared) (menu_nonempty prepared)) :
    row prepared tables node (Encoding.decodeMask mask) residue =
      Arithmetic.decodeCutoff (cutoff layout candidate node.val mask.val residue.val) := by
  simp only [row, Encoding.encode_decode]

theorem programEquations_of_nodes {layout : symbolic.check.Layout}
    {candidate : symbolic.SymbolicCandidate} (prepared : Prepared layout)
    (tables : Tables layout candidate)
    (equations : ∀ index : Fin layout.formula.nodes.val.length,
      NodeEquation (cost prepared) (menu prepared) (menu_nonempty prepared) (phase layout)
        (neutral prepared tables)
        (fun earlier : Fin index.val => row prepared tables
          ⟨earlier.val, lt_trans earlier.isLt index.isLt⟩)
        (row prepared tables index)
        (Intuit.Formula.instruction layout.formula.nodes.val[index.val]
          (prepared.formulaValid index))) :
    ProgramEquations (cost prepared) (menu prepared) (menu_nonempty prepared) (phase layout)
      (neutral prepared tables) (code prepared) (row prepared tables) := by
  have prefixEquations : ∀ (stop : Nat) (bound : stop ≤ layout.formula.nodes.val.length),
      ProgramEquations (cost prepared) (menu prepared) (menu_nonempty prepared) (phase layout)
        (neutral prepared tables) (Intuit.Formula.program layout.formula.nodes
          prepared.formulaValid stop bound)
        (fun index => row prepared tables ⟨index.val, lt_of_lt_of_le index.isLt bound⟩) := by
    intro stop
    induction stop with
    | zero => intro bound; trivial
    | succ stop induction =>
      intro bound
      exact ⟨induction (by omega), equations ⟨stop, by omega⟩⟩
  exact prefixEquations layout.formula.nodes.val.length le_rfl

end Minerva.Verification.Intuit.SymbolicForcing.Representation

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Representation.demandValues' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Representation.demandValues

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Representation.Prepared' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Representation.Prepared

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Representation.Tables' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Representation.Tables

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Representation.cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Representation.cost

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Representation.menu' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Representation.menu

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Representation.menu_nonempty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Representation.menu_nonempty

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Representation.modulus_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Representation.modulus_eq

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Representation.minimum_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Representation.minimum_eq

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Representation.delta_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Representation.delta_eq

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Representation.demandAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Representation.demandAt

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Representation.demandAt_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Representation.demandAt_value

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Representation.demandAt_normalized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Representation.demandAt_normalized

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Representation.demandAt_surjective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Representation.demandAt_surjective

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Representation.code' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Representation.code

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Representation.code_node' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Representation.code_node

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Representation.phase' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Representation.phase

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Representation.cutoff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Representation.cutoff

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Representation.neutral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Representation.neutral

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Representation.neutral_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Representation.neutral_valid

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Representation.row' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Representation.row

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Representation.artifact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Representation.artifact

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Representation.row_decode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Representation.row_decode

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Representation.programEquations_of_nodes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Representation.programEquations_of_nodes
