import Intuit.Dense.SaturationTargets

/-! Implication selection uses the same stored positions and bit ordinals as decoding. -/

namespace Intuit.Dense.Saturation

open Aeneas Aeneas.Std Result intuit
open MinervaOrder.Intuitionistic.Finite
open Exclusions

def CoveredReasons {layout : dense.DenseLayout} (basis : Basis layout) (raw : Admission.Exclusions)
    (source : Fin layout.signatures.val) (stop : ℕ) : Prop :=
  ∀ reason, (basis.code.implicationAt reason).position.val < stop →
    (basis.key source).2 reason = false → HasWitness basis raw source reason

theorem reason_at {layout : dense.DenseLayout} (basis : Basis layout)
    (position : Fin layout.subject.query.formula.nodes.val.length) (left right : Std.Usize)
    (node : layout.subject.query.formula.nodes.val.getD position.val .Bottom = .Imp left right) :
    ∃ reason : basis.code.Implications,
      (basis.code.implicationAt reason).position.val = position.val ∧
      left.val = (basis.code.implicationAt reason).antecedent.val ∧
      right.val = (basis.code.implicationAt reason).consequent.val := by
  let valid := (Frontier.Check.subject layout.subject basis.checked).nodes
  let selected : ImplicationPosition layout.subject.query.formula.nodes := ⟨position, by
    rw [List.getD_eq_getElem (hn := position.isLt)] at node
    simp only [node, isImplication]⟩
  obtain ⟨reason, same⟩ := (implication_position_bijective layout.subject.query.formula.nodes valid).2 selected
  have located : (basis.code.implicationAt reason).position.val = position.val :=
    congrArg (fun i => i.val.val) same
  obtain ⟨a, b, raw, antecedent, consequent⟩ :=
    program_operands layout.subject.query.formula.nodes valid _ le_rfl reason
  rw [located, node] at raw
  cases raw
  exact ⟨reason, located, antecedent.symm, consequent.symm⟩

theorem nonimplication {layout : dense.DenseLayout} (basis : Basis layout)
    (position : Fin layout.subject.query.formula.nodes.val.length)
    (node : isImplication (layout.subject.query.formula.nodes.val.getD position.val .Bottom) = false) :
    ∀ reason : basis.code.Implications, (basis.code.implicationAt reason).position.val ≠ position.val := by
  intro reason same
  obtain ⟨left, right, raw, _, _⟩ := program_operands layout.subject.query.formula.nodes
    (Frontier.Check.subject layout.subject basis.checked).nodes _ le_rfl reason
  rw [same] at raw
  rw [raw] at node
  cases node

theorem reason_bit {layout : dense.DenseLayout} (basis : Basis layout) (source coordinate : Std.Usize)
    (inside : source.val < layout.signatures.val) (reason : basis.code.Implications)
    (offset : coordinate.val = layout.subject.query.formula.atoms.val +
      (layout.subject.query.formula.nodes.val.take (basis.code.implicationAt reason).position.val).countP isImplication) :
    dense.access.bit source coordinate = ok ((basis.key ⟨source.val, inside⟩).2 reason) := by
  have width := Access.signature_width_bound basis.sized
  have count := Decode.prefix_count layout.subject.query.formula.nodes.val
    (basis.code.implicationAt reason).position.val
  unfold signatureBits implications at width
  rw [Access.bit source coordinate (by omega)]
  congr 1
  rw [offset]
  exact (Ordinal.signature_implication_scan layout.subject basis.checked (basis.index ⟨source.val, inside⟩) reason).symm

theorem covered_next {layout : dense.DenseLayout} (basis : Basis layout) (raw : Admission.Exclusions)
    (source : Fin layout.signatures.val) (position : ℕ)
    (earlier : CoveredReasons basis raw source position)
    (current : ∀ reason, (basis.code.implicationAt reason).position.val = position →
      (basis.key source).2 reason = false → HasWitness basis raw source reason) :
    CoveredReasons basis raw source (position + 1) := by
  intro reason before missing
  by_cases prior : (basis.code.implicationAt reason).position.val < position
  · exact earlier reason prior missing
  · exact current reason (by omega) missing

end Intuit.Dense.Saturation

/-- info: 'Intuit.Dense.Saturation.reason_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Saturation.reason_at

/-- info: 'Intuit.Dense.Saturation.nonimplication' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Saturation.nonimplication

/-- info: 'Intuit.Dense.Saturation.reason_bit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Saturation.reason_bit

/-- info: 'Intuit.Dense.Saturation.covered_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Saturation.covered_next
