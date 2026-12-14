import Minerva.Verification.Belle.Resolution
import Belle.NamedFormula.Representation

/-! Cache admission through explicit transport of the actual Belle carrier. -/

namespace Minerva.Verification.Belle.NamedFormula

open Aeneas Aeneas.Std Result
open belle_named_formula

def Admitted (source : belle.formula.Formula) : Prop :=
  Issy.ResourceValid (_root_.Belle.NamedFormula.Source.toCanonicalFormula source)

def decoded (source : belle.formula.Formula) : Minerva.Issy.Formula String :=
  Issy.decode (_root_.Belle.NamedFormula.Source.toCanonicalFormula source)

theorem decoded_atom (text : String) (nodes depth : Usize) :
    decoded (.mk (.Atom text) nodes depth) = .atom text := by
  simp only [decoded, _root_.Belle.NamedFormula.Source.toCanonicalFormula, Issy.decode]

theorem decoded_implication (premise consequent : belle.formula.Formula) (nodes depth : Usize) :
    decoded (.mk (.Implication premise consequent) nodes depth) = .imp (decoded premise) (decoded consequent) := by
  simp only [decoded, _root_.Belle.NamedFormula.Source.toCanonicalFormula, Issy.decode]

theorem admitted_measures (source : belle.formula.Formula) (valid : Admitted source) :
    source.nodes.val = Issy.treeNodes (decoded source) ∧
      source.depth.val = Issy.treeDepth (decoded source) := by
  simpa only [decoded, _root_.Belle.NamedFormula.Source.nodesTransport,
    _root_.Belle.NamedFormula.Source.depthTransport] using valid.measures

theorem admitted_bounds (source : belle.formula.Formula) (valid : Admitted source) :
    source.nodes.val ≤ 255 ∧ source.depth.val ≤ 32 := by
  simpa only [_root_.Belle.NamedFormula.Source.nodesTransport,
    _root_.Belle.NamedFormula.Source.depthTransport] using valid.bounds

theorem admitted_nodes_positive (source : belle.formula.Formula) (valid : Admitted source) :
    0 < source.nodes.val := by
  rw [(admitted_measures source valid).1]
  cases decoded source <;> simp [Issy.treeNodes]

theorem admitted_atom_nodes (text : String) (nodes depth : Usize)
    (valid : Admitted (.mk (.Atom text) nodes depth)) : nodes = 1#usize := by
  simp only [Admitted, _root_.Belle.NamedFormula.Source.toCanonicalFormula] at valid
  cases valid
  rfl

theorem admitted_implication (premise consequent : belle.formula.Formula) (nodes depth : Usize)
    (valid : Admitted (.mk (.Implication premise consequent) nodes depth)) :
    Admitted premise ∧ Admitted consequent ∧ nodes.val = 1 + premise.nodes.val + consequent.nodes.val := by
  simp only [Admitted, _root_.Belle.NamedFormula.Source.toCanonicalFormula] at valid
  cases valid with
  | implication left right count =>
      exact ⟨left, right, by simpa only [_root_.Belle.NamedFormula.Source.nodesTransport] using count⟩

end Minerva.Verification.Belle.NamedFormula

/-- info: 'Minerva.Verification.Belle.NamedFormula.admitted_measures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.admitted_measures
/-- info: 'Minerva.Verification.Belle.NamedFormula.admitted_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.admitted_bounds
/-- info: 'Minerva.Verification.Belle.NamedFormula.admitted_nodes_positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.admitted_nodes_positive
/-- info: 'Minerva.Verification.Belle.NamedFormula.admitted_atom_nodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.admitted_atom_nodes
/-- info: 'Minerva.Verification.Belle.NamedFormula.admitted_implication' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.admitted_implication
/-- info: 'Minerva.Verification.Belle.NamedFormula.decoded_atom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.decoded_atom
/-- info: 'Minerva.Verification.Belle.NamedFormula.decoded_implication' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.decoded_implication
