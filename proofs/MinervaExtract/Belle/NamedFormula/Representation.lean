-- Generated after checking production Belle and Issy source-item representations.
import Belle.NamedFormula.Funs
import Issy.Funs
open Aeneas Aeneas.Std Result

namespace Belle.NamedFormula.Source

/- These are representation maps between different Rust crate contexts. The
   actual Belle carriers remain the generated inputs of the production root. -/

def toCanonicalFormula : belle_named_formula.belle.formula.Formula → issy_core.formula.Formula
  | .mk (.Atom atom) nodes depth => .mk (.Atom atom) nodes depth
  | .mk (.Implication premise consequent) nodes depth =>
      .mk (.Implication (toCanonicalFormula premise) (toCanonicalFormula consequent)) nodes depth
termination_by value => sizeOf value

def fromCanonicalFormula : issy_core.formula.Formula → belle_named_formula.belle.formula.Formula
  | .mk (.Atom atom) nodes depth => .mk (.Atom atom) nodes depth
  | .mk (.Implication premise consequent) nodes depth =>
      .mk (.Implication (fromCanonicalFormula premise) (fromCanonicalFormula consequent)) nodes depth
termination_by value => sizeOf value

def toCanonicalNode : belle_named_formula.belle.formula.Node → issy_core.formula.Node
  | .Atom atom => .Atom atom
  | .Implication premise consequent =>
      .Implication (toCanonicalFormula premise) (toCanonicalFormula consequent)

def fromCanonicalNode : issy_core.formula.Node → belle_named_formula.belle.formula.Node
  | .Atom atom => .Atom atom
  | .Implication premise consequent =>
      .Implication (fromCanonicalFormula premise) (fromCanonicalFormula consequent)

theorem actualFormulaRoundtrip (value : belle_named_formula.belle.formula.Formula) :
    fromCanonicalFormula (toCanonicalFormula value) = value := by
  match value with
  | .mk (.Atom _) _ _ => simp only [toCanonicalFormula, fromCanonicalFormula]
  | .mk (.Implication premise consequent) _ _ =>
      simp only [toCanonicalFormula, fromCanonicalFormula,
        actualFormulaRoundtrip premise, actualFormulaRoundtrip consequent]
termination_by sizeOf value

theorem canonicalFormulaRoundtrip (value : issy_core.formula.Formula) :
    toCanonicalFormula (fromCanonicalFormula value) = value := by
  match value with
  | .mk (.Atom _) _ _ => simp only [toCanonicalFormula, fromCanonicalFormula]
  | .mk (.Implication premise consequent) _ _ =>
      simp only [toCanonicalFormula, fromCanonicalFormula,
        canonicalFormulaRoundtrip premise, canonicalFormulaRoundtrip consequent]
termination_by sizeOf value

theorem actualNodeRoundtrip (value : belle_named_formula.belle.formula.Node) :
    fromCanonicalNode (toCanonicalNode value) = value := by
  cases value <;> simp only [toCanonicalNode, fromCanonicalNode, actualFormulaRoundtrip]

theorem canonicalNodeRoundtrip (value : issy_core.formula.Node) :
    toCanonicalNode (fromCanonicalNode value) = value := by
  cases value <;> simp only [toCanonicalNode, fromCanonicalNode, canonicalFormulaRoundtrip]

theorem nodeTransport (value : belle_named_formula.belle.formula.Formula) :
    (toCanonicalFormula value).node = toCanonicalNode value.node := by
  match value with
  | .mk (.Atom _) _ _ => simp only [toCanonicalFormula, toCanonicalNode]; rfl
  | .mk (.Implication _ _) _ _ => simp only [toCanonicalFormula, toCanonicalNode]; rfl

theorem nodesTransport (value : belle_named_formula.belle.formula.Formula) :
    (toCanonicalFormula value).nodes = value.nodes := by
  match value with
  | .mk (.Atom _) _ _ => simp only [toCanonicalFormula]; rfl
  | .mk (.Implication _ _) _ _ => simp only [toCanonicalFormula]; rfl

theorem depthTransport (value : belle_named_formula.belle.formula.Formula) :
    (toCanonicalFormula value).depth = value.depth := by
  match value with
  | .mk (.Atom _) _ _ => simp only [toCanonicalFormula]; rfl
  | .mk (.Implication _ _) _ _ => simp only [toCanonicalFormula]; rfl

def toCanonicalTheorem (value : belle_named_formula.belle.kernel.Theorem) : issy_core.kernel.Theorem :=
  { hypotheses := ⟨value.hypotheses.val.map toCanonicalFormula,
      by simpa only [List.length_map] using value.hypotheses.property⟩
    conclusion := toCanonicalFormula value.conclusion }

def fromCanonicalTheorem (value : issy_core.kernel.Theorem) : belle_named_formula.belle.kernel.Theorem :=
  { hypotheses := ⟨value.hypotheses.val.map fromCanonicalFormula,
      by simpa only [List.length_map] using value.hypotheses.property⟩
    conclusion := fromCanonicalFormula value.conclusion }

theorem actualTheoremRoundtrip (value : belle_named_formula.belle.kernel.Theorem) :
    fromCanonicalTheorem (toCanonicalTheorem value) = value := by
  cases value with
  | mk hypotheses conclusion =>
      cases hypotheses
      simp only [toCanonicalTheorem, fromCanonicalTheorem, List.map_map,
        Function.comp_def, actualFormulaRoundtrip, List.map_id']

theorem canonicalTheoremRoundtrip (value : issy_core.kernel.Theorem) :
    toCanonicalTheorem (fromCanonicalTheorem value) = value := by
  cases value with
  | mk hypotheses conclusion =>
      cases hypotheses
      simp only [toCanonicalTheorem, fromCanonicalTheorem, List.map_map,
        Function.comp_def, canonicalFormulaRoundtrip, List.map_id']

theorem conclusionTransport (value : belle_named_formula.belle.kernel.Theorem) :
    Aeneas.Std.bind (belle_named_formula.belle.kernel.Theorem.impl.conclusion value)
      (fun formula => ok (toCanonicalFormula formula)) =
    issy_core.kernel.Theorem.impl.conclusion (toCanonicalTheorem value) := by
  rfl

theorem hypothesesTransport (value : belle_named_formula.belle.kernel.Theorem) :
    Aeneas.Std.bind (belle_named_formula.belle.kernel.Theorem.impl.hypotheses value)
      (fun hypotheses => ok (⟨hypotheses.val.map toCanonicalFormula,
        by simpa only [List.length_map] using hypotheses.property⟩ : Slice issy_core.formula.Formula)) =
    issy_core.kernel.Theorem.impl.hypotheses (toCanonicalTheorem value) := by
  rfl

def toCanonicalFormulaLimit : belle_named_formula.belle.formula.FormulaLimit → issy_core.formula.FormulaLimit
  | .Nodes => .Nodes
  | .Depth => .Depth

def fromCanonicalFormulaLimit : issy_core.formula.FormulaLimit → belle_named_formula.belle.formula.FormulaLimit
  | .Nodes => .Nodes
  | .Depth => .Depth

def toCanonicalApplicationError : belle_named_formula.belle.formula.ApplicationError → issy_core.formula.ApplicationError
  | .NotImplication => .NotImplication
  | .PremiseMismatch => .PremiseMismatch

def fromCanonicalApplicationError : issy_core.formula.ApplicationError → belle_named_formula.belle.formula.ApplicationError
  | .NotImplication => .NotImplication
  | .PremiseMismatch => .PremiseMismatch

def toCanonicalRuleError : belle_named_formula.belle.kernel.RuleError → issy_core.kernel.RuleError
  | .NotImplication => .NotImplication
  | .PremiseMismatch => .PremiseMismatch
  | .HypothesisLimit => .HypothesisLimit
  | .FormulaLimit limit => .FormulaLimit (toCanonicalFormulaLimit limit)

def fromCanonicalRuleError : issy_core.kernel.RuleError → belle_named_formula.belle.kernel.RuleError
  | .NotImplication => .NotImplication
  | .PremiseMismatch => .PremiseMismatch
  | .HypothesisLimit => .HypothesisLimit
  | .FormulaLimit limit => .FormulaLimit (fromCanonicalFormulaLimit limit)

def toCanonicalFormulaVec (value : alloc.vec.Vec belle_named_formula.belle.formula.Formula) :
    alloc.vec.Vec issy_core.formula.Formula :=
  ⟨value.val.map toCanonicalFormula, by simpa only [List.length_map] using value.property⟩

def fromCanonicalFormulaVec (value : alloc.vec.Vec issy_core.formula.Formula) :
    alloc.vec.Vec belle_named_formula.belle.formula.Formula :=
  ⟨value.val.map fromCanonicalFormula, by simpa only [List.length_map] using value.property⟩

def toCanonicalFormulaSlice (value : Slice belle_named_formula.belle.formula.Formula) :
    Slice issy_core.formula.Formula :=
  ⟨value.val.map toCanonicalFormula, by simpa only [List.length_map] using value.property⟩

def fromCanonicalFormulaSlice (value : Slice issy_core.formula.Formula) :
    Slice belle_named_formula.belle.formula.Formula :=
  ⟨value.val.map fromCanonicalFormula, by simpa only [List.length_map] using value.property⟩

theorem actualFormulaLimitRoundtrip (value : belle_named_formula.belle.formula.FormulaLimit) :
    fromCanonicalFormulaLimit (toCanonicalFormulaLimit value) = value := by
  cases value <;> rfl

theorem canonicalFormulaLimitRoundtrip (value : issy_core.formula.FormulaLimit) :
    toCanonicalFormulaLimit (fromCanonicalFormulaLimit value) = value := by
  cases value <;> rfl

theorem actualApplicationErrorRoundtrip (value : belle_named_formula.belle.formula.ApplicationError) :
    fromCanonicalApplicationError (toCanonicalApplicationError value) = value := by
  cases value <;> rfl

theorem canonicalApplicationErrorRoundtrip (value : issy_core.formula.ApplicationError) :
    toCanonicalApplicationError (fromCanonicalApplicationError value) = value := by
  cases value <;> rfl

theorem actualRuleErrorRoundtrip (value : belle_named_formula.belle.kernel.RuleError) :
    fromCanonicalRuleError (toCanonicalRuleError value) = value := by
  cases value with
  | NotImplication => rfl
  | PremiseMismatch => rfl
  | HypothesisLimit => rfl
  | FormulaLimit limit => cases limit <;> rfl

theorem canonicalRuleErrorRoundtrip (value : issy_core.kernel.RuleError) :
    toCanonicalRuleError (fromCanonicalRuleError value) = value := by
  cases value with
  | NotImplication => rfl
  | PremiseMismatch => rfl
  | HypothesisLimit => rfl
  | FormulaLimit limit => cases limit <;> rfl

theorem actualFormulaVecRoundtrip (value : alloc.vec.Vec belle_named_formula.belle.formula.Formula) :
    fromCanonicalFormulaVec (toCanonicalFormulaVec value) = value := by
  cases value
  simp only [toCanonicalFormulaVec, fromCanonicalFormulaVec, List.map_map,
    Function.comp_def, actualFormulaRoundtrip, List.map_id']

theorem canonicalFormulaVecRoundtrip (value : alloc.vec.Vec issy_core.formula.Formula) :
    toCanonicalFormulaVec (fromCanonicalFormulaVec value) = value := by
  cases value
  simp only [toCanonicalFormulaVec, fromCanonicalFormulaVec, List.map_map,
    Function.comp_def, canonicalFormulaRoundtrip, List.map_id']

theorem actualFormulaSliceRoundtrip (value : Slice belle_named_formula.belle.formula.Formula) :
    fromCanonicalFormulaSlice (toCanonicalFormulaSlice value) = value := by
  cases value
  simp only [toCanonicalFormulaSlice, fromCanonicalFormulaSlice, List.map_map,
    Function.comp_def, actualFormulaRoundtrip, List.map_id']

theorem canonicalFormulaSliceRoundtrip (value : Slice issy_core.formula.Formula) :
    toCanonicalFormulaSlice (fromCanonicalFormulaSlice value) = value := by
  cases value
  simp only [toCanonicalFormulaSlice, fromCanonicalFormulaSlice, List.map_map,
    Function.comp_def, canonicalFormulaRoundtrip, List.map_id']

end Belle.NamedFormula.Source

/-- info: 'Belle.NamedFormula.Source.actualFormulaRoundtrip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Belle.NamedFormula.Source.actualFormulaRoundtrip


/-- info: 'Belle.NamedFormula.Source.canonicalFormulaRoundtrip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Belle.NamedFormula.Source.canonicalFormulaRoundtrip


/-- info: 'Belle.NamedFormula.Source.actualNodeRoundtrip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Belle.NamedFormula.Source.actualNodeRoundtrip


/-- info: 'Belle.NamedFormula.Source.canonicalNodeRoundtrip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Belle.NamedFormula.Source.canonicalNodeRoundtrip


/-- info: 'Belle.NamedFormula.Source.nodeTransport' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Belle.NamedFormula.Source.nodeTransport


/-- info: 'Belle.NamedFormula.Source.nodesTransport' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Belle.NamedFormula.Source.nodesTransport


/-- info: 'Belle.NamedFormula.Source.depthTransport' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Belle.NamedFormula.Source.depthTransport


/-- info: 'Belle.NamedFormula.Source.actualTheoremRoundtrip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Belle.NamedFormula.Source.actualTheoremRoundtrip


/-- info: 'Belle.NamedFormula.Source.canonicalTheoremRoundtrip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Belle.NamedFormula.Source.canonicalTheoremRoundtrip


/-- info: 'Belle.NamedFormula.Source.conclusionTransport' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Belle.NamedFormula.Source.conclusionTransport


/-- info: 'Belle.NamedFormula.Source.hypothesesTransport' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Belle.NamedFormula.Source.hypothesesTransport


/-- info: 'Belle.NamedFormula.Source.actualFormulaVecRoundtrip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Belle.NamedFormula.Source.actualFormulaVecRoundtrip


/-- info: 'Belle.NamedFormula.Source.canonicalFormulaVecRoundtrip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Belle.NamedFormula.Source.canonicalFormulaVecRoundtrip


/-- info: 'Belle.NamedFormula.Source.actualFormulaSliceRoundtrip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Belle.NamedFormula.Source.actualFormulaSliceRoundtrip


/-- info: 'Belle.NamedFormula.Source.canonicalFormulaSliceRoundtrip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Belle.NamedFormula.Source.canonicalFormulaSliceRoundtrip


/-- info: 'Belle.NamedFormula.Source.actualFormulaLimitRoundtrip' does not depend on any axioms -/
#guard_msgs in
#print axioms Belle.NamedFormula.Source.actualFormulaLimitRoundtrip


/-- info: 'Belle.NamedFormula.Source.canonicalFormulaLimitRoundtrip' does not depend on any axioms -/
#guard_msgs in
#print axioms Belle.NamedFormula.Source.canonicalFormulaLimitRoundtrip


/-- info: 'Belle.NamedFormula.Source.actualApplicationErrorRoundtrip' does not depend on any axioms -/
#guard_msgs in
#print axioms Belle.NamedFormula.Source.actualApplicationErrorRoundtrip


/-- info: 'Belle.NamedFormula.Source.canonicalApplicationErrorRoundtrip' does not depend on any axioms -/
#guard_msgs in
#print axioms Belle.NamedFormula.Source.canonicalApplicationErrorRoundtrip


/-- info: 'Belle.NamedFormula.Source.actualRuleErrorRoundtrip' does not depend on any axioms -/
#guard_msgs in
#print axioms Belle.NamedFormula.Source.actualRuleErrorRoundtrip


/-- info: 'Belle.NamedFormula.Source.canonicalRuleErrorRoundtrip' does not depend on any axioms -/
#guard_msgs in
#print axioms Belle.NamedFormula.Source.canonicalRuleErrorRoundtrip
