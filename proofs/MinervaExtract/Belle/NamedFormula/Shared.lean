-- Generated captured-to-canonical Intuit kernel equality obligations.
import Intuit.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
noncomputable section
namespace Belle.NamedFormula.Shared

def captured_0
  (node : Std.Usize) (operand : Std.Usize) :
  Result (core.result.Result Unit intuit.error.Error)
  := do
  if operand >= node
  then
    ok (core.result.Result.Err (intuit.error.Error.Rejected
      (intuit.error.Rejection.Operand node operand)))
  else ok (core.result.Result.Ok ())

theorem agreement_0 : captured_0 = _root_.intuit.formula.Formula.operand := by rfl

/-- info: 'Belle.NamedFormula.Shared.agreement_0' does not depend on any axioms -/
#guard_msgs in
#print axioms Belle.NamedFormula.Shared.agreement_0

def captured_1
  (atoms : Std.Usize) (entry : intuit.formula.Node) (node : Std.Usize) :
  Result (core.result.Result Unit intuit.error.Error)
  := do
  match entry with
  | intuit.formula.Node.Atom atom =>
    if atom >= atoms
    then
      ok (core.result.Result.Err (intuit.error.Error.Rejected
        (intuit.error.Rejection.Atom node atom)))
    else ok (core.result.Result.Ok ())
  | intuit.formula.Node.Bottom => ok (core.result.Result.Ok ())
  | intuit.formula.Node.Top => ok (core.result.Result.Ok ())
  | intuit.formula.Node.And left right =>
    let r ← intuit.formula.Formula.operand node left
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let r1 ← intuit.formula.Formula.operand node right
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        ok (core.result.Result.Ok ())
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame intuit.error.Error) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame intuit.error.Error) residual
  | intuit.formula.Node.Or left right =>
    let r ← intuit.formula.Formula.operand node left
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let r1 ← intuit.formula.Formula.operand node right
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        ok (core.result.Result.Ok ())
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame intuit.error.Error) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame intuit.error.Error) residual
  | intuit.formula.Node.Imp left right =>
    let r ← intuit.formula.Formula.operand node left
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let r1 ← intuit.formula.Formula.operand node right
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        ok (core.result.Result.Ok ())
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame intuit.error.Error) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame intuit.error.Error) residual

theorem agreement_1 : captured_1 = _root_.intuit.formula.Formula.check_node := by rfl

/-- info: 'Belle.NamedFormula.Shared.agreement_1' does not depend on any axioms -/
#guard_msgs in
#print axioms Belle.NamedFormula.Shared.agreement_1

def captured_2
  (self : intuit.error.Budget) :
  Result (core.result.Result intuit.error.Budget intuit.error.Refusal)
  := do
  if self.remaining = 0#usize
  then
    ok (core.result.Result.Err (intuit.error.Refusal.Budget
      intuit.error.LimitKind.Work))
  else
    let i ← self.remaining - 1#usize
    ok (core.result.Result.Ok { remaining := i })

theorem agreement_2 : captured_2 = _root_.intuit.error.Budget.spend := by rfl

/-- info: 'Belle.NamedFormula.Shared.agreement_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Belle.NamedFormula.Shared.agreement_2

def captured_3
  (refusal : intuit.error.Refusal) : Result intuit.error.Error := do
  ok (intuit.error.Error.Refused refusal)

theorem agreement_3 : captured_3 = _root_.intuit.error.Error.Insts.CoreConvertFromRefusal.from := by rfl

/-- info: 'Belle.NamedFormula.Shared.agreement_3' does not depend on any axioms -/
#guard_msgs in
#print axioms Belle.NamedFormula.Shared.agreement_3

def captured_4 : core.convert.From
  intuit.error.Error intuit.error.Refusal := {
  «from» := intuit.error.Error.Insts.CoreConvertFromRefusal.from
}

theorem agreement_4 : captured_4 = _root_.intuit.error.Error.Insts.CoreConvertFromRefusal := by rfl

/-- info: 'Belle.NamedFormula.Shared.agreement_4' does not depend on any axioms -/
#guard_msgs in
#print axioms Belle.NamedFormula.Shared.agreement_4

def captured_5
  (atoms : Std.Usize) (nodes : Slice intuit.formula.Node)
  (budget : intuit.error.Budget) (node : Std.Usize) :
  Result (ControlFlow (intuit.error.Budget × Std.Usize) (core.result.Result
    Unit intuit.error.Error))
  := do
  let i := Slice.len nodes
  if node < i
  then
    let r ← intuit.error.Budget.spend budget
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let n ← Slice.index_usize nodes node
      let r1 ← intuit.formula.Formula.check_node atoms n node
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let node1 ← node + 1#usize
        ok (cont (val, node1))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame intuit.error.Error) residual
        ok (done r2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit intuit.error.Error.Insts.CoreConvertFromRefusal residual
      ok (done r1)
  else ok (done (core.result.Result.Ok ()))

theorem agreement_5 : captured_5 = _root_.intuit.formula.Formula.check_loop.body := by rfl

/-- info: 'Belle.NamedFormula.Shared.agreement_5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Belle.NamedFormula.Shared.agreement_5

def captured_6
  (atoms : Std.Usize) (nodes : Slice intuit.formula.Node)
  (budget : intuit.error.Budget) (node : Std.Usize) :
  Result (core.result.Result Unit intuit.error.Error)
  := do
  loop
    (fun (budget1, node1) => intuit.formula.Formula.check_loop.body atoms nodes
      budget1 node1)
    (budget, node)

theorem agreement_6 : captured_6 = _root_.intuit.formula.Formula.check_loop := by rfl

/-- info: 'Belle.NamedFormula.Shared.agreement_6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Belle.NamedFormula.Shared.agreement_6

def captured_7
  (atoms : Std.Usize) (nodes : Slice intuit.formula.Node)
  (budget : intuit.error.Budget) :
  Result (core.result.Result Unit intuit.error.Error)
  := do
  intuit.formula.Formula.check_loop atoms nodes budget 0#usize

theorem agreement_7 : captured_7 = _root_.intuit.formula.Formula.check := by rfl

/-- info: 'Belle.NamedFormula.Shared.agreement_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Belle.NamedFormula.Shared.agreement_7

def captured_8
  (actual : Std.Usize) (maximum : Std.Usize)
  (resource : intuit.error.LimitKind) :
  Result (core.result.Result Unit intuit.error.Refusal)
  := do
  if actual > maximum
  then ok (core.result.Result.Err (intuit.error.Refusal.Budget resource))
  else ok (core.result.Result.Ok ())

theorem agreement_8 : captured_8 = _root_.intuit.error.bound := by rfl

/-- info: 'Belle.NamedFormula.Shared.agreement_8' does not depend on any axioms -/
#guard_msgs in
#print axioms Belle.NamedFormula.Shared.agreement_8

def captured_9
  (atoms : Std.Usize) (nodes : Slice intuit.formula.Node)
  (limits : intuit.error.Limits) :
  Result (core.result.Result intuit.formula.Formula intuit.error.Error)
  := do
  let r ← intuit.error.bound atoms limits.atoms intuit.error.LimitKind.Atoms
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i := Slice.len nodes
    let r1 ← intuit.error.bound i limits.nodes intuit.error.LimitKind.Nodes
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let b ← core.slice.Slice.is_empty nodes
      if b
      then
        ok (core.result.Result.Err (intuit.error.Error.Rejected
          intuit.error.Rejection.EmptyFormula))
      else
        let r2 ←
          intuit.formula.Formula.check atoms nodes { remaining := limits.work }
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          ok (core.result.Result.Ok { atoms, nodes })
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            intuit.formula.Formula (core.convert.FromSame intuit.error.Error)
            residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        intuit.formula.Formula intuit.error.Error.Insts.CoreConvertFromRefusal
        residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      intuit.formula.Formula intuit.error.Error.Insts.CoreConvertFromRefusal
      residual

theorem agreement_9 : captured_9 = _root_.intuit.formula.Formula.new := by rfl

/-- info: 'Belle.NamedFormula.Shared.agreement_9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Belle.NamedFormula.Shared.agreement_9

end Belle.NamedFormula.Shared
