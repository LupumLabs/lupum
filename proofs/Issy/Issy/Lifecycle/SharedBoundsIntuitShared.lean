-- Generated shared-callee kernel correspondence; Rust identities checked by issy-bounds.
import Intuit.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

namespace issy_lifecycle.shared_bounds_intuit_capture

def captured_0
  (refusal : intuit.error.Refusal) : Result intuit.error.Error := do
  ok (intuit.error.Error.Refused refusal)

theorem agreement_0 : captured_0 = _root_.intuit.error.Error.Insts.CoreConvertFromRefusal.from := by rfl

/-- info: 'issy_lifecycle.shared_bounds_intuit_capture.agreement_0' does not depend on any axioms -/
#guard_msgs in
#print axioms issy_lifecycle.shared_bounds_intuit_capture.agreement_0

def captured_1 : core.convert.From
  intuit.error.Error intuit.error.Refusal := {
  «from» := intuit.error.Error.Insts.CoreConvertFromRefusal.from
}

theorem agreement_1 : captured_1 = _root_.intuit.error.Error.Insts.CoreConvertFromRefusal := by rfl

/-- info: 'issy_lifecycle.shared_bounds_intuit_capture.agreement_1' does not depend on any axioms -/
#guard_msgs in
#print axioms issy_lifecycle.shared_bounds_intuit_capture.agreement_1

def captured_2
  (rejection : intuit.error.Rejection) : Result intuit.error.Error := do
  ok (intuit.error.Error.Rejected rejection)

theorem agreement_2 : captured_2 = _root_.intuit.error.Error.Insts.CoreConvertFromRejection.from := by rfl

/-- info: 'issy_lifecycle.shared_bounds_intuit_capture.agreement_2' does not depend on any axioms -/
#guard_msgs in
#print axioms issy_lifecycle.shared_bounds_intuit_capture.agreement_2

def captured_3 : core.convert.From
  intuit.error.Error intuit.error.Rejection := {
  «from» := intuit.error.Error.Insts.CoreConvertFromRejection.from
}

theorem agreement_3 : captured_3 = _root_.intuit.error.Error.Insts.CoreConvertFromRejection := by rfl

/-- info: 'issy_lifecycle.shared_bounds_intuit_capture.agreement_3' does not depend on any axioms -/
#guard_msgs in
#print axioms issy_lifecycle.shared_bounds_intuit_capture.agreement_3

def captured_4
  (actual : Std.Usize) (maximum : Std.Usize)
  (resource : intuit.error.LimitKind) :
  Result (core.result.Result Unit intuit.error.Refusal)
  := do
  if actual > maximum
  then ok (core.result.Result.Err (intuit.error.Refusal.Budget resource))
  else ok (core.result.Result.Ok ())

theorem agreement_4 : captured_4 = _root_.intuit.error.bound := by rfl

/-- info: 'issy_lifecycle.shared_bounds_intuit_capture.agreement_4' does not depend on any axioms -/
#guard_msgs in
#print axioms issy_lifecycle.shared_bounds_intuit_capture.agreement_4

def captured_5
  (left : Std.Usize) (right : Std.Usize) (maximum : Std.Usize) :
  Result (core.result.Result Std.Usize intuit.error.Refusal)
  := do
  let o ← lift (Usize.checked_mul left right)
  match o with
  | none => ok (core.result.Result.Err intuit.error.Refusal.Overflow)
  | some cells =>
    let r ← intuit.error.bound cells maximum intuit.error.LimitKind.Cells
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (core.result.Result.Ok cells)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Std.Usize (core.convert.FromSame intuit.error.Refusal) residual

theorem agreement_5 : captured_5 = _root_.intuit.error.product := by rfl

/-- info: 'issy_lifecycle.shared_bounds_intuit_capture.agreement_5' depends on axioms: [propext] -/
#guard_msgs in
#print axioms issy_lifecycle.shared_bounds_intuit_capture.agreement_5

def captured_6
  (matrix : intuit.error.Matrix) (expected : Std.Usize) (actual : Std.Usize) :
  Result (core.result.Result Unit intuit.error.Rejection)
  := do
  if actual != expected
  then
    ok (core.result.Result.Err (intuit.error.Rejection.Shape matrix expected
      actual))
  else ok (core.result.Result.Ok ())

theorem agreement_6 : captured_6 = _root_.intuit.error.shape := by rfl

/-- info: 'issy_lifecycle.shared_bounds_intuit_capture.agreement_6' does not depend on any axioms -/
#guard_msgs in
#print axioms issy_lifecycle.shared_bounds_intuit_capture.agreement_6

def captured_7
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

theorem agreement_7 : captured_7 = _root_.intuit.error.Budget.spend := by rfl

/-- info: 'issy_lifecycle.shared_bounds_intuit_capture.agreement_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms issy_lifecycle.shared_bounds_intuit_capture.agreement_7

def captured_8
  (self : intuit.frame.Frame) (source : Std.Usize) (target : Std.Usize) :
  Result Bool
  := do
  let i ← source * self.worlds
  let i1 ← i + target
  Slice.index_usize self.access i1

theorem agreement_8 : captured_8 = _root_.intuit.frame.Frame.relates := by rfl

/-- info: 'issy_lifecycle.shared_bounds_intuit_capture.agreement_8' depends on axioms: [propext] -/
#guard_msgs in
#print axioms issy_lifecycle.shared_bounds_intuit_capture.agreement_8

def captured_9
  (worlds : Std.Usize) (s : Slice Bool) (table : Slice Bool)
  (world : Std.Usize) (left : Std.Usize) (right : Std.Usize)
  (budget : intuit.error.Budget) (forced : Bool) (future : Std.Usize) :
  Result (ControlFlow (intuit.error.Budget × Bool × Std.Usize)
    (core.result.Result (Bool × intuit.error.Budget) intuit.error.Refusal))
  := do
  if future < worlds
  then
    let r ← intuit.error.Budget.spend budget
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let b ← intuit.frame.Frame.relates { worlds, access := s } world future
      let forced1 ←
        if b
        then
          do
          let i ← left * worlds
          let i1 ← i + future
          let b1 ← Slice.index_usize table i1
          if b1
          then
            let i2 ← right * worlds
            let i3 ← i2 + future
            let b2 ← Slice.index_usize table i3
            if b2
            then ok forced
            else ok false
          else ok forced
        else ok forced
      let future1 ← future + 1#usize
      ok (cont (val, forced1, future1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Bool × intuit.error.Budget) (core.convert.FromSame
          intuit.error.Refusal) residual
      ok (done r1)
  else ok (done (core.result.Result.Ok (forced, budget)))

theorem agreement_9 : captured_9 = _root_.intuit.evaluate.implication_loop.body := by rfl

/-- info: 'issy_lifecycle.shared_bounds_intuit_capture.agreement_9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms issy_lifecycle.shared_bounds_intuit_capture.agreement_9

def captured_10
  (worlds : Std.Usize) (s : Slice Bool) (table : Slice Bool)
  (world : Std.Usize) (left : Std.Usize) (right : Std.Usize)
  (budget : intuit.error.Budget) (forced : Bool) (future : Std.Usize) :
  Result (core.result.Result (Bool × intuit.error.Budget) intuit.error.Refusal)
  := do
  loop
    (fun (budget1, forced1, future1) => intuit.evaluate.implication_loop.body
      worlds s table world left right budget1 forced1 future1)
    (budget, forced, future)

theorem agreement_10 : captured_10 = _root_.intuit.evaluate.implication_loop := by rfl

/-- info: 'issy_lifecycle.shared_bounds_intuit_capture.agreement_10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms issy_lifecycle.shared_bounds_intuit_capture.agreement_10

def captured_11
  (model : intuit.model.Model) (table : Slice Bool) (world : Std.Usize)
  (left : Std.Usize) (right : Std.Usize) (budget : intuit.error.Budget) :
  Result (core.result.Result (Bool × intuit.error.Budget) intuit.error.Refusal)
  := do
  intuit.evaluate.implication_loop model.frame.worlds model.frame.access table
    world left right budget true 0#usize

theorem agreement_11 : captured_11 = _root_.intuit.evaluate.implication := by rfl

/-- info: 'issy_lifecycle.shared_bounds_intuit_capture.agreement_11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms issy_lifecycle.shared_bounds_intuit_capture.agreement_11

def captured_12
  (self : intuit.model.Model) (world : Std.Usize) (atom : Std.Usize) :
  Result Bool
  := do
  let i ← world * self.atoms
  let i1 ← i + atom
  Slice.index_usize self.values i1

theorem agreement_12 : captured_12 = _root_.intuit.model.Model.value := by rfl

/-- info: 'issy_lifecycle.shared_bounds_intuit_capture.agreement_12' depends on axioms: [propext] -/
#guard_msgs in
#print axioms issy_lifecycle.shared_bounds_intuit_capture.agreement_12

def captured_13
  (worlds : Std.Usize) (s : Slice Bool) (i : Std.Usize) (s1 : Slice Bool)
  (position : Std.Usize) (node : intuit.formula.Node) (table : Slice Bool)
  (budget : intuit.error.Budget) (world : Std.Usize) :
  Result (ControlFlow (intuit.formula.Node × (Slice Bool) × intuit.error.Budget
    × Std.Usize) ((core.result.Result intuit.error.Budget intuit.error.Refusal)
    × (Slice Bool)))
  := do
  if world < worlds
  then
    let r ← intuit.error.Budget.spend budget
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      match node with
      | intuit.formula.Node.Atom atom =>
        let forced ←
          intuit.model.Model.value
            { frame := { worlds, access := s }, atoms := i, values := s1 }
            world atom
        let i1 ← position * worlds
        let i2 ← i1 + world
        let s2 ← Slice.update table i2 forced
        let world1 ← world + 1#usize
        ok (cont (node, s2, val, world1))
      | intuit.formula.Node.Bottom =>
        let i1 ← position * worlds
        let i2 ← i1 + world
        let s2 ← Slice.update table i2 false
        let world1 ← world + 1#usize
        ok (cont (intuit.formula.Node.Bottom, s2, val, world1))
      | intuit.formula.Node.Top =>
        let i1 ← position * worlds
        let i2 ← i1 + world
        let s2 ← Slice.update table i2 true
        let world1 ← world + 1#usize
        ok (cont (intuit.formula.Node.Top, s2, val, world1))
      | intuit.formula.Node.And left right =>
        let i1 ← left * worlds
        let i2 ← i1 + world
        let b ← Slice.index_usize table i2
        let forced ←
          if b
          then
            do
            let i3 ← right * worlds
            let i4 ← i3 + world
            Slice.index_usize table i4
          else ok false
        let i3 ← position * worlds
        let i4 ← i3 + world
        let s2 ← Slice.update table i4 forced
        let world1 ← world + 1#usize
        ok (cont (node, s2, val, world1))
      | intuit.formula.Node.Or left right =>
        let i1 ← left * worlds
        let i2 ← i1 + world
        let b ← Slice.index_usize table i2
        let forced ←
          if b
          then ok true
          else
            do
            let i3 ← right * worlds
            let i4 ← i3 + world
            Slice.index_usize table i4
        let i3 ← position * worlds
        let i4 ← i3 + world
        let s2 ← Slice.update table i4 forced
        let world1 ← world + 1#usize
        ok (cont (node, s2, val, world1))
      | intuit.formula.Node.Imp left right =>
        let r1 ←
          intuit.evaluate.implication
            { frame := { worlds, access := s }, atoms := i, values := s1 }
            table world left right val
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let (forced, remaining) := val1
          let i1 ← position * worlds
          let i2 ← i1 + world
          let s2 ← Slice.update table i2 forced
          let world1 ← world + 1#usize
          ok (cont (node, s2, remaining, world1))
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              intuit.error.Budget (core.convert.FromSame intuit.error.Refusal)
              residual
          ok (done (r2, table))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          intuit.error.Budget (core.convert.FromSame intuit.error.Refusal)
          residual
      ok (done (r1, table))
  else ok (done (core.result.Result.Ok budget, table))

theorem agreement_13 : captured_13 = _root_.intuit.evaluate.row_loop.body := by rfl

/-- info: 'issy_lifecycle.shared_bounds_intuit_capture.agreement_13' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms issy_lifecycle.shared_bounds_intuit_capture.agreement_13

def captured_14
  (worlds : Std.Usize) (s : Slice Bool) (i : Std.Usize) (s1 : Slice Bool)
  (node : intuit.formula.Node) (position : Std.Usize) (table : Slice Bool)
  (budget : intuit.error.Budget) (world : Std.Usize) :
  Result ((core.result.Result intuit.error.Budget intuit.error.Refusal) ×
    (Slice Bool))
  := do
  loop
    (fun (node1, table1, budget1, world1) => intuit.evaluate.row_loop.body
      worlds s i s1 position node1 table1 budget1 world1)
    (node, table, budget, world)

theorem agreement_14 : captured_14 = _root_.intuit.evaluate.row_loop := by rfl

/-- info: 'issy_lifecycle.shared_bounds_intuit_capture.agreement_14' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms issy_lifecycle.shared_bounds_intuit_capture.agreement_14

def captured_15
  (model : intuit.model.Model) (node : intuit.formula.Node)
  (position : Std.Usize) (table : Slice Bool) (budget : intuit.error.Budget) :
  Result ((core.result.Result intuit.error.Budget intuit.error.Refusal) ×
    (Slice Bool))
  := do
  intuit.evaluate.row_loop model.frame.worlds model.frame.access model.atoms
    model.values node position table budget 0#usize

theorem agreement_15 : captured_15 = _root_.intuit.evaluate.row := by rfl

/-- info: 'issy_lifecycle.shared_bounds_intuit_capture.agreement_15' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms issy_lifecycle.shared_bounds_intuit_capture.agreement_15

def captured_16
  (worlds : Std.Usize) (s : Slice Bool) (table : Slice Bool) (root : Std.Usize)
  (world : Std.Usize) (budget : intuit.error.Budget)
  (truth : intuit.evaluate.Truth) (future : Std.Usize) :
  Result (ControlFlow (intuit.error.Budget × intuit.evaluate.Truth × Std.Usize)
    (core.result.Result (intuit.evaluate.Truth × intuit.error.Budget)
    intuit.error.Refusal))
  := do
  if future < worlds
  then
    let r ← intuit.error.Budget.spend budget
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let b ← intuit.frame.Frame.relates { worlds, access := s } world future
      let truth1 ←
        if b
        then
          do
          let i ← root * worlds
          let i1 ← i + future
          let b1 ← Slice.index_usize table i1
          if b1
          then ok intuit.evaluate.Truth.Neither
          else ok truth
        else ok truth
      let future1 ← future + 1#usize
      ok (cont (val, truth1, future1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (intuit.evaluate.Truth × intuit.error.Budget) (core.convert.FromSame
          intuit.error.Refusal) residual
      ok (done r1)
  else ok (done (core.result.Result.Ok (truth, budget)))

theorem agreement_16 : captured_16 = _root_.intuit.evaluate.classify_loop.body := by rfl

/-- info: 'issy_lifecycle.shared_bounds_intuit_capture.agreement_16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms issy_lifecycle.shared_bounds_intuit_capture.agreement_16

def captured_17
  (worlds : Std.Usize) (s : Slice Bool) (table : Slice Bool) (root : Std.Usize)
  (world : Std.Usize) (budget : intuit.error.Budget)
  (truth : intuit.evaluate.Truth) (future : Std.Usize) :
  Result (core.result.Result (intuit.evaluate.Truth × intuit.error.Budget)
    intuit.error.Refusal)
  := do
  loop
    (fun (budget1, truth1, future1) => intuit.evaluate.classify_loop.body
      worlds s table root world budget1 truth1 future1)
    (budget, truth, future)

theorem agreement_17 : captured_17 = _root_.intuit.evaluate.classify_loop := by rfl

/-- info: 'issy_lifecycle.shared_bounds_intuit_capture.agreement_17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms issy_lifecycle.shared_bounds_intuit_capture.agreement_17

def captured_18
  (model : intuit.model.Model) (table : Slice Bool) (root : Std.Usize)
  (world : Std.Usize) (budget : intuit.error.Budget) :
  Result (core.result.Result (intuit.evaluate.Truth × intuit.error.Budget)
    intuit.error.Refusal)
  := do
  let i ← root * model.frame.worlds
  let i1 ← i + world
  let b ← Slice.index_usize table i1
  if b
  then ok (core.result.Result.Ok (intuit.evaluate.Truth.Forced, budget))
  else
    intuit.evaluate.classify_loop model.frame.worlds model.frame.access table
      root world budget intuit.evaluate.Truth.NegationForced 0#usize

theorem agreement_18 : captured_18 = _root_.intuit.evaluate.classify := by rfl

/-- info: 'issy_lifecycle.shared_bounds_intuit_capture.agreement_18' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms issy_lifecycle.shared_bounds_intuit_capture.agreement_18

def captured_19
  (i : Std.Usize) (s : Slice Bool) (i1 : Std.Usize) (s1 : Slice Bool)
  (s2 : Slice intuit.formula.Node) (scratch : Slice Bool)
  (budget : intuit.error.Budget) (node : Std.Usize) :
  Result (ControlFlow ((Slice Bool) × intuit.error.Budget × Std.Usize)
    ((core.result.Result intuit.error.Budget intuit.error.Refusal) × (Slice
    Bool)))
  := do
  let i2 := Slice.len s2
  if node < i2
  then
    let r ← intuit.error.Budget.spend budget
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let n ← Slice.index_usize s2 node
      let (r1, scratch1) ←
        intuit.evaluate.row
          { frame := { worlds := i, access := s }, atoms := i1, values := s1 }
          n node scratch val
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let node1 ← node + 1#usize
        ok (cont (scratch1, val1, node1))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            intuit.error.Budget (core.convert.FromSame intuit.error.Refusal)
            residual
        ok (done (r2, scratch1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          intuit.error.Budget (core.convert.FromSame intuit.error.Refusal)
          residual
      ok (done (r1, scratch))
  else ok (done (core.result.Result.Ok budget, scratch))

theorem agreement_19 : captured_19 = _root_.intuit.evaluate.table_loop.body := by rfl

/-- info: 'issy_lifecycle.shared_bounds_intuit_capture.agreement_19' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms issy_lifecycle.shared_bounds_intuit_capture.agreement_19

def captured_20
  (i : Std.Usize) (s : Slice Bool) (i1 : Std.Usize) (s1 : Slice Bool)
  (s2 : Slice intuit.formula.Node) (scratch : Slice Bool)
  (budget : intuit.error.Budget) (node : Std.Usize) :
  Result ((core.result.Result intuit.error.Budget intuit.error.Refusal) ×
    (Slice Bool))
  := do
  loop
    (fun (scratch1, budget1, node1) => intuit.evaluate.table_loop.body i s i1
      s1 s2 scratch1 budget1 node1)
    (scratch, budget, node)

theorem agreement_20 : captured_20 = _root_.intuit.evaluate.table_loop := by rfl

/-- info: 'issy_lifecycle.shared_bounds_intuit_capture.agreement_20' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms issy_lifecycle.shared_bounds_intuit_capture.agreement_20

def captured_21
  (model : intuit.model.Model) (formula : intuit.formula.Formula)
  (scratch : Slice Bool) (budget : intuit.error.Budget) :
  Result ((core.result.Result intuit.error.Budget intuit.error.Refusal) ×
    (Slice Bool))
  := do
  intuit.evaluate.table_loop model.frame.worlds model.frame.access model.atoms
    model.values formula.nodes scratch budget 0#usize

theorem agreement_21 : captured_21 = _root_.intuit.evaluate.table := by rfl

/-- info: 'issy_lifecycle.shared_bounds_intuit_capture.agreement_21' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms issy_lifecycle.shared_bounds_intuit_capture.agreement_21

def captured_22
  (self : intuit.query.Query) (scratch : Slice Bool)
  (limits : intuit.error.Limits) :
  Result ((core.result.Result intuit.evaluate.Judgement intuit.error.Refusal) ×
    (Slice Bool))
  := do
  let r ←
    intuit.error.bound self.model.frame.worlds limits.worlds
      intuit.error.LimitKind.Worlds
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let r1 ←
      intuit.error.bound self.model.atoms limits.atoms
        intuit.error.LimitKind.Atoms
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let i := Slice.len self.formula.nodes
      let r2 ← intuit.error.bound i limits.nodes intuit.error.LimitKind.Nodes
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let i1 := Slice.len self.model.frame.access
        let r3 ←
          intuit.error.bound i1 limits.cells intuit.error.LimitKind.Cells
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let i2 := Slice.len self.model.values
          let r4 ←
            intuit.error.bound i2 limits.cells intuit.error.LimitKind.Cells
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let r5 ←
              intuit.error.bound self.cells limits.cells
                intuit.error.LimitKind.Cells
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              let i3 := Slice.len scratch
              if i3 < self.cells
              then
                let i4 := Slice.len scratch
                ok (core.result.Result.Err (intuit.error.Refusal.Storage
                  self.cells i4), scratch)
              else
                let (r6, scratch1) ←
                  intuit.evaluate.table self.model self.formula scratch
                    { remaining := limits.work }
                let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r6
                match cf6 with
                | core.ops.control_flow.ControlFlow.Continue val =>
                  let i4 := Slice.len self.formula.nodes
                  let i5 ← i4 - 1#usize
                  let r7 ←
                    intuit.evaluate.classify self.model scratch1 i5 self.world
                      val
                  let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r7
                  match cf7 with
                  | core.ops.control_flow.ControlFlow.Continue val1 =>
                    let (truth, remaining) := val1
                    let i6 ← limits.work - remaining.remaining
                    ok (core.result.Result.Ok
                      { query := self, truth, work := i6 }, scratch1)
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    let r8 ←
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                        intuit.evaluate.Judgement (core.convert.FromSame
                        intuit.error.Refusal) residual
                    ok (r8, scratch1)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r7 ←
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      intuit.evaluate.Judgement (core.convert.FromSame
                      intuit.error.Refusal) residual
                  ok (r7, scratch1)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r6 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  intuit.evaluate.Judgement (core.convert.FromSame
                  intuit.error.Refusal) residual
              ok (r6, scratch)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r5 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                intuit.evaluate.Judgement (core.convert.FromSame
                intuit.error.Refusal) residual
            ok (r5, scratch)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              intuit.evaluate.Judgement (core.convert.FromSame
              intuit.error.Refusal) residual
          ok (r4, scratch)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            intuit.evaluate.Judgement (core.convert.FromSame
            intuit.error.Refusal) residual
        ok (r3, scratch)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          intuit.evaluate.Judgement (core.convert.FromSame
          intuit.error.Refusal) residual
      ok (r2, scratch)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        intuit.evaluate.Judgement (core.convert.FromSame intuit.error.Refusal)
        residual
    ok (r1, scratch)

theorem agreement_22 : captured_22 = _root_.intuit.evaluate.Query.evaluate := by rfl

/-- info: 'issy_lifecycle.shared_bounds_intuit_capture.agreement_22' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms issy_lifecycle.shared_bounds_intuit_capture.agreement_22

def captured_23
  (node : Std.Usize) (operand : Std.Usize) :
  Result (core.result.Result Unit intuit.error.Error)
  := do
  if operand >= node
  then
    ok (core.result.Result.Err (intuit.error.Error.Rejected
      (intuit.error.Rejection.Operand node operand)))
  else ok (core.result.Result.Ok ())

theorem agreement_23 : captured_23 = _root_.intuit.formula.Formula.operand := by rfl

/-- info: 'issy_lifecycle.shared_bounds_intuit_capture.agreement_23' does not depend on any axioms -/
#guard_msgs in
#print axioms issy_lifecycle.shared_bounds_intuit_capture.agreement_23

def captured_24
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

theorem agreement_24 : captured_24 = _root_.intuit.formula.Formula.check_node := by rfl

/-- info: 'issy_lifecycle.shared_bounds_intuit_capture.agreement_24' does not depend on any axioms -/
#guard_msgs in
#print axioms issy_lifecycle.shared_bounds_intuit_capture.agreement_24

def captured_25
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

theorem agreement_25 : captured_25 = _root_.intuit.formula.Formula.check_loop.body := by rfl

/-- info: 'issy_lifecycle.shared_bounds_intuit_capture.agreement_25' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms issy_lifecycle.shared_bounds_intuit_capture.agreement_25

def captured_26
  (atoms : Std.Usize) (nodes : Slice intuit.formula.Node)
  (budget : intuit.error.Budget) (node : Std.Usize) :
  Result (core.result.Result Unit intuit.error.Error)
  := do
  loop
    (fun (budget1, node1) => intuit.formula.Formula.check_loop.body atoms nodes
      budget1 node1)
    (budget, node)

theorem agreement_26 : captured_26 = _root_.intuit.formula.Formula.check_loop := by rfl

/-- info: 'issy_lifecycle.shared_bounds_intuit_capture.agreement_26' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms issy_lifecycle.shared_bounds_intuit_capture.agreement_26

def captured_27
  (atoms : Std.Usize) (nodes : Slice intuit.formula.Node)
  (budget : intuit.error.Budget) :
  Result (core.result.Result Unit intuit.error.Error)
  := do
  intuit.formula.Formula.check_loop atoms nodes budget 0#usize

theorem agreement_27 : captured_27 = _root_.intuit.formula.Formula.check := by rfl

/-- info: 'issy_lifecycle.shared_bounds_intuit_capture.agreement_27' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms issy_lifecycle.shared_bounds_intuit_capture.agreement_27

def captured_28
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

theorem agreement_28 : captured_28 = _root_.intuit.formula.Formula.new := by rfl

/-- info: 'issy_lifecycle.shared_bounds_intuit_capture.agreement_28' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms issy_lifecycle.shared_bounds_intuit_capture.agreement_28

def captured_29
  (i : Std.Usize) (s : Slice Bool) (source : Std.Usize) (via : Std.Usize)
  (budget : intuit.error.Budget) (target : Std.Usize) :
  Result (ControlFlow (intuit.error.Budget × Std.Usize) (core.result.Result
    intuit.error.Budget intuit.error.Error))
  := do
  if target < i
  then
    let r ← intuit.error.Budget.spend budget
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let b ←
        intuit.frame.Frame.relates { worlds := i, access := s } source via
      if b
      then
        let b1 ←
          intuit.frame.Frame.relates { worlds := i, access := s } via target
        if b1
        then
          let b2 ←
            intuit.frame.Frame.relates { worlds := i, access := s } source
              target
          if b2
          then let target1 ← target + 1#usize
               ok (cont (val, target1))
          else
            ok (done (core.result.Result.Err (intuit.error.Error.Rejected
              (intuit.error.Rejection.Transitivity source via target))))
        else let target1 ← target + 1#usize
             ok (cont (val, target1))
      else let target1 ← target + 1#usize
           ok (cont (val, target1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          intuit.error.Budget intuit.error.Error.Insts.CoreConvertFromRefusal
          residual
      ok (done r1)
  else ok (done (core.result.Result.Ok budget))

theorem agreement_29 : captured_29 = _root_.intuit.frame.Frame.check_targets_loop.body := by rfl

/-- info: 'issy_lifecycle.shared_bounds_intuit_capture.agreement_29' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms issy_lifecycle.shared_bounds_intuit_capture.agreement_29

def captured_30
  (i : Std.Usize) (s : Slice Bool) (source : Std.Usize) (via : Std.Usize)
  (budget : intuit.error.Budget) (target : Std.Usize) :
  Result (core.result.Result intuit.error.Budget intuit.error.Error)
  := do
  loop
    (fun (budget1, target1) => intuit.frame.Frame.check_targets_loop.body i s
      source via budget1 target1)
    (budget, target)

theorem agreement_30 : captured_30 = _root_.intuit.frame.Frame.check_targets_loop := by rfl

/-- info: 'issy_lifecycle.shared_bounds_intuit_capture.agreement_30' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms issy_lifecycle.shared_bounds_intuit_capture.agreement_30

def captured_31
  (self : intuit.frame.Frame) (source : Std.Usize) (via : Std.Usize)
  (budget : intuit.error.Budget) :
  Result (core.result.Result intuit.error.Budget intuit.error.Error)
  := do
  intuit.frame.Frame.check_targets_loop self.worlds self.access source via
    budget 0#usize

theorem agreement_31 : captured_31 = _root_.intuit.frame.Frame.check_targets := by rfl

/-- info: 'issy_lifecycle.shared_bounds_intuit_capture.agreement_31' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms issy_lifecycle.shared_bounds_intuit_capture.agreement_31

def captured_32
  (i : Std.Usize) (s : Slice Bool) (source : Std.Usize)
  (budget : intuit.error.Budget) (via : Std.Usize) :
  Result (ControlFlow (intuit.error.Budget × Std.Usize) (core.result.Result
    intuit.error.Budget intuit.error.Error))
  := do
  if via < i
  then
    let r ← intuit.error.Budget.spend budget
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let r1 ←
        intuit.frame.Frame.check_targets { worlds := i, access := s } source
          via val
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let via1 ← via + 1#usize
        ok (cont (val1, via1))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            intuit.error.Budget (core.convert.FromSame intuit.error.Error)
            residual
        ok (done r2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          intuit.error.Budget intuit.error.Error.Insts.CoreConvertFromRefusal
          residual
      ok (done r1)
  else ok (done (core.result.Result.Ok budget))

theorem agreement_32 : captured_32 = _root_.intuit.frame.Frame.check_source_loop.body := by rfl

/-- info: 'issy_lifecycle.shared_bounds_intuit_capture.agreement_32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms issy_lifecycle.shared_bounds_intuit_capture.agreement_32

def captured_33
  (i : Std.Usize) (s : Slice Bool) (source : Std.Usize)
  (budget : intuit.error.Budget) (via : Std.Usize) :
  Result (core.result.Result intuit.error.Budget intuit.error.Error)
  := do
  loop
    (fun (budget1, via1) => intuit.frame.Frame.check_source_loop.body i s
      source budget1 via1)
    (budget, via)

theorem agreement_33 : captured_33 = _root_.intuit.frame.Frame.check_source_loop := by rfl

/-- info: 'issy_lifecycle.shared_bounds_intuit_capture.agreement_33' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms issy_lifecycle.shared_bounds_intuit_capture.agreement_33

def captured_34
  (self : intuit.frame.Frame) (source : Std.Usize)
  (budget : intuit.error.Budget) :
  Result (core.result.Result intuit.error.Budget intuit.error.Error)
  := do
  intuit.frame.Frame.check_source_loop self.worlds self.access source budget
    0#usize

theorem agreement_34 : captured_34 = _root_.intuit.frame.Frame.check_source := by rfl

/-- info: 'issy_lifecycle.shared_bounds_intuit_capture.agreement_34' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms issy_lifecycle.shared_bounds_intuit_capture.agreement_34

def captured_35
  (i : Std.Usize) (s : Slice Bool) (budget : intuit.error.Budget)
  (source : Std.Usize) :
  Result (ControlFlow (intuit.error.Budget × Std.Usize) (core.result.Result
    Unit intuit.error.Error))
  := do
  if source < i
  then
    let r ← intuit.error.Budget.spend budget
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let b ←
        intuit.frame.Frame.relates { worlds := i, access := s } source source
      if b
      then
        let r1 ←
          intuit.frame.Frame.check_source { worlds := i, access := s } source
            val
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let source1 ← source + 1#usize
          ok (cont (val1, source1))
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Unit (core.convert.FromSame intuit.error.Error) residual
          ok (done r2)
      else
        ok (done (core.result.Result.Err (intuit.error.Error.Rejected
          (intuit.error.Rejection.Reflexivity source))))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit intuit.error.Error.Insts.CoreConvertFromRefusal residual
      ok (done r1)
  else ok (done (core.result.Result.Ok ()))

theorem agreement_35 : captured_35 = _root_.intuit.frame.Frame.check_loop.body := by rfl

/-- info: 'issy_lifecycle.shared_bounds_intuit_capture.agreement_35' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms issy_lifecycle.shared_bounds_intuit_capture.agreement_35

def captured_36
  (i : Std.Usize) (s : Slice Bool) (budget : intuit.error.Budget)
  (source : Std.Usize) :
  Result (core.result.Result Unit intuit.error.Error)
  := do
  loop
    (fun (budget1, source1) => intuit.frame.Frame.check_loop.body i s budget1
      source1)
    (budget, source)

theorem agreement_36 : captured_36 = _root_.intuit.frame.Frame.check_loop := by rfl

/-- info: 'issy_lifecycle.shared_bounds_intuit_capture.agreement_36' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms issy_lifecycle.shared_bounds_intuit_capture.agreement_36

def captured_37
  (self : intuit.frame.Frame) (budget : intuit.error.Budget) :
  Result (core.result.Result Unit intuit.error.Error)
  := do
  intuit.frame.Frame.check_loop self.worlds self.access budget 0#usize

theorem agreement_37 : captured_37 = _root_.intuit.frame.Frame.check := by rfl

/-- info: 'issy_lifecycle.shared_bounds_intuit_capture.agreement_37' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms issy_lifecycle.shared_bounds_intuit_capture.agreement_37

def captured_38
  (worlds : Std.Usize) (access : Slice Bool) (limits : intuit.error.Limits) :
  Result (core.result.Result intuit.frame.Frame intuit.error.Error)
  := do
  let r ← intuit.error.bound worlds limits.worlds intuit.error.LimitKind.Worlds
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let r1 ← intuit.error.product worlds worlds limits.cells
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i := Slice.len access
      let r2 ← intuit.error.shape intuit.error.Matrix.Accessibility val i
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let r3 ←
          intuit.frame.Frame.check { worlds, access }
            { remaining := limits.work }
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          ok (core.result.Result.Ok { worlds, access })
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            intuit.frame.Frame (core.convert.FromSame intuit.error.Error)
            residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          intuit.frame.Frame intuit.error.Error.Insts.CoreConvertFromRejection
          residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        intuit.frame.Frame intuit.error.Error.Insts.CoreConvertFromRefusal
        residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      intuit.frame.Frame intuit.error.Error.Insts.CoreConvertFromRefusal
      residual

theorem agreement_38 : captured_38 = _root_.intuit.frame.Frame.new := by rfl

/-- info: 'issy_lifecycle.shared_bounds_intuit_capture.agreement_38' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms issy_lifecycle.shared_bounds_intuit_capture.agreement_38

def captured_39
  (i : Std.Usize) (s : Slice Bool) (i1 : Std.Usize) (s1 : Slice Bool)
  (source : Std.Usize) (target : Std.Usize) (budget : intuit.error.Budget)
  (atom : Std.Usize) :
  Result (ControlFlow (intuit.error.Budget × Std.Usize) (core.result.Result
    intuit.error.Budget intuit.error.Error))
  := do
  if atom < i1
  then
    let r ← intuit.error.Budget.spend budget
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let b ←
        intuit.frame.Frame.relates { worlds := i, access := s } source target
      if b
      then
        let b1 ←
          intuit.model.Model.value
            { frame := { worlds := i, access := s }, atoms := i1, values := s1
            } source atom
        if b1
        then
          let b2 ←
            intuit.model.Model.value
              {
                frame := { worlds := i, access := s },
                atoms := i1,
                values := s1
              } target atom
          if b2
          then let atom1 ← atom + 1#usize
               ok (cont (val, atom1))
          else
            ok (done (core.result.Result.Err (intuit.error.Error.Rejected
              (intuit.error.Rejection.Persistence atom source target))))
        else let atom1 ← atom + 1#usize
             ok (cont (val, atom1))
      else let atom1 ← atom + 1#usize
           ok (cont (val, atom1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          intuit.error.Budget intuit.error.Error.Insts.CoreConvertFromRefusal
          residual
      ok (done r1)
  else ok (done (core.result.Result.Ok budget))

theorem agreement_39 : captured_39 = _root_.intuit.model.Model.check_atoms_loop.body := by rfl

/-- info: 'issy_lifecycle.shared_bounds_intuit_capture.agreement_39' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms issy_lifecycle.shared_bounds_intuit_capture.agreement_39

def captured_40
  (i : Std.Usize) (s : Slice Bool) (i1 : Std.Usize) (s1 : Slice Bool)
  (source : Std.Usize) (target : Std.Usize) (budget : intuit.error.Budget)
  (atom : Std.Usize) :
  Result (core.result.Result intuit.error.Budget intuit.error.Error)
  := do
  loop
    (fun (budget1, atom1) => intuit.model.Model.check_atoms_loop.body i s i1 s1
      source target budget1 atom1)
    (budget, atom)

theorem agreement_40 : captured_40 = _root_.intuit.model.Model.check_atoms_loop := by rfl

/-- info: 'issy_lifecycle.shared_bounds_intuit_capture.agreement_40' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms issy_lifecycle.shared_bounds_intuit_capture.agreement_40

def captured_41
  (self : intuit.model.Model) (source : Std.Usize) (target : Std.Usize)
  (budget : intuit.error.Budget) :
  Result (core.result.Result intuit.error.Budget intuit.error.Error)
  := do
  intuit.model.Model.check_atoms_loop self.frame.worlds self.frame.access
    self.atoms self.values source target budget 0#usize

theorem agreement_41 : captured_41 = _root_.intuit.model.Model.check_atoms := by rfl

/-- info: 'issy_lifecycle.shared_bounds_intuit_capture.agreement_41' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms issy_lifecycle.shared_bounds_intuit_capture.agreement_41

def captured_42
  (i : Std.Usize) (s : Slice Bool) (i1 : Std.Usize) (s1 : Slice Bool)
  (source : Std.Usize) (budget : intuit.error.Budget) (target : Std.Usize) :
  Result (ControlFlow (intuit.error.Budget × Std.Usize) (core.result.Result
    intuit.error.Budget intuit.error.Error))
  := do
  if target < i
  then
    let r ← intuit.error.Budget.spend budget
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let r1 ←
        intuit.model.Model.check_atoms
          { frame := { worlds := i, access := s }, atoms := i1, values := s1 }
          source target val
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let target1 ← target + 1#usize
        ok (cont (val1, target1))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            intuit.error.Budget (core.convert.FromSame intuit.error.Error)
            residual
        ok (done r2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          intuit.error.Budget intuit.error.Error.Insts.CoreConvertFromRefusal
          residual
      ok (done r1)
  else ok (done (core.result.Result.Ok budget))

theorem agreement_42 : captured_42 = _root_.intuit.model.Model.check_source_loop.body := by rfl

/-- info: 'issy_lifecycle.shared_bounds_intuit_capture.agreement_42' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms issy_lifecycle.shared_bounds_intuit_capture.agreement_42

def captured_43
  (i : Std.Usize) (s : Slice Bool) (i1 : Std.Usize) (s1 : Slice Bool)
  (source : Std.Usize) (budget : intuit.error.Budget) (target : Std.Usize) :
  Result (core.result.Result intuit.error.Budget intuit.error.Error)
  := do
  loop
    (fun (budget1, target1) => intuit.model.Model.check_source_loop.body i s i1
      s1 source budget1 target1)
    (budget, target)

theorem agreement_43 : captured_43 = _root_.intuit.model.Model.check_source_loop := by rfl

/-- info: 'issy_lifecycle.shared_bounds_intuit_capture.agreement_43' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms issy_lifecycle.shared_bounds_intuit_capture.agreement_43

def captured_44
  (self : intuit.model.Model) (source : Std.Usize)
  (budget : intuit.error.Budget) :
  Result (core.result.Result intuit.error.Budget intuit.error.Error)
  := do
  intuit.model.Model.check_source_loop self.frame.worlds self.frame.access
    self.atoms self.values source budget 0#usize

theorem agreement_44 : captured_44 = _root_.intuit.model.Model.check_source := by rfl

/-- info: 'issy_lifecycle.shared_bounds_intuit_capture.agreement_44' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms issy_lifecycle.shared_bounds_intuit_capture.agreement_44

def captured_45
  (i : Std.Usize) (s : Slice Bool) (i1 : Std.Usize) (s1 : Slice Bool)
  (budget : intuit.error.Budget) (source : Std.Usize) :
  Result (ControlFlow (intuit.error.Budget × Std.Usize) (core.result.Result
    Unit intuit.error.Error))
  := do
  if source < i
  then
    let r ← intuit.error.Budget.spend budget
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let r1 ←
        intuit.model.Model.check_source
          { frame := { worlds := i, access := s }, atoms := i1, values := s1 }
          source val
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let source1 ← source + 1#usize
        ok (cont (val1, source1))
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

theorem agreement_45 : captured_45 = _root_.intuit.model.Model.check_loop.body := by rfl

/-- info: 'issy_lifecycle.shared_bounds_intuit_capture.agreement_45' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms issy_lifecycle.shared_bounds_intuit_capture.agreement_45

def captured_46
  (i : Std.Usize) (s : Slice Bool) (i1 : Std.Usize) (s1 : Slice Bool)
  (budget : intuit.error.Budget) (source : Std.Usize) :
  Result (core.result.Result Unit intuit.error.Error)
  := do
  loop
    (fun (budget1, source1) => intuit.model.Model.check_loop.body i s i1 s1
      budget1 source1)
    (budget, source)

theorem agreement_46 : captured_46 = _root_.intuit.model.Model.check_loop := by rfl

/-- info: 'issy_lifecycle.shared_bounds_intuit_capture.agreement_46' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms issy_lifecycle.shared_bounds_intuit_capture.agreement_46

def captured_47
  (self : intuit.model.Model) (budget : intuit.error.Budget) :
  Result (core.result.Result Unit intuit.error.Error)
  := do
  intuit.model.Model.check_loop self.frame.worlds self.frame.access self.atoms
    self.values budget 0#usize

theorem agreement_47 : captured_47 = _root_.intuit.model.Model.check := by rfl

/-- info: 'issy_lifecycle.shared_bounds_intuit_capture.agreement_47' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms issy_lifecycle.shared_bounds_intuit_capture.agreement_47

def captured_48
  (frame : intuit.frame.Frame) (atoms : Std.Usize) (values : Slice Bool)
  (limits : intuit.error.Limits) :
  Result (core.result.Result intuit.model.Model intuit.error.Error)
  := do
  let r ←
    intuit.error.bound frame.worlds limits.worlds intuit.error.LimitKind.Worlds
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i := Slice.len frame.access
    let r1 ← intuit.error.bound i limits.cells intuit.error.LimitKind.Cells
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let r2 ←
        intuit.error.bound atoms limits.atoms intuit.error.LimitKind.Atoms
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let r3 ← intuit.error.product frame.worlds atoms limits.cells
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let i1 := Slice.len values
          let r4 ← intuit.error.shape intuit.error.Matrix.Valuation val i1
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let r5 ←
              intuit.model.Model.check { frame, atoms, values }
                { remaining := limits.work }
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              ok (core.result.Result.Ok { frame, atoms, values })
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                intuit.model.Model (core.convert.FromSame intuit.error.Error)
                residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              intuit.model.Model
              intuit.error.Error.Insts.CoreConvertFromRejection residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            intuit.model.Model intuit.error.Error.Insts.CoreConvertFromRefusal
            residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          intuit.model.Model intuit.error.Error.Insts.CoreConvertFromRefusal
          residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        intuit.model.Model intuit.error.Error.Insts.CoreConvertFromRefusal
        residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      intuit.model.Model intuit.error.Error.Insts.CoreConvertFromRefusal
      residual

theorem agreement_48 : captured_48 = _root_.intuit.model.Model.new := by rfl

/-- info: 'issy_lifecycle.shared_bounds_intuit_capture.agreement_48' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms issy_lifecycle.shared_bounds_intuit_capture.agreement_48

def captured_49
  (self : intuit.model.Model) (formula : intuit.formula.Formula)
  (world : Std.Usize) :
  Result (core.result.Result intuit.query.Query intuit.error.Error)
  := do
  if formula.atoms != self.atoms
  then
    ok (core.result.Result.Err (intuit.error.Error.Rejected
      intuit.error.Rejection.Vocabulary))
  else
    if world >= self.frame.worlds
    then
      ok (core.result.Result.Err (intuit.error.Error.Rejected
        (intuit.error.Rejection.World world)))
    else
      let i := Slice.len formula.nodes
      let r ← intuit.error.product i self.frame.worlds core.num.Usize.MAX
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        ok (core.result.Result.Ok
          { model := self, formula, world, cells := val })
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          intuit.query.Query intuit.error.Error.Insts.CoreConvertFromRefusal
          residual

theorem agreement_49 : captured_49 = _root_.intuit.query.Model.query := by rfl

/-- info: 'issy_lifecycle.shared_bounds_intuit_capture.agreement_49' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms issy_lifecycle.shared_bounds_intuit_capture.agreement_49

end issy_lifecycle.shared_bounds_intuit_capture
