-- Generated captured-to-canonical Intuit function equalities.
import Intuit.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
noncomputable section
namespace Intuitif.Shared

def captured_0
  (refusal : intuit.error.Refusal) : Result intuit.error.Error := do
  ok (intuit.error.Error.Refused refusal)

theorem agreement_0 : captured_0 = _root_.intuit.error.Error.Insts.CoreConvertFromRefusal.from := by rfl

/-- info: 'Intuitif.Shared.agreement_0' does not depend on any axioms -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_0

def captured_1 : core.convert.From
  intuit.error.Error intuit.error.Refusal := {
  «from» := intuit.error.Error.Insts.CoreConvertFromRefusal.from
}

theorem agreement_1 : captured_1 = _root_.intuit.error.Error.Insts.CoreConvertFromRefusal := by rfl

/-- info: 'Intuitif.Shared.agreement_1' does not depend on any axioms -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_1

def captured_2
  (rejection : intuit.error.Rejection) : Result intuit.error.Error := do
  ok (intuit.error.Error.Rejected rejection)

theorem agreement_2 : captured_2 = _root_.intuit.error.Error.Insts.CoreConvertFromRejection.from := by rfl

/-- info: 'Intuitif.Shared.agreement_2' does not depend on any axioms -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_2

def captured_3 : core.convert.From
  intuit.error.Error intuit.error.Rejection := {
  «from» := intuit.error.Error.Insts.CoreConvertFromRejection.from
}

theorem agreement_3 : captured_3 = _root_.intuit.error.Error.Insts.CoreConvertFromRejection := by rfl

/-- info: 'Intuitif.Shared.agreement_3' does not depend on any axioms -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_3

def captured_4
  (actual : Std.Usize) (maximum : Std.Usize)
  (resource : intuit.error.LimitKind) :
  Result (core.result.Result Unit intuit.error.Refusal)
  := do
  if actual > maximum
  then ok (core.result.Result.Err (intuit.error.Refusal.Budget resource))
  else ok (core.result.Result.Ok ())

theorem agreement_4 : captured_4 = _root_.intuit.error.bound := by rfl

/-- info: 'Intuitif.Shared.agreement_4' does not depend on any axioms -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_4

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

/-- info: 'Intuitif.Shared.agreement_5' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_5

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

/-- info: 'Intuitif.Shared.agreement_6' does not depend on any axioms -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_6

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

/-- info: 'Intuitif.Shared.agreement_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_7

def captured_8
  (self : intuit.evaluate.Judgement) : Result intuit.query.Query := do
  ok self.query

theorem agreement_8 : captured_8 = _root_.intuit.evaluate.Judgement.impl.query := by rfl

/-- info: 'Intuitif.Shared.agreement_8' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_8

def captured_9
  (self : intuit.evaluate.Judgement) : Result intuit.evaluate.Truth := do
  ok self.truth

theorem agreement_9 : captured_9 = _root_.intuit.evaluate.Judgement.impl.truth := by rfl

/-- info: 'Intuitif.Shared.agreement_9' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_9

def captured_10
  (self : intuit.evaluate.Judgement) : Result Bool := do
  match self.truth with
  | intuit.evaluate.Truth.Forced => ok true
  | intuit.evaluate.Truth.Neither => ok false
  | intuit.evaluate.Truth.NegationForced => ok false

theorem agreement_10 : captured_10 = _root_.intuit.evaluate.Judgement.is_forced := by rfl

/-- info: 'Intuitif.Shared.agreement_10' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_10

def captured_11
  (self : intuit.evaluate.Judgement) : Result Std.Usize := do
  ok self.work

theorem agreement_11 : captured_11 = _root_.intuit.evaluate.Judgement.impl.work := by rfl

/-- info: 'Intuitif.Shared.agreement_11' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_11

def captured_12
  (self : intuit.frame.Frame) (source : Std.Usize) (target : Std.Usize) :
  Result Bool
  := do
  let i ← source * self.worlds
  let i1 ← i + target
  Slice.index_usize self.access i1

theorem agreement_12 : captured_12 = _root_.intuit.frame.Frame.relates := by rfl

/-- info: 'Intuitif.Shared.agreement_12' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_12

def captured_13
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

theorem agreement_13 : captured_13 = _root_.intuit.evaluate.implication_loop.body := by rfl

/-- info: 'Intuitif.Shared.agreement_13' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_13

def captured_14
  (worlds : Std.Usize) (s : Slice Bool) (table : Slice Bool)
  (world : Std.Usize) (left : Std.Usize) (right : Std.Usize)
  (budget : intuit.error.Budget) (forced : Bool) (future : Std.Usize) :
  Result (core.result.Result (Bool × intuit.error.Budget) intuit.error.Refusal)
  := do
  loop
    (fun (budget1, forced1, future1) => intuit.evaluate.implication_loop.body
      worlds s table world left right budget1 forced1 future1)
    (budget, forced, future)

theorem agreement_14 : captured_14 = _root_.intuit.evaluate.implication_loop := by rfl

/-- info: 'Intuitif.Shared.agreement_14' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_14

def captured_15
  (model : intuit.model.Model) (table : Slice Bool) (world : Std.Usize)
  (left : Std.Usize) (right : Std.Usize) (budget : intuit.error.Budget) :
  Result (core.result.Result (Bool × intuit.error.Budget) intuit.error.Refusal)
  := do
  intuit.evaluate.implication_loop model.frame.worlds model.frame.access table
    world left right budget true 0#usize

theorem agreement_15 : captured_15 = _root_.intuit.evaluate.implication := by rfl

/-- info: 'Intuitif.Shared.agreement_15' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_15

def captured_16
  (self : intuit.model.Model) (world : Std.Usize) (atom : Std.Usize) :
  Result Bool
  := do
  let i ← world * self.atoms
  let i1 ← i + atom
  Slice.index_usize self.values i1

theorem agreement_16 : captured_16 = _root_.intuit.model.Model.value := by rfl

/-- info: 'Intuitif.Shared.agreement_16' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_16

def captured_17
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

theorem agreement_17 : captured_17 = _root_.intuit.evaluate.row_loop.body := by rfl

/-- info: 'Intuitif.Shared.agreement_17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_17

def captured_18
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

theorem agreement_18 : captured_18 = _root_.intuit.evaluate.row_loop := by rfl

/-- info: 'Intuitif.Shared.agreement_18' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_18

def captured_19
  (model : intuit.model.Model) (node : intuit.formula.Node)
  (position : Std.Usize) (table : Slice Bool) (budget : intuit.error.Budget) :
  Result ((core.result.Result intuit.error.Budget intuit.error.Refusal) ×
    (Slice Bool))
  := do
  intuit.evaluate.row_loop model.frame.worlds model.frame.access model.atoms
    model.values node position table budget 0#usize

theorem agreement_19 : captured_19 = _root_.intuit.evaluate.row := by rfl

/-- info: 'Intuitif.Shared.agreement_19' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_19

def captured_20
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

theorem agreement_20 : captured_20 = _root_.intuit.evaluate.classify_loop.body := by rfl

/-- info: 'Intuitif.Shared.agreement_20' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_20

def captured_21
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

theorem agreement_21 : captured_21 = _root_.intuit.evaluate.classify_loop := by rfl

/-- info: 'Intuitif.Shared.agreement_21' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_21

def captured_22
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

theorem agreement_22 : captured_22 = _root_.intuit.evaluate.classify := by rfl

/-- info: 'Intuitif.Shared.agreement_22' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_22

def captured_23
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

theorem agreement_23 : captured_23 = _root_.intuit.evaluate.table_loop.body := by rfl

/-- info: 'Intuitif.Shared.agreement_23' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_23

def captured_24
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

theorem agreement_24 : captured_24 = _root_.intuit.evaluate.table_loop := by rfl

/-- info: 'Intuitif.Shared.agreement_24' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_24

def captured_25
  (model : intuit.model.Model) (formula : intuit.formula.Formula)
  (scratch : Slice Bool) (budget : intuit.error.Budget) :
  Result ((core.result.Result intuit.error.Budget intuit.error.Refusal) ×
    (Slice Bool))
  := do
  intuit.evaluate.table_loop model.frame.worlds model.frame.access model.atoms
    model.values formula.nodes scratch budget 0#usize

theorem agreement_25 : captured_25 = _root_.intuit.evaluate.table := by rfl

/-- info: 'Intuitif.Shared.agreement_25' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_25

def captured_26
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

theorem agreement_26 : captured_26 = _root_.intuit.evaluate.Query.evaluate := by rfl

/-- info: 'Intuitif.Shared.agreement_26' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_26

def captured_27
  (node : Std.Usize) (operand : Std.Usize) :
  Result (core.result.Result Unit intuit.error.Error)
  := do
  if operand >= node
  then
    ok (core.result.Result.Err (intuit.error.Error.Rejected
      (intuit.error.Rejection.Operand node operand)))
  else ok (core.result.Result.Ok ())

theorem agreement_27 : captured_27 = _root_.intuit.formula.Formula.operand := by rfl

/-- info: 'Intuitif.Shared.agreement_27' does not depend on any axioms -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_27

def captured_28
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

theorem agreement_28 : captured_28 = _root_.intuit.formula.Formula.check_node := by rfl

/-- info: 'Intuitif.Shared.agreement_28' does not depend on any axioms -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_28

def captured_29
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

theorem agreement_29 : captured_29 = _root_.intuit.formula.Formula.check_loop.body := by rfl

/-- info: 'Intuitif.Shared.agreement_29' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_29

def captured_30
  (atoms : Std.Usize) (nodes : Slice intuit.formula.Node)
  (budget : intuit.error.Budget) (node : Std.Usize) :
  Result (core.result.Result Unit intuit.error.Error)
  := do
  loop
    (fun (budget1, node1) => intuit.formula.Formula.check_loop.body atoms nodes
      budget1 node1)
    (budget, node)

theorem agreement_30 : captured_30 = _root_.intuit.formula.Formula.check_loop := by rfl

/-- info: 'Intuitif.Shared.agreement_30' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_30

def captured_31
  (atoms : Std.Usize) (nodes : Slice intuit.formula.Node)
  (budget : intuit.error.Budget) :
  Result (core.result.Result Unit intuit.error.Error)
  := do
  intuit.formula.Formula.check_loop atoms nodes budget 0#usize

theorem agreement_31 : captured_31 = _root_.intuit.formula.Formula.check := by rfl

/-- info: 'Intuitif.Shared.agreement_31' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_31

def captured_32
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

theorem agreement_32 : captured_32 = _root_.intuit.formula.Formula.new := by rfl

/-- info: 'Intuitif.Shared.agreement_32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_32

def captured_33
  (self : intuit.formula.Formula) : Result (Slice intuit.formula.Node) := do
  ok self.nodes

theorem agreement_33 : captured_33 = _root_.intuit.formula.Formula.impl.nodes := by rfl

/-- info: 'Intuitif.Shared.agreement_33' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_33

def captured_34
  (self : intuit.formula.Formula) : Result Std.Usize := do
  ok self.atoms

theorem agreement_34 : captured_34 = _root_.intuit.formula.Formula.impl.atoms := by rfl

/-- info: 'Intuitif.Shared.agreement_34' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_34

def captured_35
  (self : intuit.frame.Frame) : Result Std.Usize := do
  ok self.worlds

theorem agreement_35 : captured_35 = _root_.intuit.frame.Frame.impl.worlds := by rfl

/-- info: 'Intuitif.Shared.agreement_35' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_35

def captured_36
  (self : intuit.frame.Frame) : Result (Slice Bool) := do
  ok self.access

theorem agreement_36 : captured_36 = _root_.intuit.frame.Frame.accessibility := by rfl

/-- info: 'Intuitif.Shared.agreement_36' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_36

def captured_37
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

theorem agreement_37 : captured_37 = _root_.intuit.query.Model.query := by rfl

/-- info: 'Intuitif.Shared.agreement_37' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_37

def captured_38
  (self : intuit.reachability.Reachability) : Result intuit.frame.Frame := do
  ok self.frame

theorem agreement_38 : captured_38 = _root_.intuit.reachability.Reachability.impl.frame := by rfl

/-- info: 'Intuitif.Shared.agreement_38' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_38

def captured_39
  (self : intuit.presentation.Presentation) : Result intuit.model.Model := do
  let f ← intuit.reachability.Reachability.impl.frame self.reachability
  ok { frame := f, atoms := self.atoms, values := self.values }

theorem agreement_39 : captured_39 = _root_.intuit.presentation.Presentation.model := by rfl

/-- info: 'Intuitif.Shared.agreement_39' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_39

def captured_40
  (self : intuit.presentation.Presentation) (formula : intuit.formula.Formula)
  (world : Std.Usize) :
  Result (core.result.Result intuit.frontier.FrontierQuery intuit.error.Error)
  := do
  let m ← intuit.presentation.Presentation.model self
  let r ← intuit.query.Model.query m formula world
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue q =>
    ok (core.result.Result.Ok { observation := self, query := q })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      intuit.frontier.FrontierQuery (core.convert.FromSame intuit.error.Error)
      residual

theorem agreement_40 : captured_40 = _root_.intuit.frontier.Presentation.frontier_query := by rfl

/-- info: 'Intuitif.Shared.agreement_40' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_40

def captured_41
  (self : intuit.frontier.FrontierQuery) :
  Result intuit.presentation.Presentation
  := do
  ok self.observation

theorem agreement_41 : captured_41 = _root_.intuit.frontier.FrontierQuery.impl.observation := by rfl

/-- info: 'Intuitif.Shared.agreement_41' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_41

def captured_42
  (self : intuit.frontier.FrontierQuery) : Result intuit.query.Query := do
  ok self.query

theorem agreement_42 : captured_42 = _root_.intuit.frontier.FrontierQuery.impl.query := by rfl

/-- info: 'Intuitif.Shared.agreement_42' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_42

def captured_43
  (self : intuit.frontier.FrontierQuery) : Result Std.Usize := do
  ok (Slice.len self.query.formula.nodes)

theorem agreement_43 : captured_43 = _root_.intuit.frontier.FrontierQuery.required_cells := by rfl

/-- info: 'Intuitif.Shared.agreement_43' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_43

def captured_44
  (query : intuit.query.Query) (scratch : Slice Bool)
  (limits : intuit.error.Limits) :
  Result ((core.result.Result (Bool × Std.Usize) intuit.error.Refusal) × (Slice
    Bool))
  := do
  let (r, scratch1) ← intuit.evaluate.Query.evaluate query scratch limits
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue j =>
    let b ← intuit.evaluate.Judgement.is_forced j
    let i ← intuit.evaluate.Judgement.impl.work j
    ok (core.result.Result.Ok (b, i), scratch1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Bool × Std.Usize) (core.convert.FromSame intuit.error.Refusal)
        residual
    ok (r1, scratch1)

theorem agreement_44 : captured_44 = _root_.intuit.frontier.classified_work := by rfl

/-- info: 'Intuitif.Shared.agreement_44' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_44

def captured_45
  (formula : intuit.formula.Formula) (values : Slice Bool)
  (scratch : Slice Bool) (limits : intuit.error.Limits) :
  Result ((core.result.Result (Bool × Std.Usize) intuit.error.Refusal) × (Slice
    Bool))
  := do
  let s ← lift (Array.to_slice (Array.make 1#usize [ true ]))
  let i := Slice.len formula.nodes
  intuit.frontier.classified_work
    {
      model :=
        {
          frame := { worlds := 1#usize, access := s },
          atoms := formula.atoms,
          values
        },
      formula,
      world := 0#usize,
      cells := i
    } scratch limits

theorem agreement_45 : captured_45 = _root_.intuit.frontier.classical_value := by rfl

/-- info: 'Intuitif.Shared.agreement_45' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_45

def captured_46
  (formula : intuit.formula.Formula) (values : Slice Bool)
  (scratch : Slice Bool) (limits : intuit.error.Limits) :
  Result ((core.result.Result (Option Std.Usize) intuit.error.Refusal) × (Slice
    Bool))
  := do
  let (r, scratch1) ←
    intuit.frontier.classical_value formula values scratch limits
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (forced, work) := val
    if forced
    then ok (core.result.Result.Ok (some work), scratch1)
    else ok (core.result.Result.Ok none, scratch1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Option Std.Usize) (core.convert.FromSame intuit.error.Refusal)
        residual
    ok (r1, scratch1)

theorem agreement_46 : captured_46 = _root_.intuit.frontier.classical := by rfl

/-- info: 'Intuitif.Shared.agreement_46' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_46

def captured_47
  (self : intuit.rows.Rows) : Result (Slice (Option Std.Usize)) := do
  ok self.entries

theorem agreement_47 : captured_47 = _root_.intuit.rows.Rows.impl.entries := by rfl

/-- info: 'Intuitif.Shared.agreement_47' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_47

def captured_48
  (self : intuit.reachability.Reachability) : Result intuit.rows.Rows := do
  ok self.rows

theorem agreement_48 : captured_48 = _root_.intuit.reachability.Reachability.impl.rows := by rfl

/-- info: 'Intuitif.Shared.agreement_48' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_48

def captured_49
  (self : intuit.presentation.Presentation) :
  Result intuit.reachability.Reachability
  := do
  ok self.reachability

theorem agreement_49 : captured_49 = _root_.intuit.presentation.Presentation.impl.reachability := by rfl

/-- info: 'Intuitif.Shared.agreement_49' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_49

def captured_50
  (self : intuit.frontier.FrontierQuery) (scratch : Slice Bool)
  (limits : intuit.error.Limits) :
  Result (core.result.Result Unit intuit.error.Refusal)
  := do
  let r ←
    intuit.error.bound self.query.model.frame.worlds limits.worlds
      intuit.error.LimitKind.Worlds
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let r1 ←
      intuit.error.bound self.query.model.atoms limits.atoms
        intuit.error.LimitKind.Atoms
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let i ← intuit.frontier.FrontierQuery.required_cells self
      let r2 ← intuit.error.bound i limits.nodes intuit.error.LimitKind.Nodes
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let i1 := Slice.len self.query.model.frame.access
        let r3 ←
          intuit.error.bound i1 limits.cells intuit.error.LimitKind.Cells
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let i2 := Slice.len self.query.model.values
          let r4 ←
            intuit.error.bound i2 limits.cells intuit.error.LimitKind.Cells
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let r5 ←
              intuit.presentation.Presentation.impl.reachability
                self.observation
            let r6 ← intuit.reachability.Reachability.impl.rows r5
            let s ← intuit.rows.Rows.impl.entries r6
            let i3 := Slice.len s
            let r7 ←
              intuit.error.bound i3 limits.cells intuit.error.LimitKind.Cells
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r7
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              let r8 ←
                intuit.error.bound i limits.cells intuit.error.LimitKind.Cells
              let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r8
              match cf6 with
              | core.ops.control_flow.ControlFlow.Continue _ =>
                let i4 := Slice.len scratch
                if i4 < i
                then
                  let i5 := Slice.len scratch
                  ok (core.result.Result.Err (intuit.error.Refusal.Storage i
                    i5))
                else ok (core.result.Result.Ok ())
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  Unit (core.convert.FromSame intuit.error.Refusal) residual
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                Unit (core.convert.FromSame intuit.error.Refusal) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Unit (core.convert.FromSame intuit.error.Refusal) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame intuit.error.Refusal) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame intuit.error.Refusal) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame intuit.error.Refusal) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Unit (core.convert.FromSame intuit.error.Refusal) residual

theorem agreement_50 : captured_50 = _root_.intuit.frontier.FrontierQuery.preflight := by rfl

/-- info: 'Intuitif.Shared.agreement_50' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_50

def captured_51
  (self : intuit.rows.Rows) : Result (Slice intuit.rows.RowPrefix) := do
  ok self.prefixes

theorem agreement_51 : captured_51 = _root_.intuit.rows.Rows.impl.prefixes := by rfl

/-- info: 'Intuitif.Shared.agreement_51' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_51

def captured_52
  (source : Std.Usize) (s : Slice intuit.rows.RowPrefix)
  (s1 : Slice (Option Std.Usize)) (i : Std.Usize) (s2 : Slice Bool)
  (i1 : Std.Usize) (s3 : Slice Bool) (budget : intuit.error.Budget)
  (sealed : Bool) (future : Std.Usize) :
  Result (ControlFlow (intuit.error.Budget × Bool × Std.Usize)
    (core.result.Result (Bool × intuit.error.Budget) intuit.error.Refusal))
  := do
  if future < i1
  then
    let r ← intuit.error.Budget.spend budget
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let b ←
        intuit.frame.Frame.relates { worlds := i1, access := s3 } source future
      let sealed1 ←
        if b
        then
          do
          let b1 ←
            intuit.frame.Frame.relates { worlds := i1, access := s3 } future
              source
          if b1
          then
            let r1 ←
              intuit.reachability.Reachability.impl.rows
                {
                  rows := { prefixes := s, entries := s1 },
                  frame := { worlds := i, access := s2 }
                }
            let s4 ← intuit.rows.Rows.impl.prefixes r1
            let rp ← Slice.index_usize s4 future
            if rp.exhausted
            then ok sealed
            else ok false
          else ok false
        else ok sealed
      let future1 ← future + 1#usize
      ok (cont (val, sealed1, future1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Bool × intuit.error.Budget) (core.convert.FromSame
          intuit.error.Refusal) residual
      ok (done r1)
  else ok (done (core.result.Result.Ok (sealed, budget)))

theorem agreement_52 : captured_52 = _root_.intuit.frontier.sealed_loop.body := by rfl

/-- info: 'Intuitif.Shared.agreement_52' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_52

def captured_53
  (source : Std.Usize) (budget : intuit.error.Budget)
  (s : Slice intuit.rows.RowPrefix) (s1 : Slice (Option Std.Usize))
  (i : Std.Usize) (s2 : Slice Bool) (i1 : Std.Usize) (s3 : Slice Bool)
  (sealed : Bool) (future : Std.Usize) :
  Result (core.result.Result (Bool × intuit.error.Budget) intuit.error.Refusal)
  := do
  loop
    (fun (budget1, sealed1, future1) => intuit.frontier.sealed_loop.body source
      s s1 i s2 i1 s3 budget1 sealed1 future1)
    (budget, sealed, future)

theorem agreement_53 : captured_53 = _root_.intuit.frontier.sealed_loop := by rfl

/-- info: 'Intuitif.Shared.agreement_53' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_53

def captured_54
  (observation : intuit.presentation.Presentation) (source : Std.Usize)
  (budget : intuit.error.Budget) :
  Result (core.result.Result (Bool × intuit.error.Budget) intuit.error.Refusal)
  := do
  let closure ← intuit.presentation.Presentation.impl.reachability observation
  let frame ← intuit.reachability.Reachability.impl.frame closure
  intuit.frontier.sealed_loop source budget closure.rows.prefixes
    closure.rows.entries closure.frame.worlds closure.frame.access frame.worlds
    frame.access true 0#usize

theorem agreement_54 : captured_54 = _root_.intuit.frontier.sealed := by rfl

/-- info: 'Intuitif.Shared.agreement_54' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_54

def captured_55
  (i : Std.Usize) (s : Slice Bool) (i1 : Std.Usize) (s1 : Slice Bool)
  (source : Std.Usize) (values : Slice Bool) (pending : Bool)
  (budget : intuit.error.Budget) (compatible : Bool) (atom : Std.Usize) :
  Result (ControlFlow (intuit.error.Budget × Bool × Std.Usize)
    (core.result.Result (Bool × intuit.error.Budget) intuit.error.Refusal))
  := do
  if atom < i1
  then
    let r ← intuit.error.Budget.spend budget
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let known ←
        intuit.model.Model.value
          { frame := { worlds := i, access := s }, atoms := i1, values := s1 }
          source atom
      let compatible1 ←
        if pending
        then
          if known
          then
            do
            let b ← Slice.index_usize values atom
            if b
            then ok compatible
            else ok false
          else ok compatible
        else
          do
          let b ← Slice.index_usize values atom
          if known != b
          then ok false
          else ok compatible
      let atom1 ← atom + 1#usize
      ok (cont (val, compatible1, atom1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Bool × intuit.error.Budget) (core.convert.FromSame
          intuit.error.Refusal) residual
      ok (done r1)
  else ok (done (core.result.Result.Ok (compatible, budget)))

theorem agreement_55 : captured_55 = _root_.intuit.frontier.atoms_loop.body := by rfl

/-- info: 'Intuitif.Shared.agreement_55' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_55

def captured_56
  (i : Std.Usize) (s : Slice Bool) (i1 : Std.Usize) (s1 : Slice Bool)
  (source : Std.Usize) (values : Slice Bool) (pending : Bool)
  (budget : intuit.error.Budget) (compatible : Bool) (atom : Std.Usize) :
  Result (core.result.Result (Bool × intuit.error.Budget) intuit.error.Refusal)
  := do
  loop
    (fun (budget1, compatible1, atom1) => intuit.frontier.atoms_loop.body i s
      i1 s1 source values pending budget1 compatible1 atom1)
    (budget, compatible, atom)

theorem agreement_56 : captured_56 = _root_.intuit.frontier.atoms_loop := by rfl

/-- info: 'Intuitif.Shared.agreement_56' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_56

def captured_57
  (model : intuit.model.Model) (source : Std.Usize) (values : Slice Bool)
  (pending : Bool) (budget : intuit.error.Budget) :
  Result (core.result.Result (Bool × intuit.error.Budget) intuit.error.Refusal)
  := do
  intuit.frontier.atoms_loop model.frame.worlds model.frame.access model.atoms
    model.values source values pending budget true 0#usize

theorem agreement_57 : captured_57 = _root_.intuit.frontier.atoms := by rfl

/-- info: 'Intuitif.Shared.agreement_57' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_57

def captured_58
  (self : intuit.frontier.FrontierQuery) (source : Std.Usize)
  (values : Slice Bool) (budget : intuit.error.Budget) :
  Result (core.result.Result (Option intuit.error.Budget) intuit.error.Refusal)
  := do
  let b ←
    intuit.frame.Frame.relates self.query.model.frame self.query.world source
  if b
  then
    let r ← intuit.presentation.Presentation.impl.reachability self.observation
    let r1 ← intuit.reachability.Reachability.impl.rows r
    let s ← intuit.rows.Rows.impl.prefixes r1
    let rp ← Slice.index_usize s source
    let r2 ←
      intuit.frontier.atoms self.query.model source values (¬ rp.exhausted)
        budget
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (compatible, budget1) := val
      if compatible
      then
        if ¬ rp.exhausted
        then ok (core.result.Result.Ok (some budget1))
        else
          let r3 ← intuit.frontier.sealed self.observation source budget1
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let (sealed, budget2) := val1
            if sealed
            then ok (core.result.Result.Ok (some budget2))
            else ok (core.result.Result.Ok none)
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (Option intuit.error.Budget) (core.convert.FromSame
              intuit.error.Refusal) residual
      else ok (core.result.Result.Ok none)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Option intuit.error.Budget) (core.convert.FromSame
        intuit.error.Refusal) residual
  else ok (core.result.Result.Ok none)

theorem agreement_58 : captured_58 = _root_.intuit.frontier.FrontierQuery.profile := by rfl

/-- info: 'Intuitif.Shared.agreement_58' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_58

def captured_59
  (self : intuit.frontier.FrontierQuery) (source : Std.Usize)
  (values : Slice Bool) (scratch : Slice Bool) (limits : intuit.error.Limits) :
  Result ((core.result.Result (Option intuit.frontier.FrontierWitness)
    intuit.error.Error) × (Slice Bool))
  := do
  if source >= self.query.model.frame.worlds
  then
    let e ←
      core.convert.IntoFrom.into
        intuit.error.Error.Insts.CoreConvertFromRejection
        (intuit.error.Rejection.World source)
    ok (core.result.Result.Err e, scratch)
  else
    let i := Slice.len values
    let r ←
      intuit.error.shape intuit.error.Matrix.Valuation self.query.model.atoms i
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let r1 ← intuit.frontier.FrontierQuery.preflight self scratch limits
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let r2 ←
          intuit.frontier.FrontierQuery.profile self source values
            { remaining := limits.work }
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val =>
          match val with
          | none => ok (core.result.Result.Ok none, scratch)
          | some budget =>
            let (r3, scratch1) ←
              intuit.frontier.classical self.query.formula values scratch
                { limits with work := budget.remaining }
            let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
            match cf3 with
            | core.ops.control_flow.ControlFlow.Continue val1 =>
              match val1 with
              | none => ok (core.result.Result.Ok none, scratch1)
              | some evaluation_work =>
                let i1 ← budget.remaining - evaluation_work
                let i2 ← limits.work - i1
                ok (core.result.Result.Ok (some
                  { subject := self, source, values, work := i2 }), scratch1)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r4 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (Option intuit.frontier.FrontierWitness)
                  intuit.error.Error.Insts.CoreConvertFromRefusal residual
              ok (r4, scratch1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (Option intuit.frontier.FrontierWitness)
              intuit.error.Error.Insts.CoreConvertFromRefusal residual
          ok (r3, scratch)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (Option intuit.frontier.FrontierWitness)
            intuit.error.Error.Insts.CoreConvertFromRefusal residual
        ok (r2, scratch)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Option intuit.frontier.FrontierWitness)
          intuit.error.Error.Insts.CoreConvertFromRejection residual
      ok (r1, scratch)

theorem agreement_59 : captured_59 = _root_.intuit.frontier.FrontierQuery.check := by rfl

/-- info: 'Intuitif.Shared.agreement_59' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_59

def captured_60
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

theorem agreement_60 : captured_60 = _root_.intuit.model.Model.check_atoms_loop.body := by rfl

/-- info: 'Intuitif.Shared.agreement_60' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_60

def captured_61
  (i : Std.Usize) (s : Slice Bool) (i1 : Std.Usize) (s1 : Slice Bool)
  (source : Std.Usize) (target : Std.Usize) (budget : intuit.error.Budget)
  (atom : Std.Usize) :
  Result (core.result.Result intuit.error.Budget intuit.error.Error)
  := do
  loop
    (fun (budget1, atom1) => intuit.model.Model.check_atoms_loop.body i s i1 s1
      source target budget1 atom1)
    (budget, atom)

theorem agreement_61 : captured_61 = _root_.intuit.model.Model.check_atoms_loop := by rfl

/-- info: 'Intuitif.Shared.agreement_61' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_61

def captured_62
  (self : intuit.model.Model) (source : Std.Usize) (target : Std.Usize)
  (budget : intuit.error.Budget) :
  Result (core.result.Result intuit.error.Budget intuit.error.Error)
  := do
  intuit.model.Model.check_atoms_loop self.frame.worlds self.frame.access
    self.atoms self.values source target budget 0#usize

theorem agreement_62 : captured_62 = _root_.intuit.model.Model.check_atoms := by rfl

/-- info: 'Intuitif.Shared.agreement_62' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_62

def captured_63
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

theorem agreement_63 : captured_63 = _root_.intuit.model.Model.check_source_loop.body := by rfl

/-- info: 'Intuitif.Shared.agreement_63' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_63

def captured_64
  (i : Std.Usize) (s : Slice Bool) (i1 : Std.Usize) (s1 : Slice Bool)
  (source : Std.Usize) (budget : intuit.error.Budget) (target : Std.Usize) :
  Result (core.result.Result intuit.error.Budget intuit.error.Error)
  := do
  loop
    (fun (budget1, target1) => intuit.model.Model.check_source_loop.body i s i1
      s1 source budget1 target1)
    (budget, target)

theorem agreement_64 : captured_64 = _root_.intuit.model.Model.check_source_loop := by rfl

/-- info: 'Intuitif.Shared.agreement_64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_64

def captured_65
  (self : intuit.model.Model) (source : Std.Usize)
  (budget : intuit.error.Budget) :
  Result (core.result.Result intuit.error.Budget intuit.error.Error)
  := do
  intuit.model.Model.check_source_loop self.frame.worlds self.frame.access
    self.atoms self.values source budget 0#usize

theorem agreement_65 : captured_65 = _root_.intuit.model.Model.check_source := by rfl

/-- info: 'Intuitif.Shared.agreement_65' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_65

def captured_66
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

theorem agreement_66 : captured_66 = _root_.intuit.model.Model.check_loop.body := by rfl

/-- info: 'Intuitif.Shared.agreement_66' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_66

def captured_67
  (i : Std.Usize) (s : Slice Bool) (i1 : Std.Usize) (s1 : Slice Bool)
  (budget : intuit.error.Budget) (source : Std.Usize) :
  Result (core.result.Result Unit intuit.error.Error)
  := do
  loop
    (fun (budget1, source1) => intuit.model.Model.check_loop.body i s i1 s1
      budget1 source1)
    (budget, source)

theorem agreement_67 : captured_67 = _root_.intuit.model.Model.check_loop := by rfl

/-- info: 'Intuitif.Shared.agreement_67' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_67

def captured_68
  (self : intuit.model.Model) (budget : intuit.error.Budget) :
  Result (core.result.Result Unit intuit.error.Error)
  := do
  intuit.model.Model.check_loop self.frame.worlds self.frame.access self.atoms
    self.values budget 0#usize

theorem agreement_68 : captured_68 = _root_.intuit.model.Model.check := by rfl

/-- info: 'Intuitif.Shared.agreement_68' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_68

def captured_69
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

theorem agreement_69 : captured_69 = _root_.intuit.model.Model.new := by rfl

/-- info: 'Intuitif.Shared.agreement_69' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_69

def captured_70
  (self : intuit.model.Model) : Result intuit.frame.Frame := do
  ok self.frame

theorem agreement_70 : captured_70 = _root_.intuit.model.Model.impl.frame := by rfl

/-- info: 'Intuitif.Shared.agreement_70' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_70

def captured_71
  (self : intuit.model.Model) : Result Std.Usize := do
  ok self.atoms

theorem agreement_71 : captured_71 = _root_.intuit.model.Model.impl.atoms := by rfl

/-- info: 'Intuitif.Shared.agreement_71' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_71

def captured_72
  (self : intuit.model.Model) : Result (Slice Bool) := do
  ok self.values

theorem agreement_72 : captured_72 = _root_.intuit.model.Model.valuation := by rfl

/-- info: 'Intuitif.Shared.agreement_72' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_72

def captured_73
  (self : intuit.reachability.Reachability) (atoms : Std.Usize)
  (values : Slice Bool) (limits : intuit.error.Limits) :
  Result (core.result.Result intuit.presentation.Presentation
    intuit.error.Error)
  := do
  let f ← intuit.reachability.Reachability.impl.frame self
  let r ← intuit.model.Model.new f atoms values limits
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue m =>
    let i ← intuit.model.Model.impl.atoms m
    let s ← intuit.model.Model.valuation m
    ok (core.result.Result.Ok
      { reachability := self, atoms := i, values := s })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      intuit.presentation.Presentation (core.convert.FromSame
      intuit.error.Error) residual

theorem agreement_73 : captured_73 = _root_.intuit.presentation.Reachability.with_valuation := by rfl

/-- info: 'Intuitif.Shared.agreement_73' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_73

def captured_74
  (self : intuit.query.Query) : Result intuit.model.Model := do
  ok self.model

theorem agreement_74 : captured_74 = _root_.intuit.query.Query.impl.model := by rfl

/-- info: 'Intuitif.Shared.agreement_74' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_74

def captured_75
  (self : intuit.query.Query) : Result intuit.formula.Formula := do
  ok self.formula

theorem agreement_75 : captured_75 = _root_.intuit.query.Query.impl.formula := by rfl

/-- info: 'Intuitif.Shared.agreement_75' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_75

def captured_76
  (self : intuit.query.Query) : Result Std.Usize := do
  ok self.world

theorem agreement_76 : captured_76 = _root_.intuit.query.Query.impl.world := by rfl

/-- info: 'Intuitif.Shared.agreement_76' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_76

def captured_77
  (self : intuit.query.Query) : Result Std.Usize := do
  ok self.cells

theorem agreement_77 : captured_77 = _root_.intuit.query.Query.required_cells := by rfl

/-- info: 'Intuitif.Shared.agreement_77' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_77

def captured_78 (self : intuit.rows.Rows) : Result Std.Usize := do
  ok (Slice.len self.prefixes)

theorem agreement_78 : captured_78 = _root_.intuit.rows.Rows.worlds := by rfl

/-- info: 'Intuitif.Shared.agreement_78' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_78

def captured_79
  (worlds : Std.Usize) (via : Std.Usize) (source : Std.Usize)
  (storage : Slice Bool) (budget : intuit.error.Budget) (target : Std.Usize) :
  Result (ControlFlow ((Slice Bool) × intuit.error.Budget × Std.Usize)
    ((core.result.Result intuit.error.Budget intuit.error.Refusal) × (Slice
    Bool)))
  := do
  if target < worlds
  then
    let r ← intuit.error.Budget.spend budget
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i ← source * worlds
      let i1 ← i + via
      let b ← Slice.index_usize storage i1
      let through ←
        if b
        then
          do
          let i2 ← via * worlds
          let i3 ← i2 + target
          Slice.index_usize storage i3
        else ok false
      let cell ← i + target
      let b1 ← Slice.index_usize storage cell
      let through1 ← if b1
                     then ok true
                     else ok through
      let s ← Slice.update storage cell through1
      let target1 ← target + 1#usize
      ok (cont (s, val, target1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          intuit.error.Budget (core.convert.FromSame intuit.error.Refusal)
          residual
      ok (done (r1, storage))
  else ok (done (core.result.Result.Ok budget, storage))

theorem agreement_79 : captured_79 = _root_.intuit.reachability.close_row_loop.body := by rfl

/-- info: 'Intuitif.Shared.agreement_79' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_79

def captured_80
  (worlds : Std.Usize) (via : Std.Usize) (source : Std.Usize)
  (storage : Slice Bool) (budget : intuit.error.Budget) (target : Std.Usize) :
  Result ((core.result.Result intuit.error.Budget intuit.error.Refusal) ×
    (Slice Bool))
  := do
  loop
    (fun (storage1, budget1, target1) =>
      intuit.reachability.close_row_loop.body worlds via source storage1
      budget1 target1)
    (storage, budget, target)

theorem agreement_80 : captured_80 = _root_.intuit.reachability.close_row_loop := by rfl

/-- info: 'Intuitif.Shared.agreement_80' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_80

def captured_81
  (worlds : Std.Usize) (via : Std.Usize) (source : Std.Usize)
  (storage : Slice Bool) (budget : intuit.error.Budget) :
  Result ((core.result.Result intuit.error.Budget intuit.error.Refusal) ×
    (Slice Bool))
  := do
  intuit.reachability.close_row_loop worlds via source storage budget 0#usize

theorem agreement_81 : captured_81 = _root_.intuit.reachability.close_row := by rfl

/-- info: 'Intuitif.Shared.agreement_81' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_81

def captured_82
  (worlds : Std.Usize) (via : Std.Usize) (storage : Slice Bool)
  (budget : intuit.error.Budget) (source : Std.Usize) :
  Result (ControlFlow ((Slice Bool) × intuit.error.Budget × Std.Usize)
    ((core.result.Result intuit.error.Budget intuit.error.Refusal) × (Slice
    Bool)))
  := do
  if source < worlds
  then
    let r ← intuit.error.Budget.spend budget
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (r1, storage1) ←
        intuit.reachability.close_row worlds via source storage val
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let source1 ← source + 1#usize
        ok (cont (storage1, val1, source1))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            intuit.error.Budget (core.convert.FromSame intuit.error.Refusal)
            residual
        ok (done (r2, storage1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          intuit.error.Budget (core.convert.FromSame intuit.error.Refusal)
          residual
      ok (done (r1, storage))
  else ok (done (core.result.Result.Ok budget, storage))

theorem agreement_82 : captured_82 = _root_.intuit.reachability.close_via_loop.body := by rfl

/-- info: 'Intuitif.Shared.agreement_82' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_82

def captured_83
  (worlds : Std.Usize) (via : Std.Usize) (storage : Slice Bool)
  (budget : intuit.error.Budget) (source : Std.Usize) :
  Result ((core.result.Result intuit.error.Budget intuit.error.Refusal) ×
    (Slice Bool))
  := do
  loop
    (fun (storage1, budget1, source1) =>
      intuit.reachability.close_via_loop.body worlds via storage1 budget1
      source1)
    (storage, budget, source)

theorem agreement_83 : captured_83 = _root_.intuit.reachability.close_via_loop := by rfl

/-- info: 'Intuitif.Shared.agreement_83' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_83

def captured_84
  (worlds : Std.Usize) (via : Std.Usize) (storage : Slice Bool)
  (budget : intuit.error.Budget) :
  Result ((core.result.Result intuit.error.Budget intuit.error.Refusal) ×
    (Slice Bool))
  := do
  intuit.reachability.close_via_loop worlds via storage budget 0#usize

theorem agreement_84 : captured_84 = _root_.intuit.reachability.close_via := by rfl

/-- info: 'Intuitif.Shared.agreement_84' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_84

def captured_85
  (worlds : Std.Usize) (storage : Slice Bool) (budget : intuit.error.Budget)
  (via : Std.Usize) :
  Result (ControlFlow ((Slice Bool) × intuit.error.Budget × Std.Usize)
    ((core.result.Result intuit.error.Budget intuit.error.Refusal) × (Slice
    Bool)))
  := do
  if via < worlds
  then
    let r ← intuit.error.Budget.spend budget
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (r1, storage1) ← intuit.reachability.close_via worlds via storage val
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let via1 ← via + 1#usize
        ok (cont (storage1, val1, via1))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            intuit.error.Budget (core.convert.FromSame intuit.error.Refusal)
            residual
        ok (done (r2, storage1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          intuit.error.Budget (core.convert.FromSame intuit.error.Refusal)
          residual
      ok (done (r1, storage))
  else ok (done (core.result.Result.Ok budget, storage))

theorem agreement_85 : captured_85 = _root_.intuit.reachability.close_loop.body := by rfl

/-- info: 'Intuitif.Shared.agreement_85' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_85

def captured_86
  (worlds : Std.Usize) (storage : Slice Bool) (budget : intuit.error.Budget)
  (via : Std.Usize) :
  Result ((core.result.Result intuit.error.Budget intuit.error.Refusal) ×
    (Slice Bool))
  := do
  loop
    (fun (storage1, budget1, via1) => intuit.reachability.close_loop.body
      worlds storage1 budget1 via1)
    (storage, budget, via)

theorem agreement_86 : captured_86 = _root_.intuit.reachability.close_loop := by rfl

/-- info: 'Intuitif.Shared.agreement_86' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_86

def captured_87
  (worlds : Std.Usize) (storage : Slice Bool) (budget : intuit.error.Budget) :
  Result ((core.result.Result intuit.error.Budget intuit.error.Refusal) ×
    (Slice Bool))
  := do
  intuit.reachability.close_loop worlds storage budget 0#usize

theorem agreement_87 : captured_87 = _root_.intuit.reachability.close := by rfl

/-- info: 'Intuitif.Shared.agreement_87' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_87

def captured_88
  (self : intuit.rows.Rows) (world : Std.Usize) : Result Std.Usize := do
  if world = 0#usize
  then ok 0#usize
  else
    let i ← world - 1#usize
    let rp ← Slice.index_usize self.prefixes i
    ok rp.«end»

theorem agreement_88 : captured_88 = _root_.intuit.rows.Rows.start := by rfl

/-- info: 'Intuitif.Shared.agreement_88' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_88

def captured_89
  (s : Slice intuit.rows.RowPrefix) (s1 : Slice (Option Std.Usize))
  (world : Std.Usize) (storage : Slice Bool) (budget : intuit.error.Budget)
  (slot : Std.Usize) :
  Result (ControlFlow ((Slice Bool) × intuit.error.Budget × Std.Usize)
    ((core.result.Result intuit.error.Budget intuit.error.Refusal) × (Slice
    Bool)))
  := do
  let s2 ← intuit.rows.Rows.impl.prefixes { prefixes := s, entries := s1 }
  let rp ← Slice.index_usize s2 world
  if slot < rp.«end»
  then
    let r ← intuit.error.Budget.spend budget
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s3 ← intuit.rows.Rows.impl.entries { prefixes := s, entries := s1 }
      let entry ← Slice.index_usize s3 slot
      let storage1 ←
        match entry with
        | none => ok storage
        | some target =>
          do
          let i ← intuit.rows.Rows.worlds { prefixes := s, entries := s1 }
          let i1 ← world * i
          let i2 ← i1 + target
          Slice.update storage i2 true
      let slot1 ← slot + 1#usize
      ok (cont (storage1, val, slot1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          intuit.error.Budget (core.convert.FromSame intuit.error.Refusal)
          residual
      ok (done (r1, storage))
  else ok (done (core.result.Result.Ok budget, storage))

theorem agreement_89 : captured_89 = _root_.intuit.reachability.seed_row_loop.body := by rfl

/-- info: 'Intuitif.Shared.agreement_89' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_89

def captured_90
  (s : Slice intuit.rows.RowPrefix) (s1 : Slice (Option Std.Usize))
  (world : Std.Usize) (storage : Slice Bool) (budget : intuit.error.Budget)
  (slot : Std.Usize) :
  Result ((core.result.Result intuit.error.Budget intuit.error.Refusal) ×
    (Slice Bool))
  := do
  loop
    (fun (storage1, budget1, slot1) => intuit.reachability.seed_row_loop.body s
      s1 world storage1 budget1 slot1)
    (storage, budget, slot)

theorem agreement_90 : captured_90 = _root_.intuit.reachability.seed_row_loop := by rfl

/-- info: 'Intuitif.Shared.agreement_90' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_90

def captured_91
  (input : intuit.rows.Rows) (world : Std.Usize) (storage : Slice Bool)
  (budget : intuit.error.Budget) :
  Result ((core.result.Result intuit.error.Budget intuit.error.Refusal) ×
    (Slice Bool))
  := do
  let slot ← intuit.rows.Rows.start input world
  intuit.reachability.seed_row_loop input.prefixes input.entries world storage
    budget slot

theorem agreement_91 : captured_91 = _root_.intuit.reachability.seed_row := by rfl

/-- info: 'Intuitif.Shared.agreement_91' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_91

def captured_92
  (s : Slice intuit.rows.RowPrefix) (s1 : Slice (Option Std.Usize))
  (storage : Slice Bool) (budget : intuit.error.Budget) (world : Std.Usize) :
  Result (ControlFlow ((Slice Bool) × intuit.error.Budget × Std.Usize)
    ((core.result.Result intuit.error.Budget intuit.error.Refusal) × (Slice
    Bool)))
  := do
  let i ← intuit.rows.Rows.worlds { prefixes := s, entries := s1 }
  if world < i
  then
    let r ← intuit.error.Budget.spend budget
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i1 ← world * i
      let i2 ← i1 + world
      let storage1 ← Slice.update storage i2 true
      let (r1, storage2) ←
        intuit.reachability.seed_row { prefixes := s, entries := s1 } world
          storage1 val
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let world1 ← world + 1#usize
        ok (cont (storage2, val1, world1))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            intuit.error.Budget (core.convert.FromSame intuit.error.Refusal)
            residual
        ok (done (r2, storage2))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          intuit.error.Budget (core.convert.FromSame intuit.error.Refusal)
          residual
      ok (done (r1, storage))
  else ok (done (core.result.Result.Ok budget, storage))

theorem agreement_92 : captured_92 = _root_.intuit.reachability.seed_loop.body := by rfl

/-- info: 'Intuitif.Shared.agreement_92' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_92

def captured_93
  (s : Slice intuit.rows.RowPrefix) (s1 : Slice (Option Std.Usize))
  (storage : Slice Bool) (budget : intuit.error.Budget) (world : Std.Usize) :
  Result ((core.result.Result intuit.error.Budget intuit.error.Refusal) ×
    (Slice Bool))
  := do
  loop
    (fun (storage1, budget1, world1) => intuit.reachability.seed_loop.body s s1
      storage1 budget1 world1)
    (storage, budget, world)

theorem agreement_93 : captured_93 = _root_.intuit.reachability.seed_loop := by rfl

/-- info: 'Intuitif.Shared.agreement_93' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_93

def captured_94
  (input : intuit.rows.Rows) (storage : Slice Bool)
  (budget : intuit.error.Budget) :
  Result ((core.result.Result intuit.error.Budget intuit.error.Refusal) ×
    (Slice Bool))
  := do
  intuit.reachability.seed_loop input.prefixes input.entries storage budget
    0#usize

theorem agreement_94 : captured_94 = _root_.intuit.reachability.seed := by rfl

/-- info: 'Intuitif.Shared.agreement_94' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_94

def captured_95
  (s : Slice intuit.rows.RowPrefix) (s1 : Slice (Option Std.Usize))
  (cells : Std.Usize) (storage : Slice Bool) (budget : intuit.error.Budget)
  (cell : Std.Usize) :
  Result (ControlFlow ((Slice Bool) × intuit.error.Budget × Std.Usize)
    ((core.result.Result intuit.error.Budget intuit.error.Refusal) × (Slice
    Bool)))
  := do
  if cell < cells
  then
    let r ← intuit.error.Budget.spend budget
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s2 ← Slice.update storage cell false
      let cell1 ← cell + 1#usize
      ok (cont (s2, val, cell1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          intuit.error.Budget (core.convert.FromSame intuit.error.Refusal)
          residual
      ok (done (r1, storage))
  else
    let (r, storage1) ←
      intuit.reachability.seed { prefixes := s, entries := s1 } storage budget
    ok (done (r, storage1))

theorem agreement_95 : captured_95 = _root_.intuit.reachability.initialize_loop.body := by rfl

/-- info: 'Intuitif.Shared.agreement_95' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_95

def captured_96
  (s : Slice intuit.rows.RowPrefix) (s1 : Slice (Option Std.Usize))
  (storage : Slice Bool) (cells : Std.Usize) (budget : intuit.error.Budget)
  (cell : Std.Usize) :
  Result ((core.result.Result intuit.error.Budget intuit.error.Refusal) ×
    (Slice Bool))
  := do
  loop
    (fun (storage1, budget1, cell1) => intuit.reachability.initialize_loop.body
      s s1 cells storage1 budget1 cell1)
    (storage, budget, cell)

theorem agreement_96 : captured_96 = _root_.intuit.reachability.initialize_loop := by rfl

/-- info: 'Intuitif.Shared.agreement_96' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_96

def captured_97
  (input : intuit.rows.Rows) (storage : Slice Bool) (cells : Std.Usize)
  (budget : intuit.error.Budget) :
  Result ((core.result.Result intuit.error.Budget intuit.error.Refusal) ×
    (Slice Bool))
  := do
  intuit.reachability.initialize_loop input.prefixes input.entries storage
    cells budget 0#usize

theorem agreement_97 : captured_97 = _root_.intuit.reachability.initialize := by rfl

/-- info: 'Intuitif.Shared.agreement_97' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_97

def captured_98
  (self : intuit.rows.Rows) (storage : Slice Bool)
  (limits : intuit.error.Limits) :
  Result ((core.result.Result intuit.reachability.Reachability
    intuit.error.Refusal) × (Slice Bool))
  := do
  let i ← intuit.rows.Rows.worlds self
  let r ← intuit.error.bound i limits.worlds intuit.error.LimitKind.Worlds
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let s ← intuit.rows.Rows.impl.entries self
    let i1 := Slice.len s
    let r1 ← intuit.error.bound i1 limits.cells intuit.error.LimitKind.Cells
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let r2 ← intuit.error.product i i limits.cells
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let i2 := Slice.len storage
        if i2 < val
        then
          let i3 := Slice.len storage
          ok (core.result.Result.Err (intuit.error.Refusal.Storage val i3),
            storage)
        else
          let (r3, storage1) ←
            intuit.reachability.initialize self storage val
              { remaining := limits.work }
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let (r4, storage2) ← intuit.reachability.close i storage1 val1
            let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
            match cf4 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              let s1 ←
                core.slice.index.Slice.index
                  (core.slice.index.SliceIndexRangeToUsizeSlice Bool) storage2
                  { «end» := val }
              ok (core.result.Result.Ok
                { rows := self, frame := { worlds := i, access := s1 } },
                storage2)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r5 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  intuit.reachability.Reachability (core.convert.FromSame
                  intuit.error.Refusal) residual
              ok (r5, storage2)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r4 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                intuit.reachability.Reachability (core.convert.FromSame
                intuit.error.Refusal) residual
            ok (r4, storage1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            intuit.reachability.Reachability (core.convert.FromSame
            intuit.error.Refusal) residual
        ok (r3, storage)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          intuit.reachability.Reachability (core.convert.FromSame
          intuit.error.Refusal) residual
      ok (r2, storage)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        intuit.reachability.Reachability (core.convert.FromSame
        intuit.error.Refusal) residual
    ok (r1, storage)

theorem agreement_98 : captured_98 = _root_.intuit.reachability.Rows.reachability := by rfl

/-- info: 'Intuitif.Shared.agreement_98' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_98

def captured_99
  (s : Slice intuit.rows.RowPrefix) (s1 : Slice (Option Std.Usize))
  (i : Std.Usize) (s2 : Slice Bool) (world : Std.Usize)
  (budget : intuit.error.Budget) (closed : Bool) (future : Std.Usize) :
  Result (ControlFlow (intuit.error.Budget × Bool × Std.Usize)
    (core.result.Result Bool intuit.error.Refusal))
  := do
  let i1 ← intuit.rows.Rows.worlds { prefixes := s, entries := s1 }
  if future < i1
  then
    let r ← intuit.error.Budget.spend budget
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let b ←
        intuit.frame.Frame.relates { worlds := i, access := s2 } world future
      let closed1 ←
        if b
        then
          do
          let s3 ←
            intuit.rows.Rows.impl.prefixes { prefixes := s, entries := s1 }
          let rp ← Slice.index_usize s3 future
          if rp.exhausted
          then ok closed
          else ok false
        else ok closed
      let future1 ← future + 1#usize
      ok (cont (val, closed1, future1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Bool (core.convert.FromSame intuit.error.Refusal) residual
      ok (done r1)
  else ok (done (core.result.Result.Ok closed))

theorem agreement_99 : captured_99 = _root_.intuit.reachability.cone_closed_loop.body := by rfl

/-- info: 'Intuitif.Shared.agreement_99' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_99

def captured_100
  (s : Slice intuit.rows.RowPrefix) (s1 : Slice (Option Std.Usize))
  (i : Std.Usize) (s2 : Slice Bool) (world : Std.Usize)
  (budget : intuit.error.Budget) (closed : Bool) (future : Std.Usize) :
  Result (core.result.Result Bool intuit.error.Refusal)
  := do
  loop
    (fun (budget1, closed1, future1) =>
      intuit.reachability.cone_closed_loop.body s s1 i s2 world budget1 closed1
      future1)
    (budget, closed, future)

theorem agreement_100 : captured_100 = _root_.intuit.reachability.cone_closed_loop := by rfl

/-- info: 'Intuitif.Shared.agreement_100' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_100

def captured_101
  (closure : intuit.reachability.Reachability) (world : Std.Usize)
  (budget : intuit.error.Budget) :
  Result (core.result.Result Bool intuit.error.Refusal)
  := do
  intuit.reachability.cone_closed_loop closure.rows.prefixes
    closure.rows.entries closure.frame.worlds closure.frame.access world budget
    true 0#usize

theorem agreement_101 : captured_101 = _root_.intuit.reachability.cone_closed := by rfl

/-- info: 'Intuitif.Shared.agreement_101' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_101

def captured_102
  (self : intuit.reachability.Reachability) (world : Std.Usize)
  (limits : intuit.error.Limits) :
  Result (core.result.Result (Option intuit.reachability.ClosedCone)
    intuit.error.Error)
  := do
  let i ← intuit.rows.Rows.worlds self.rows
  if world >= i
  then
    let e ←
      core.convert.IntoFrom.into
        intuit.error.Error.Insts.CoreConvertFromRejection
        (intuit.error.Rejection.World world)
    ok (core.result.Result.Err e)
  else
    let r ← intuit.error.bound i limits.worlds intuit.error.LimitKind.Worlds
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let s ← intuit.rows.Rows.impl.entries self.rows
      let i1 := Slice.len s
      let r1 ← intuit.error.bound i1 limits.cells intuit.error.LimitKind.Cells
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let s1 ← intuit.frame.Frame.accessibility self.frame
        let i2 := Slice.len s1
        let r2 ←
          intuit.error.bound i2 limits.cells intuit.error.LimitKind.Cells
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let r3 ←
            intuit.reachability.cone_closed self world
              { remaining := limits.work }
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val =>
            if val
            then
              ok (core.result.Result.Ok (some { reachability := self, world }))
            else ok (core.result.Result.Ok none)
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (Option intuit.reachability.ClosedCone)
              intuit.error.Error.Insts.CoreConvertFromRefusal residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (Option intuit.reachability.ClosedCone)
            intuit.error.Error.Insts.CoreConvertFromRefusal residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Option intuit.reachability.ClosedCone)
          intuit.error.Error.Insts.CoreConvertFromRefusal residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Option intuit.reachability.ClosedCone)
        intuit.error.Error.Insts.CoreConvertFromRefusal residual

theorem agreement_102 : captured_102 = _root_.intuit.reachability.Reachability.closed_cone := by rfl

/-- info: 'Intuitif.Shared.agreement_102' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_102

def captured_103
  (self : intuit.rows.Rows) (slot : Std.Usize) (entry : Option Std.Usize) :
  Result (core.result.Result Unit intuit.error.Error)
  := do
  match entry with
  | none => ok (core.result.Result.Ok ())
  | some target =>
    let i := Slice.len self.prefixes
    if target >= i
    then
      ok (core.result.Result.Err (intuit.error.Error.Rejected
        (intuit.error.Rejection.SlotTarget slot target)))
    else ok (core.result.Result.Ok ())

theorem agreement_103 : captured_103 = _root_.intuit.rows.Rows.check_slot := by rfl

/-- info: 'Intuitif.Shared.agreement_103' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_103

def captured_104
  (s : Slice intuit.rows.RowPrefix) (s1 : Slice (Option Std.Usize))
  (budget : intuit.error.Budget) (slot : Std.Usize) :
  Result (ControlFlow (intuit.error.Budget × Std.Usize) (core.result.Result
    intuit.error.Budget intuit.error.Error))
  := do
  let i := Slice.len s1
  if slot < i
  then
    let r ← intuit.error.Budget.spend budget
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let o ← Slice.index_usize s1 slot
      let r1 ←
        intuit.rows.Rows.check_slot { prefixes := s, entries := s1 } slot o
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let slot1 ← slot + 1#usize
        ok (cont (val, slot1))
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

theorem agreement_104 : captured_104 = _root_.intuit.rows.Rows.check_targets_loop.body := by rfl

/-- info: 'Intuitif.Shared.agreement_104' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_104

def captured_105
  (s : Slice intuit.rows.RowPrefix) (s1 : Slice (Option Std.Usize))
  (budget : intuit.error.Budget) (slot : Std.Usize) :
  Result (core.result.Result intuit.error.Budget intuit.error.Error)
  := do
  loop
    (fun (budget1, slot1) => intuit.rows.Rows.check_targets_loop.body s s1
      budget1 slot1)
    (budget, slot)

theorem agreement_105 : captured_105 = _root_.intuit.rows.Rows.check_targets_loop := by rfl

/-- info: 'Intuitif.Shared.agreement_105' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_105

def captured_106
  (self : intuit.rows.Rows) (budget : intuit.error.Budget) :
  Result (core.result.Result intuit.error.Budget intuit.error.Error)
  := do
  intuit.rows.Rows.check_targets_loop self.prefixes self.entries budget 0#usize

theorem agreement_106 : captured_106 = _root_.intuit.rows.Rows.check_targets := by rfl

/-- info: 'Intuitif.Shared.agreement_106' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_106

def captured_107
  (s : Slice intuit.rows.RowPrefix) (s1 : Slice (Option Std.Usize))
  (budget : intuit.error.Budget) (world : Std.Usize) :
  Result (ControlFlow (intuit.error.Budget × Std.Usize) (core.result.Result
    intuit.error.Budget intuit.error.Error))
  := do
  let i := Slice.len s
  if world < i
  then
    let r ← intuit.error.Budget.spend budget
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let start ← intuit.rows.Rows.start { prefixes := s, entries := s1 } world
      let rp ← Slice.index_usize s world
      if rp.«end» < start
      then
        let i1 := Slice.len s1
        ok (done (core.result.Result.Err (intuit.error.Error.Rejected
          (intuit.error.Rejection.RowEnd world start rp.«end» i1))))
      else
        let i1 := Slice.len s1
        if rp.«end» > i1
        then
          let i2 := Slice.len s1
          ok (done (core.result.Result.Err (intuit.error.Error.Rejected
            (intuit.error.Rejection.RowEnd world start rp.«end» i2))))
        else let world1 ← world + 1#usize
             ok (cont (val, world1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          intuit.error.Budget intuit.error.Error.Insts.CoreConvertFromRefusal
          residual
      ok (done r1)
  else ok (done (core.result.Result.Ok budget))

theorem agreement_107 : captured_107 = _root_.intuit.rows.Rows.check_prefixes_loop.body := by rfl

/-- info: 'Intuitif.Shared.agreement_107' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_107

def captured_108
  (s : Slice intuit.rows.RowPrefix) (s1 : Slice (Option Std.Usize))
  (budget : intuit.error.Budget) (world : Std.Usize) :
  Result (core.result.Result intuit.error.Budget intuit.error.Error)
  := do
  loop
    (fun (budget1, world1) => intuit.rows.Rows.check_prefixes_loop.body s s1
      budget1 world1)
    (budget, world)

theorem agreement_108 : captured_108 = _root_.intuit.rows.Rows.check_prefixes_loop := by rfl

/-- info: 'Intuitif.Shared.agreement_108' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_108

def captured_109
  (self : intuit.rows.Rows) (budget : intuit.error.Budget) :
  Result (core.result.Result intuit.error.Budget intuit.error.Error)
  := do
  intuit.rows.Rows.check_prefixes_loop self.prefixes self.entries budget
    0#usize

theorem agreement_109 : captured_109 = _root_.intuit.rows.Rows.check_prefixes := by rfl

/-- info: 'Intuitif.Shared.agreement_109' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_109

def captured_110
  (self : intuit.rows.Rows) (budget : intuit.error.Budget) :
  Result (core.result.Result Unit intuit.error.Error)
  := do
  let r ← intuit.rows.Rows.check_prefixes self budget
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i := Slice.len self.prefixes
    let end1 ← intuit.rows.Rows.start self i
    let i1 := Slice.len self.entries
    if end1 != i1
    then
      let i2 := Slice.len self.entries
      ok (core.result.Result.Err (intuit.error.Error.Rejected
        (intuit.error.Rejection.RowTail end1 i2)))
    else
      let r1 ← intuit.rows.Rows.check_targets self val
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

theorem agreement_110 : captured_110 = _root_.intuit.rows.Rows.check := by rfl

/-- info: 'Intuitif.Shared.agreement_110' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_110

def captured_111
  (prefixes : Slice intuit.rows.RowPrefix) (entries : Slice (Option Std.Usize))
  (limits : intuit.error.Limits) :
  Result (core.result.Result intuit.rows.Rows intuit.error.Error)
  := do
  let i := Slice.len prefixes
  let r ← intuit.error.bound i limits.worlds intuit.error.LimitKind.Worlds
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i1 := Slice.len entries
    let r1 ← intuit.error.bound i1 limits.cells intuit.error.LimitKind.Cells
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let r2 ←
        intuit.rows.Rows.check { prefixes, entries }
          { remaining := limits.work }
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        ok (core.result.Result.Ok { prefixes, entries })
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          intuit.rows.Rows (core.convert.FromSame intuit.error.Error) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        intuit.rows.Rows intuit.error.Error.Insts.CoreConvertFromRefusal
        residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      intuit.rows.Rows intuit.error.Error.Insts.CoreConvertFromRefusal residual

theorem agreement_111 : captured_111 = _root_.intuit.rows.Rows.new := by rfl

/-- info: 'Intuitif.Shared.agreement_111' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_111

def captured_112
  (refusal : intuit.error.Refusal) :
  Result intuit.transport.TransportError
  := do
  ok (intuit.transport.TransportError.Refused refusal)

theorem agreement_112 : captured_112 = _root_.intuit.transport.TransportError.Insts.CoreConvertFromRefusal.from := by rfl

/-- info: 'Intuitif.Shared.agreement_112' does not depend on any axioms -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_112

def captured_113 :
  core.convert.From intuit.transport.TransportError intuit.error.Refusal := {
  «from» := intuit.transport.TransportError.Insts.CoreConvertFromRefusal.from
}

theorem agreement_113 : captured_113 = _root_.intuit.transport.TransportError.Insts.CoreConvertFromRefusal := by rfl

/-- info: 'Intuitif.Shared.agreement_113' does not depend on any axioms -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_113

def captured_114
  (failure : intuit.error.Error) : Result intuit.transport.TransportError := do
  match failure with
  | intuit.error.Error.Rejected rejection =>
    ok (intuit.transport.TransportError.Rejected
      (intuit.transport.TransportRejection.Query rejection))
  | intuit.error.Error.Refused refusal =>
    ok (intuit.transport.TransportError.Refused refusal)

theorem agreement_114 : captured_114 = _root_.intuit.transport.TransportError.Insts.CoreConvertFromError.from := by rfl

/-- info: 'Intuitif.Shared.agreement_114' does not depend on any axioms -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_114

def captured_115 :
  core.convert.From intuit.transport.TransportError intuit.error.Error := {
  «from» := intuit.transport.TransportError.Insts.CoreConvertFromError.from
}

theorem agreement_115 : captured_115 = _root_.intuit.transport.TransportError.Insts.CoreConvertFromError := by rfl

/-- info: 'Intuitif.Shared.agreement_115' does not depend on any axioms -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_115

def captured_116
  (origin : intuit.query.Query) (target : intuit.model.Model)
  (mapping : Slice Std.Usize) (limits : intuit.error.Limits) :
  Result (core.result.Result Unit intuit.transport.TransportError)
  := do
  let source ← intuit.query.Query.impl.model origin
  let i := Slice.len mapping
  if i != source.frame.worlds
  then
    let i1 := Slice.len mapping
    ok (core.result.Result.Err (intuit.transport.TransportError.Rejected
      (intuit.transport.TransportRejection.Length source.frame.worlds i1)))
  else
    let r ←
      intuit.error.bound source.frame.worlds limits.worlds
        intuit.error.LimitKind.Worlds
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let r1 ←
        intuit.error.bound target.frame.worlds limits.worlds
          intuit.error.LimitKind.Worlds
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let r2 ←
          intuit.error.bound source.atoms limits.atoms
            intuit.error.LimitKind.Atoms
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let f ← intuit.query.Query.impl.formula origin
          let i1 := Slice.len f.nodes
          let r3 ←
            intuit.error.bound i1 limits.nodes intuit.error.LimitKind.Nodes
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let i2 := Slice.len source.frame.access
            let r4 ←
              intuit.error.bound i2 limits.cells intuit.error.LimitKind.Cells
            let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
            match cf4 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              let i3 := Slice.len target.frame.access
              let r5 ←
                intuit.error.bound i3 limits.cells intuit.error.LimitKind.Cells
              let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
              match cf5 with
              | core.ops.control_flow.ControlFlow.Continue _ =>
                let i4 := Slice.len source.values
                let r6 ←
                  intuit.error.bound i4 limits.cells
                    intuit.error.LimitKind.Cells
                let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r6
                match cf6 with
                | core.ops.control_flow.ControlFlow.Continue _ =>
                  let i5 := Slice.len target.values
                  let r7 ←
                    intuit.error.bound i5 limits.cells
                      intuit.error.LimitKind.Cells
                  let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r7
                  match cf7 with
                  | core.ops.control_flow.ControlFlow.Continue _ =>
                    let i6 := Slice.len mapping
                    let r8 ←
                      intuit.error.bound i6 limits.cells
                        intuit.error.LimitKind.Cells
                    let cf8 ← core.result.Result.Insts.CoreOpsTry.branch r8
                    match cf8 with
                    | core.ops.control_flow.ControlFlow.Continue _ =>
                      ok (core.result.Result.Ok ())
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                        Unit
                        intuit.transport.TransportError.Insts.CoreConvertFromRefusal
                        residual
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      Unit
                      intuit.transport.TransportError.Insts.CoreConvertFromRefusal
                      residual
                | core.ops.control_flow.ControlFlow.Break residual =>
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    Unit
                    intuit.transport.TransportError.Insts.CoreConvertFromRefusal
                    residual
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  Unit
                  intuit.transport.TransportError.Insts.CoreConvertFromRefusal
                  residual
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                Unit
                intuit.transport.TransportError.Insts.CoreConvertFromRefusal
                residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Unit intuit.transport.TransportError.Insts.CoreConvertFromRefusal
              residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit intuit.transport.TransportError.Insts.CoreConvertFromRefusal
            residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit intuit.transport.TransportError.Insts.CoreConvertFromRefusal
          residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit intuit.transport.TransportError.Insts.CoreConvertFromRefusal
        residual

theorem agreement_116 : captured_116 = _root_.intuit.transport.preflight := by rfl

/-- info: 'Intuitif.Shared.agreement_116' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_116

def captured_117
  (i : Std.Usize) (s : Slice Bool) (s1 : Slice Std.Usize) (source : Std.Usize)
  (target : Std.Usize) (budget : intuit.error.Budget) (found : Bool)
  (candidate : Std.Usize) :
  Result (ControlFlow (intuit.error.Budget × Bool × Std.Usize)
    (core.result.Result (Bool × intuit.error.Budget)
    intuit.transport.TransportError))
  := do
  if candidate < i
  then
    let r ← intuit.error.Budget.spend budget
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let b ←
        intuit.frame.Frame.relates { worlds := i, access := s } source
          candidate
      let found1 ←
        if b
        then
          do
          let i1 ← Slice.index_usize s1 candidate
          if i1 = target
          then ok true
          else ok found
        else ok found
      let candidate1 ← candidate + 1#usize
      ok (cont (val, found1, candidate1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Bool × intuit.error.Budget)
          intuit.transport.TransportError.Insts.CoreConvertFromRefusal residual
      ok (done r1)
  else ok (done (core.result.Result.Ok (found, budget)))

theorem agreement_117 : captured_117 = _root_.intuit.transport.ModelMap.find_lift_loop.body := by rfl

/-- info: 'Intuitif.Shared.agreement_117' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_117

def captured_118
  (i : Std.Usize) (s : Slice Bool) (s1 : Slice Std.Usize) (source : Std.Usize)
  (target : Std.Usize) (budget : intuit.error.Budget) (found : Bool)
  (candidate : Std.Usize) :
  Result (core.result.Result (Bool × intuit.error.Budget)
    intuit.transport.TransportError)
  := do
  loop
    (fun (budget1, found1, candidate1) =>
      intuit.transport.ModelMap.find_lift_loop.body i s s1 source target
      budget1 found1 candidate1)
    (budget, found, candidate)

theorem agreement_118 : captured_118 = _root_.intuit.transport.ModelMap.find_lift_loop := by rfl

/-- info: 'Intuitif.Shared.agreement_118' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_118

def captured_119
  (self : intuit.transport.ModelMap) (source : Std.Usize) (target : Std.Usize)
  (budget : intuit.error.Budget) :
  Result (core.result.Result (Bool × intuit.error.Budget)
    intuit.transport.TransportError)
  := do
  intuit.transport.ModelMap.find_lift_loop self.source.frame.worlds
    self.source.frame.access self.mapping source target budget false 0#usize

theorem agreement_119 : captured_119 = _root_.intuit.transport.ModelMap.find_lift := by rfl

/-- info: 'Intuitif.Shared.agreement_119' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_119

def captured_120
  (i : Std.Usize) (s : Slice Bool) (i1 : Std.Usize) (s1 : Slice Bool)
  (i2 : Std.Usize) (s2 : Slice Bool) (i3 : Std.Usize) (s3 : Slice Bool)
  (s4 : Slice Std.Usize) (source : Std.Usize) (budget : intuit.error.Budget)
  (target : Std.Usize) :
  Result (ControlFlow (intuit.error.Budget × Std.Usize) (core.result.Result
    intuit.error.Budget intuit.transport.TransportError))
  := do
  if target < i2
  then
    let r ← intuit.error.Budget.spend budget
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let r1 ←
        intuit.transport.ModelMap.find_lift
          {
            source :=
              {
                frame := { worlds := i, access := s },
                atoms := i1,
                values := s1
              },
            target :=
              {
                frame := { worlds := i2, access := s2 },
                atoms := i3,
                values := s3
              },
            mapping := s4
          } source target val
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (found, remaining) := val1
        let i4 ← Slice.index_usize s4 source
        let b ←
          intuit.frame.Frame.relates { worlds := i2, access := s2 } i4 target
        if b
        then
          if found
          then let target1 ← target + 1#usize
               ok (cont (remaining, target1))
          else
            ok (done (core.result.Result.Err
              (intuit.transport.TransportError.Rejected
              (intuit.transport.TransportRejection.FutureLift source target))))
        else let target1 ← target + 1#usize
             ok (cont (remaining, target1))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            intuit.error.Budget (core.convert.FromSame
            intuit.transport.TransportError) residual
        ok (done r2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          intuit.error.Budget
          intuit.transport.TransportError.Insts.CoreConvertFromRefusal residual
      ok (done r1)
  else ok (done (core.result.Result.Ok budget))

theorem agreement_120 : captured_120 = _root_.intuit.transport.ModelMap.check_futures_loop.body := by rfl

/-- info: 'Intuitif.Shared.agreement_120' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_120

def captured_121
  (i : Std.Usize) (s : Slice Bool) (i1 : Std.Usize) (s1 : Slice Bool)
  (i2 : Std.Usize) (s2 : Slice Bool) (i3 : Std.Usize) (s3 : Slice Bool)
  (s4 : Slice Std.Usize) (source : Std.Usize) (budget : intuit.error.Budget)
  (target : Std.Usize) :
  Result (core.result.Result intuit.error.Budget
    intuit.transport.TransportError)
  := do
  loop
    (fun (budget1, target1) =>
      intuit.transport.ModelMap.check_futures_loop.body i s i1 s1 i2 s2 i3 s3
      s4 source budget1 target1)
    (budget, target)

theorem agreement_121 : captured_121 = _root_.intuit.transport.ModelMap.check_futures_loop := by rfl

/-- info: 'Intuitif.Shared.agreement_121' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_121

def captured_122
  (self : intuit.transport.ModelMap) (source : Std.Usize)
  (budget : intuit.error.Budget) :
  Result (core.result.Result intuit.error.Budget
    intuit.transport.TransportError)
  := do
  intuit.transport.ModelMap.check_futures_loop self.source.frame.worlds
    self.source.frame.access self.source.atoms self.source.values
    self.target.frame.worlds self.target.frame.access self.target.atoms
    self.target.values self.mapping source budget 0#usize

theorem agreement_122 : captured_122 = _root_.intuit.transport.ModelMap.check_futures := by rfl

/-- info: 'Intuitif.Shared.agreement_122' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_122

def captured_123
  (i : Std.Usize) (s : Slice Bool) (i1 : Std.Usize) (s1 : Slice Bool)
  (s2 : Slice Std.Usize) (source : Std.Usize) (budget : intuit.error.Budget)
  (future : Std.Usize) :
  Result (ControlFlow (intuit.error.Budget × Std.Usize) (core.result.Result
    intuit.error.Budget intuit.transport.TransportError))
  := do
  if future < i
  then
    let r ← intuit.error.Budget.spend budget
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let b ←
        intuit.frame.Frame.relates { worlds := i, access := s } source future
      if b
      then
        let i2 ← Slice.index_usize s2 source
        let i3 ← Slice.index_usize s2 future
        let b1 ←
          intuit.frame.Frame.relates { worlds := i1, access := s1 } i2 i3
        if b1
        then let future1 ← future + 1#usize
             ok (cont (val, future1))
        else
          ok (done (core.result.Result.Err
            (intuit.transport.TransportError.Rejected
            (intuit.transport.TransportRejection.Monotonicity source future))))
      else let future1 ← future + 1#usize
           ok (cont (val, future1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          intuit.error.Budget
          intuit.transport.TransportError.Insts.CoreConvertFromRefusal residual
      ok (done r1)
  else ok (done (core.result.Result.Ok budget))

theorem agreement_123 : captured_123 = _root_.intuit.transport.ModelMap.check_order_loop.body := by rfl

/-- info: 'Intuitif.Shared.agreement_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_123

def captured_124
  (i : Std.Usize) (s : Slice Bool) (i1 : Std.Usize) (s1 : Slice Bool)
  (s2 : Slice Std.Usize) (source : Std.Usize) (budget : intuit.error.Budget)
  (future : Std.Usize) :
  Result (core.result.Result intuit.error.Budget
    intuit.transport.TransportError)
  := do
  loop
    (fun (budget1, future1) => intuit.transport.ModelMap.check_order_loop.body
      i s i1 s1 s2 source budget1 future1)
    (budget, future)

theorem agreement_124 : captured_124 = _root_.intuit.transport.ModelMap.check_order_loop := by rfl

/-- info: 'Intuitif.Shared.agreement_124' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_124

def captured_125
  (self : intuit.transport.ModelMap) (source : Std.Usize)
  (budget : intuit.error.Budget) :
  Result (core.result.Result intuit.error.Budget
    intuit.transport.TransportError)
  := do
  intuit.transport.ModelMap.check_order_loop self.source.frame.worlds
    self.source.frame.access self.target.frame.worlds self.target.frame.access
    self.mapping source budget 0#usize

theorem agreement_125 : captured_125 = _root_.intuit.transport.ModelMap.check_order := by rfl

/-- info: 'Intuitif.Shared.agreement_125' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_125

def captured_126
  (i : Std.Usize) (s : Slice Bool) (i1 : Std.Usize) (s1 : Slice Bool)
  (i2 : Std.Usize) (s2 : Slice Bool) (i3 : Std.Usize) (s3 : Slice Bool)
  (s4 : Slice Std.Usize) (source : Std.Usize) (budget : intuit.error.Budget)
  (atom : Std.Usize) :
  Result (ControlFlow (intuit.error.Budget × Std.Usize) (core.result.Result
    intuit.error.Budget intuit.transport.TransportError))
  := do
  if atom < i1
  then
    let r ← intuit.error.Budget.spend budget
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let b ←
        intuit.model.Model.value
          { frame := { worlds := i, access := s }, atoms := i1, values := s1 }
          source atom
      let i4 ← Slice.index_usize s4 source
      let b1 ←
        intuit.model.Model.value
          { frame := { worlds := i2, access := s2 }, atoms := i3, values := s3
          } i4 atom
      if b != b1
      then
        ok (done (core.result.Result.Err
          (intuit.transport.TransportError.Rejected
          (intuit.transport.TransportRejection.AtomAgreement source atom))))
      else let atom1 ← atom + 1#usize
           ok (cont (val, atom1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          intuit.error.Budget
          intuit.transport.TransportError.Insts.CoreConvertFromRefusal residual
      ok (done r1)
  else ok (done (core.result.Result.Ok budget))

theorem agreement_126 : captured_126 = _root_.intuit.transport.ModelMap.check_atoms_loop.body := by rfl

/-- info: 'Intuitif.Shared.agreement_126' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_126

def captured_127
  (i : Std.Usize) (s : Slice Bool) (i1 : Std.Usize) (s1 : Slice Bool)
  (i2 : Std.Usize) (s2 : Slice Bool) (i3 : Std.Usize) (s3 : Slice Bool)
  (s4 : Slice Std.Usize) (source : Std.Usize) (budget : intuit.error.Budget)
  (atom : Std.Usize) :
  Result (core.result.Result intuit.error.Budget
    intuit.transport.TransportError)
  := do
  loop
    (fun (budget1, atom1) => intuit.transport.ModelMap.check_atoms_loop.body i
      s i1 s1 i2 s2 i3 s3 s4 source budget1 atom1)
    (budget, atom)

theorem agreement_127 : captured_127 = _root_.intuit.transport.ModelMap.check_atoms_loop := by rfl

/-- info: 'Intuitif.Shared.agreement_127' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_127

def captured_128
  (self : intuit.transport.ModelMap) (source : Std.Usize)
  (budget : intuit.error.Budget) :
  Result (core.result.Result intuit.error.Budget
    intuit.transport.TransportError)
  := do
  intuit.transport.ModelMap.check_atoms_loop self.source.frame.worlds
    self.source.frame.access self.source.atoms self.source.values
    self.target.frame.worlds self.target.frame.access self.target.atoms
    self.target.values self.mapping source budget 0#usize

theorem agreement_128 : captured_128 = _root_.intuit.transport.ModelMap.check_atoms := by rfl

/-- info: 'Intuitif.Shared.agreement_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_128

def captured_129
  (i : Std.Usize) (s : Slice Bool) (i1 : Std.Usize) (s1 : Slice Bool)
  (i2 : Std.Usize) (s2 : Slice Bool) (i3 : Std.Usize) (s3 : Slice Bool)
  (s4 : Slice Std.Usize) (budget : intuit.error.Budget) (source : Std.Usize) :
  Result (ControlFlow (intuit.error.Budget × Std.Usize) (core.result.Result
    intuit.error.Budget intuit.transport.TransportError))
  := do
  if source < i
  then
    let r ← intuit.error.Budget.spend budget
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let r1 ←
        intuit.transport.ModelMap.check_atoms
          {
            source :=
              {
                frame := { worlds := i, access := s },
                atoms := i1,
                values := s1
              },
            target :=
              {
                frame := { worlds := i2, access := s2 },
                atoms := i3,
                values := s3
              },
            mapping := s4
          } source val
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let r2 ←
          intuit.transport.ModelMap.check_order
            {
              source :=
                {
                  frame := { worlds := i, access := s },
                  atoms := i1,
                  values := s1
                },
              target :=
                {
                  frame := { worlds := i2, access := s2 },
                  atoms := i3,
                  values := s3
                },
              mapping := s4
            } source val1
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let r3 ←
            intuit.transport.ModelMap.check_futures
              {
                source :=
                  {
                    frame := { worlds := i, access := s },
                    atoms := i1,
                    values := s1
                  },
                target :=
                  {
                    frame := { worlds := i2, access := s2 },
                    atoms := i3,
                    values := s3
                  },
                mapping := s4
              } source val2
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val3 =>
            let source1 ← source + 1#usize
            ok (cont (val3, source1))
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r4 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                intuit.error.Budget (core.convert.FromSame
                intuit.transport.TransportError) residual
            ok (done r4)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              intuit.error.Budget (core.convert.FromSame
              intuit.transport.TransportError) residual
          ok (done r3)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            intuit.error.Budget (core.convert.FromSame
            intuit.transport.TransportError) residual
        ok (done r2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          intuit.error.Budget
          intuit.transport.TransportError.Insts.CoreConvertFromRefusal residual
      ok (done r1)
  else ok (done (core.result.Result.Ok budget))

theorem agreement_129 : captured_129 = _root_.intuit.transport.ModelMap.check_loop.body := by rfl

/-- info: 'Intuitif.Shared.agreement_129' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_129

def captured_130
  (i : Std.Usize) (s : Slice Bool) (i1 : Std.Usize) (s1 : Slice Bool)
  (i2 : Std.Usize) (s2 : Slice Bool) (i3 : Std.Usize) (s3 : Slice Bool)
  (s4 : Slice Std.Usize) (budget : intuit.error.Budget) (source : Std.Usize) :
  Result (core.result.Result intuit.error.Budget
    intuit.transport.TransportError)
  := do
  loop
    (fun (budget1, source1) => intuit.transport.ModelMap.check_loop.body i s i1
      s1 i2 s2 i3 s3 s4 budget1 source1)
    (budget, source)

theorem agreement_130 : captured_130 = _root_.intuit.transport.ModelMap.check_loop := by rfl

/-- info: 'Intuitif.Shared.agreement_130' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_130

def captured_131
  (self : intuit.transport.ModelMap) (budget : intuit.error.Budget) :
  Result (core.result.Result intuit.error.Budget
    intuit.transport.TransportError)
  := do
  intuit.transport.ModelMap.check_loop self.source.frame.worlds
    self.source.frame.access self.source.atoms self.source.values
    self.target.frame.worlds self.target.frame.access self.target.atoms
    self.target.values self.mapping budget 0#usize

theorem agreement_131 : captured_131 = _root_.intuit.transport.ModelMap.check := by rfl

/-- info: 'Intuitif.Shared.agreement_131' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_131

def captured_132
  (i : Std.Usize) (s : Slice Std.Usize) (budget : intuit.error.Budget)
  (world : Std.Usize) :
  Result (ControlFlow (intuit.error.Budget × Std.Usize) (core.result.Result
    intuit.error.Budget intuit.transport.TransportError))
  := do
  let i1 := Slice.len s
  if world < i1
  then
    let r ← intuit.error.Budget.spend budget
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let target ← Slice.index_usize s world
      if target >= i
      then
        ok (done (core.result.Result.Err
          (intuit.transport.TransportError.Rejected
          (intuit.transport.TransportRejection.Target world target))))
      else let world1 ← world + 1#usize
           ok (cont (val, world1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          intuit.error.Budget
          intuit.transport.TransportError.Insts.CoreConvertFromRefusal residual
      ok (done r1)
  else ok (done (core.result.Result.Ok budget))

theorem agreement_132 : captured_132 = _root_.intuit.transport.ModelMap.check_ranges_loop.body := by rfl

/-- info: 'Intuitif.Shared.agreement_132' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_132

def captured_133
  (i : Std.Usize) (s : Slice Std.Usize) (budget : intuit.error.Budget)
  (world : Std.Usize) :
  Result (core.result.Result intuit.error.Budget
    intuit.transport.TransportError)
  := do
  loop
    (fun (budget1, world1) => intuit.transport.ModelMap.check_ranges_loop.body
      i s budget1 world1)
    (budget, world)

theorem agreement_133 : captured_133 = _root_.intuit.transport.ModelMap.check_ranges_loop := by rfl

/-- info: 'Intuitif.Shared.agreement_133' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_133

def captured_134
  (self : intuit.transport.ModelMap) (budget : intuit.error.Budget) :
  Result (core.result.Result intuit.error.Budget
    intuit.transport.TransportError)
  := do
  intuit.transport.ModelMap.check_ranges_loop self.target.frame.worlds
    self.mapping budget 0#usize

theorem agreement_134 : captured_134 = _root_.intuit.transport.ModelMap.check_ranges := by rfl

/-- info: 'Intuitif.Shared.agreement_134' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_134

def captured_135
  (self : intuit.evaluate.Judgement) (target : intuit.model.Model)
  (target_world : Std.Usize) (mapping : Slice Std.Usize)
  (limits : intuit.error.Limits) :
  Result (core.result.Result intuit.transport.TransportedClassification
    intuit.transport.TransportError)
  := do
  let origin ← intuit.evaluate.Judgement.impl.query self
  let f ← intuit.query.Query.impl.formula origin
  let r ← intuit.query.Model.query target f target_world
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue q =>
    let r1 ← intuit.transport.preflight origin target mapping limits
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let m ← intuit.query.Query.impl.model origin
      let r2 ←
        intuit.transport.ModelMap.check_ranges { source := m, target, mapping }
          { remaining := limits.work }
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let i ← intuit.query.Query.impl.world origin
        let image ← Slice.index_usize mapping i
        if image != target_world
        then
          ok (core.result.Result.Err (intuit.transport.TransportError.Rejected
            (intuit.transport.TransportRejection.Root i target_world image)))
        else
          let r3 ←
            intuit.transport.ModelMap.check { source := m, target, mapping }
              val
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let i1 ← limits.work - val1.remaining
            ok (core.result.Result.Ok
              { origin := self, target := q, mapping, work := i1 })
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              intuit.transport.TransportedClassification (core.convert.FromSame
              intuit.transport.TransportError) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          intuit.transport.TransportedClassification (core.convert.FromSame
          intuit.transport.TransportError) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        intuit.transport.TransportedClassification (core.convert.FromSame
        intuit.transport.TransportError) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      intuit.transport.TransportedClassification
      intuit.transport.TransportError.Insts.CoreConvertFromError residual

theorem agreement_135 : captured_135 = _root_.intuit.transport.Judgement.check_transport := by rfl

/-- info: 'Intuitif.Shared.agreement_135' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuitif.Shared.agreement_135

end Intuitif.Shared
