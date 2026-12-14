import Minerva.Verification.Intuit.BoundaryFormula.Counts
import Minerva.Verification.Intuit.BoundaryFormula.Dimensions
import Intuit.Dense.ReconstructRefusal

/-! Ordered native layout admission and exact reported writer work.

Layout pays only the three sizing scans. Its reported work also reserves member
atom scans when no record table is supplied; the writer admits that total later.
-/

namespace Minerva.Verification.Intuit.BoundaryFormula.Admission

open Aeneas Aeneas.Std Result WP intuit
open Classical

private def size (worlds nodes implications records : Nat) : Nat :=
  2 + nodes * worlds * (worlds * 4 + 1) + implications * worlds * 4 +
    worlds * worlds * implications * 3 + worlds * records * (implications * 2 + 2) + 8

private noncomputable def numericFailure (worlds atoms nodes implications pending slots records sizing : Nat)
    (limits : error.Limits) : Option error.Refusal :=
  let bits := pending * implications
  let required := size worlds nodes implications records
  let atomScans := worlds * atoms
  let slotScans := worlds * slots
  if Usize.max < bits then some .Overflow
  else if limits.atoms.val < bits then some (.Budget .Atoms)
  else if ¬Dimensions.Fits worlds nodes implications records then some .Overflow
  else if Usize.max < required then some .Overflow
  else if limits.nodes.val < required then some (.Budget .Nodes)
  else if limits.cells.val < required then some (.Budget .Cells)
  else if Usize.max < atomScans then some .Overflow
  else if Usize.max < slotScans then some .Overflow
  else if Usize.max < sizing + atomScans then some .Overflow
  else if Usize.max < sizing + atomScans + slotScans then some .Overflow
  else if Usize.max < sizing + atomScans + slotScans + required then some .Overflow
  else none

/-- Independent refusal selection in the exact native check order. -/
noncomputable def firstFailure (subject : frontier.FrontierQuery) (records : Records)
    (limits : error.Limits) : Option error.Refusal :=
  let nodes := subject.query.formula.nodes.val.length
  let worlds := subject.observation.reachability.rows.prefixes.val.length
  let slots := (recordValues records).length
  match Intuit.Dense.Reconstruct.inputFailure subject limits with
  | some refusal => some refusal
  | none =>
    if limits.cells.val < slots then some (.Budget .Cells)
    else if limits.work.val < nodes then some (.Budget .Work)
    else if limits.work.val < nodes + worlds then some (.Budget .Work)
    else if limits.work.val < nodes + worlds + slots then some (.Budget .Work)
    else numericFailure worlds subject.query.formula.atoms.val nodes
      (Intuit.Dense.implications subject) (Intuit.Dense.pendingWorlds subject)
      slots (presentIndices records).length (nodes + worlds + slots) limits

/-- Layout admission excludes a bound on the full reported writer work. -/
def Ready (subject : frontier.FrontierQuery) (records : Records) (limits : error.Limits) : Prop :=
  let nodes := subject.query.formula.nodes.val.length
  let worlds := subject.observation.reachability.rows.prefixes.val.length
  let slots := (recordValues records).length
  let implications := Intuit.Dense.implications subject
  let present := (presentIndices records).length
  let required := nodeCount subject present
  let sizing := nodes + worlds + slots
  Intuit.Dense.Reconstruct.inputFailure subject limits = none ∧
    slots ≤ limits.cells.val ∧ sizing ≤ limits.work.val ∧
    Intuit.Dense.assignmentBits subject ≤ Usize.max ∧
    Intuit.Dense.assignmentBits subject ≤ limits.atoms.val ∧
    Dimensions.Fits worlds nodes implications present ∧
    required ≤ Usize.max ∧ required ≤ limits.nodes.val ∧ required ≤ limits.cells.val ∧
    worlds * subject.query.formula.atoms.val ≤ Usize.max ∧ worlds * slots ≤ Usize.max ∧
    sizing + worlds * subject.query.formula.atoms.val ≤ Usize.max ∧
    sizing + worlds * subject.query.formula.atoms.val + worlds * slots ≤ Usize.max ∧
    writerWork subject records ≤ Usize.max

def slotCount : Records → Std.Usize
  | none => 0#usize
  | some table => Slice.len table

theorem slotCount_value (records : Records) :
    (slotCount records).val = (recordValues records).length := by
  cases records <;> rfl

structure Meaning (subject : frontier.FrontierQuery) (records : Records) (limits : error.Limits)
    (layout : dense.boundary.BoundaryLayout) : Prop where
  atomsEq : layout.atoms.val = Intuit.Dense.assignmentBits subject
  implicationsEq : layout.implications.val = Intuit.Dense.implications subject
  pendingEq : layout.pending_worlds.val = Intuit.Dense.pendingWorlds subject
  recordsEq : layout.records.val = (presentIndices records).length
  nodesEq : layout.nodes.val = nodeCount subject (presentIndices records).length
  workEq : layout.work.val = writerWork subject records
  countWork : subject.query.formula.nodes.val.length +
    subject.observation.reachability.rows.prefixes.val.length + (recordValues records).length ≤
      limits.work.val
  nodesBound : layout.nodes ≤ limits.nodes
  cellsBound : layout.nodes ≤ limits.cells
  trace : ∃ dims,
    dense.boundary.dimensions (Slice.len subject.observation.reachability.rows.prefixes)
      subject.query.formula.atoms (Slice.len subject.query.formula.nodes) layout.implications
      (slotCount records) layout.records = ok (.Ok dims) ∧
    Dimensions.Meaning (Slice.len subject.observation.reachability.rows.prefixes)
      subject.query.formula.atoms (Slice.len subject.query.formula.nodes) layout.implications
      (slotCount records) layout.records dims ∧
    dense.boundary.Dims.total dims = ok (.Ok layout.nodes)

def Outcome (subject : frontier.FrontierQuery) (records : Records) (limits : error.Limits) :
    core.result.Result dense.boundary.BoundaryLayout error.Refusal → Prop
  | .Err refusal => firstFailure subject records limits = some refusal
  | .Ok layout => firstFailure subject records limits = none ∧ Meaning subject records limits layout

private theorem slots_run (records : Records) : dense.boundary.slots records = ok (slotCount records) := by
  cases records <;> rfl

private def finish (worlds atoms nodes implications pending slots records : Std.Usize)
    (budget : error.Budget) (limits : error.Limits) :
    Result (core.result.Result dense.boundary.BoundaryLayout error.Refusal) := do
  let r6 ← dense.boundary.mul pending implications
  let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r6
  match cf5 with
  | core.ops.control_flow.ControlFlow.Continue val3 =>
    let r7 ← error.bound val3 limits.atoms error.LimitKind.Atoms
    let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r7
    match cf6 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let r8 ←
        dense.boundary.dimensions worlds atoms nodes implications slots records
      let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r8
      match cf7 with
      | core.ops.control_flow.ControlFlow.Continue val4 =>
        let r9 ← dense.boundary.Dims.total val4
        let cf8 ← core.result.Result.Insts.CoreOpsTry.branch r9
        match cf8 with
        | core.ops.control_flow.ControlFlow.Continue val5 =>
          let r10 ←
            error.bound val5 limits.nodes error.LimitKind.Nodes
          let cf9 ← core.result.Result.Insts.CoreOpsTry.branch r10
          match cf9 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let r11 ←
              error.bound val5 limits.cells error.LimitKind.Cells
            let cf10 ← core.result.Result.Insts.CoreOpsTry.branch r11
            match cf10 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              let sizing ← limits.work - budget.remaining
              let r12 ← dense.boundary.mul worlds atoms
              let cf11 ←
                core.result.Result.Insts.CoreOpsTry.branch r12
              match cf11 with
              | core.ops.control_flow.ControlFlow.Continue val6 =>
                let r13 ← dense.boundary.mul worlds slots
                let cf12 ←
                  core.result.Result.Insts.CoreOpsTry.branch r13
                match cf12 with
                | core.ops.control_flow.ControlFlow.Continue val7 =>
                  let r14 ← dense.boundary.add sizing val6
                  let cf13 ←
                    core.result.Result.Insts.CoreOpsTry.branch r14
                  match cf13 with
                  | core.ops.control_flow.ControlFlow.Continue val8
                    =>
                    let r15 ← dense.boundary.add val8 val7
                    let cf14 ←
                      core.result.Result.Insts.CoreOpsTry.branch r15
                    match cf14 with
                    | core.ops.control_flow.ControlFlow.Continue val9
                      =>
                      let r16 ← dense.boundary.add val9 val5
                      let cf15 ←
                        core.result.Result.Insts.CoreOpsTry.branch
                          r16
                      match cf15 with
                      | core.ops.control_flow.ControlFlow.Continue
                        val10 =>
                        ok (core.result.Result.Ok
                          {
                            atoms := val3,
                            implications,
                            pending_worlds := pending,
                            records := records,
                            nodes := val5,
                            work := val10
                          })
                      | core.ops.control_flow.ControlFlow.Break
                        residual =>
                        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                          dense.boundary.BoundaryLayout
                          (core.convert.FromSame error.Refusal)
                          residual
                    | core.ops.control_flow.ControlFlow.Break
                      residual =>
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                        dense.boundary.BoundaryLayout
                        (core.convert.FromSame error.Refusal)
                        residual
                  | core.ops.control_flow.ControlFlow.Break residual
                    =>
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      dense.boundary.BoundaryLayout
                      (core.convert.FromSame error.Refusal) residual
                | core.ops.control_flow.ControlFlow.Break residual =>
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    dense.boundary.BoundaryLayout
                    (core.convert.FromSame error.Refusal) residual
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  dense.boundary.BoundaryLayout
                  (core.convert.FromSame error.Refusal) residual
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                dense.boundary.BoundaryLayout (core.convert.FromSame
                error.Refusal) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              dense.boundary.BoundaryLayout (core.convert.FromSame
              error.Refusal) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            dense.boundary.BoundaryLayout (core.convert.FromSame
            error.Refusal) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          dense.boundary.BoundaryLayout (core.convert.FromSame
          error.Refusal) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        dense.boundary.BoundaryLayout (core.convert.FromSame
        error.Refusal) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      dense.boundary.BoundaryLayout (core.convert.FromSame
      error.Refusal) residual

private def afterPending (subject : frontier.FrontierQuery) (records : Records)
    (limits : error.Limits) (implications pending : Std.Usize) (budget : error.Budget) :
    Result (core.result.Result dense.boundary.BoundaryLayout error.Refusal) := do
  let r ← dense.boundary.count_records records budget
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue pair =>
    let (present, rest) := pair
    finish (Slice.len subject.observation.reachability.rows.prefixes) subject.query.formula.atoms
      (Slice.len subject.query.formula.nodes) implications pending (slotCount records) present rest limits
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      dense.boundary.BoundaryLayout (core.convert.FromSame error.Refusal) residual

private def afterImplications (subject : frontier.FrontierQuery) (records : Records)
    (limits : error.Limits) (implications : Std.Usize) (budget : error.Budget) :
    Result (core.result.Result dense.boundary.BoundaryLayout error.Refusal) := do
  let r ← dense.count_pending subject.observation.reachability.rows.prefixes budget
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue pair =>
    let (pending, rest) := pair
    afterPending subject records limits implications pending rest
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      dense.boundary.BoundaryLayout (core.convert.FromSame error.Refusal) residual

private def startCounts (subject : frontier.FrontierQuery) (records : Records)
    (limits : error.Limits) : Result (core.result.Result dense.boundary.BoundaryLayout error.Refusal) := do
  let r ← dense.count_implications subject.query.formula.nodes ⟨limits.work⟩
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue pair =>
    let (implications, rest) := pair
    afterImplications subject records limits implications rest
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      dense.boundary.BoundaryLayout (core.convert.FromSame error.Refusal) residual

/-- The final eight gates are admitted by the same checked addition as the native body. -/
theorem total (dims : dense.boundary.Dims) :
    ∃ result, dense.boundary.Dims.total dims = ok result ∧
      match result with
      | .Err refusal => refusal = .Overflow ∧ Usize.max < dims.final_base.val + 8
      | .Ok nodes => nodes.val = dims.final_base.val + 8 := by
  exact Dimensions.add dims.final_base 8#usize

private structure NumericMeaning (worlds atoms nodes implications pending slots records : Std.Usize)
    (budget : error.Budget) (limits : error.Limits) (layout : dense.boundary.BoundaryLayout) : Prop where
  atomsEq : layout.atoms.val = pending.val * implications.val
  implicationsEq : layout.implications = implications
  pendingEq : layout.pending_worlds = pending
  recordsEq : layout.records = records
  nodesEq : layout.nodes.val = size worlds.val nodes.val implications.val records.val
  workEq : layout.work.val = limits.work.val - budget.remaining.val + worlds.val * atoms.val +
    worlds.val * slots.val + size worlds.val nodes.val implications.val records.val
  nodesBound : layout.nodes ≤ limits.nodes
  cellsBound : layout.nodes ≤ limits.cells
  trace : ∃ dims,
    dense.boundary.dimensions worlds atoms nodes implications slots records = ok (.Ok dims) ∧
    Dimensions.Meaning worlds atoms nodes implications slots records dims ∧
    dense.boundary.Dims.total dims = ok (.Ok layout.nodes)

set_option maxHeartbeats 1200000 in
set_option linter.unusedSimpArgs false in
private theorem numeric (worlds atoms nodes implications pending slots records : Std.Usize)
    (budget : error.Budget) (limits : error.Limits) (spent : budget.remaining ≤ limits.work) :
    ∃ result, finish worlds atoms nodes implications pending slots records budget limits = ok result ∧
      match result with
      | .Err refusal => numericFailure worlds.val atoms.val nodes.val implications.val pending.val
          slots.val records.val (limits.work.val - budget.remaining.val) limits = some refusal
      | .Ok layout => numericFailure worlds.val atoms.val nodes.val implications.val pending.val
          slots.val records.val (limits.work.val - budget.remaining.val) limits = none ∧
          NumericMeaning worlds atoms nodes implications pending slots records budget limits layout := by
  unfold finish
  obtain ⟨r0, run0, outcome0⟩ := Dimensions.mul pending implications
  rw [run0]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from, bind_tc_ok]
  cases r0 with
  | Err refusal =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from, bind_tc_ok]
    refine ⟨_, rfl, ?_⟩
    simp only [numericFailure, outcome0.2, ite_true, outcome0.1]
  | Ok bits =>
    have value0 : bits.val = pending.val * implications.val := outcome0
    have h0 : ¬Usize.max < pending.val * implications.val := by have := bits.hBounds; scalar_tac
    simp only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from, bind_tc_ok, error.bound]
    by_cases excess0 : bits > limits.atoms
    · simp only [excess0, ite_true, bind_tc_ok]
      refine ⟨_, rfl, ?_⟩
      have h1 : limits.atoms.val < pending.val * implications.val := by scalar_tac
      simp only [numericFailure, h0, h1, ite_false, ite_true]
    · simp only [excess0, ite_false, bind_tc_ok]
      have h1 : ¬limits.atoms.val < pending.val * implications.val := by scalar_tac
      obtain ⟨r2, run2, outcome2⟩ := Dimensions.dimensions worlds atoms nodes implications slots records
      rw [run2]
      simp only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from, bind_tc_ok]
      cases r2 with
      | Err refusal =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from, bind_tc_ok]
        refine ⟨_, rfl, ?_⟩
        simp only [numericFailure, h0, h1, outcome2.2, not_false_eq_true, ite_false, ite_true, outcome2.1]
      | Ok dims =>
        rcases outcome2 with ⟨meaning, h2⟩
        simp only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from, bind_tc_ok]
        obtain ⟨r3, run3, outcome3⟩ := total dims
        rw [run3]
        simp only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from, bind_tc_ok]
        cases r3 with
        | Err refusal =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from, bind_tc_ok]
          refine ⟨_, rfl, ?_⟩
          have h3 : Usize.max < size worlds.val nodes.val implications.val records.val := by
            simpa only [size, meaning.finalEq] using outcome3.2
          simp only [numericFailure, h0, h1, h2, not_true_eq_false, h3, ite_false, ite_true, outcome3.1]
        | Ok required =>
          have value3 : required.val = size worlds.val nodes.val implications.val records.val := by
            simpa only [size, meaning.finalEq] using outcome3
          have h3 : ¬Usize.max < size worlds.val nodes.val implications.val records.val := by
            have := required.hBounds; scalar_tac
          simp only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from, bind_tc_ok, error.bound]
          by_cases excess3 : required > limits.nodes
          · simp only [excess3, ite_true, bind_tc_ok]
            refine ⟨_, rfl, ?_⟩
            have h4 : limits.nodes.val < size worlds.val nodes.val implications.val records.val := by scalar_tac
            simp only [numericFailure, h0, h1, h2, not_true_eq_false, h3, h4, ite_false, ite_true]
          · simp only [excess3, ite_false, bind_tc_ok]
            have h4 : ¬limits.nodes.val < size worlds.val nodes.val implications.val records.val := by scalar_tac
            by_cases excess4 : required > limits.cells
            · simp only [excess4, ite_true, bind_tc_ok]
              refine ⟨_, rfl, ?_⟩
              have h5 : limits.cells.val < size worlds.val nodes.val implications.val records.val := by scalar_tac
              simp only [numericFailure, h0, h1, h2, not_true_eq_false, h3, h4, h5, ite_false, ite_true]
            · simp only [excess4, ite_false, bind_tc_ok]
              have h5 : ¬limits.cells.val < size worlds.val nodes.val implications.val records.val := by scalar_tac
              obtain ⟨sizing, sizingRun, sizingValue⟩ := spec_imp_exists
                (Std.Usize.sub_spec (x := limits.work) (y := budget.remaining) spent)
              rw [sizingRun]
              simp only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from, bind_tc_ok]
              have valueSizing : sizing.val = limits.work.val - budget.remaining.val := by simpa using sizingValue.1
              obtain ⟨r6, run6, outcome6⟩ := Dimensions.mul worlds atoms
              rw [run6]
              simp only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from, bind_tc_ok]
              cases r6 with
              | Err refusal =>
                simp only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from, bind_tc_ok]
                refine ⟨_, rfl, ?_⟩
                have h6 : Usize.max < worlds.val * atoms.val := by
                  simpa only [valueSizing] using outcome6.2
                simp only [numericFailure, h0, h1, h2, not_true_eq_false, h3, h4, h5, h6, ite_false, ite_true, outcome6.1]
              | Ok atomScans =>
                simp only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from, bind_tc_ok]
                have value6 : atomScans.val = worlds.val * atoms.val := by
                  simpa only [valueSizing] using outcome6
                have h6 : ¬Usize.max < worlds.val * atoms.val := by have := atomScans.hBounds; scalar_tac
                obtain ⟨r7, run7, outcome7⟩ := Dimensions.mul worlds slots
                rw [run7]
                simp only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from, bind_tc_ok]
                cases r7 with
                | Err refusal =>
                  simp only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from, bind_tc_ok]
                  refine ⟨_, rfl, ?_⟩
                  have h7 : Usize.max < worlds.val * slots.val := by
                    simpa only [valueSizing, value6] using outcome7.2
                  simp only [numericFailure, h0, h1, h2, not_true_eq_false, h3, h4, h5, h6, h7, ite_false, ite_true, outcome7.1]
                | Ok slotScans =>
                  simp only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from, bind_tc_ok]
                  have value7 : slotScans.val = worlds.val * slots.val := by
                    simpa only [valueSizing, value6] using outcome7
                  have h7 : ¬Usize.max < worlds.val * slots.val := by have := slotScans.hBounds; scalar_tac
                  obtain ⟨r8, run8, outcome8⟩ := Dimensions.add sizing atomScans
                  rw [run8]
                  simp only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from, bind_tc_ok]
                  cases r8 with
                  | Err refusal =>
                    simp only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from, bind_tc_ok]
                    refine ⟨_, rfl, ?_⟩
                    have h8 : Usize.max < limits.work.val - budget.remaining.val + worlds.val * atoms.val := by
                      simpa only [valueSizing, value6, value7] using outcome8.2
                    simp only [numericFailure, h0, h1, h2, not_true_eq_false, h3, h4, h5, h6, h7, h8, ite_false, ite_true, outcome8.1]
                  | Ok countedAtoms =>
                    simp only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from, bind_tc_ok]
                    have value8 : countedAtoms.val = limits.work.val - budget.remaining.val + worlds.val * atoms.val := by
                      simpa only [valueSizing, value6, value7] using outcome8
                    have h8 : ¬Usize.max < limits.work.val - budget.remaining.val + worlds.val * atoms.val := by have := countedAtoms.hBounds; scalar_tac
                    obtain ⟨r9, run9, outcome9⟩ := Dimensions.add countedAtoms slotScans
                    rw [run9]
                    simp only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from, bind_tc_ok]
                    cases r9 with
                    | Err refusal =>
                      simp only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from, bind_tc_ok]
                      refine ⟨_, rfl, ?_⟩
                      have h9 : Usize.max < limits.work.val - budget.remaining.val + worlds.val * atoms.val + worlds.val * slots.val := by
                        simpa only [valueSizing, value6, value7, value8] using outcome9.2
                      simp only [numericFailure, h0, h1, h2, not_true_eq_false, h3, h4, h5, h6, h7, h8, h9, ite_false, ite_true, outcome9.1]
                    | Ok countedSlots =>
                      simp only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from, bind_tc_ok]
                      have value9 : countedSlots.val = limits.work.val - budget.remaining.val + worlds.val * atoms.val + worlds.val * slots.val := by
                        simpa only [valueSizing, value6, value7, value8] using outcome9
                      have h9 : ¬Usize.max < limits.work.val - budget.remaining.val + worlds.val * atoms.val + worlds.val * slots.val := by have := countedSlots.hBounds; scalar_tac
                      obtain ⟨r10, run10, outcome10⟩ := Dimensions.add countedSlots required
                      rw [run10]
                      simp only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from, bind_tc_ok]
                      cases r10 with
                      | Err refusal =>
                        simp only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from, bind_tc_ok]
                        refine ⟨_, rfl, ?_⟩
                        have h10 : Usize.max < limits.work.val - budget.remaining.val + worlds.val * atoms.val + worlds.val * slots.val + size worlds.val nodes.val implications.val records.val := by
                          simpa only [valueSizing, value6, value7, value8, value9, value3] using outcome10.2
                        simp only [numericFailure, h0, h1, h2, not_true_eq_false, h3, h4, h5, h6, h7, h8, h9, h10, ite_false, ite_true, outcome10.1]
                      | Ok work =>
                        simp only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from, bind_tc_ok]
                        have value10 : work.val = limits.work.val - budget.remaining.val + worlds.val * atoms.val + worlds.val * slots.val + size worlds.val nodes.val implications.val records.val := by
                          simpa only [valueSizing, value6, value7, value8, value9, value3] using outcome10
                        have h10 : ¬Usize.max < limits.work.val - budget.remaining.val + worlds.val * atoms.val + worlds.val * slots.val + size worlds.val nodes.val implications.val records.val := by have := work.hBounds; scalar_tac
                        refine ⟨_, rfl, ?_, ?_⟩
                        · simp only [numericFailure, h0, h1, h2, not_true_eq_false, h3, h4, h5, h6, h7, h8, h9, h10, ite_false]
                        · exact ⟨value0, rfl, rfl, rfl, value3, value10, le_of_not_gt excess3,
                            le_of_not_gt excess4, dims, run2, meaning, run3⟩

private theorem size_subject (subject : frontier.FrontierQuery) (records : Nat) :
    size subject.observation.reachability.rows.prefixes.val.length
      subject.query.formula.nodes.val.length (Intuit.Dense.implications subject) records =
      nodeCount subject records := by
  simp only [size, nodeCount]
  ring

set_option maxHeartbeats 1600000 in
set_option linter.unusedSimpArgs false in
/-- Arbitrary raw inputs return normally with their first refusal or exact layout metadata. -/
theorem layout (subject : frontier.FrontierQuery) (records : Records) (limits : error.Limits) :
    ∃ result, dense.boundary.layout subject records limits = ok result ∧
      Outcome subject records limits result := by
  rw [dense.boundary.layout, Intuit.Dense.Reconstruct.preflight_first]
  simp only [bind_tc_ok]
  cases input : Intuit.Dense.Reconstruct.inputFailure subject limits with
  | some refusal =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
    exact ⟨_, rfl, by simp only [Outcome, firstFailure, input, core.convert.FromSame.from]⟩
  | none =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
    rw [slots_run]
    simp only [bind_tc_ok, error.bound]
    by_cases excess : slotCount records > limits.cells
    · simp only [excess, ite_true, bind_tc_ok]
      refine ⟨_, rfl, ?_⟩
      have short : limits.cells.val < (recordValues records).length := by
        rw [← slotCount_value]; exact excess
      simp only [Outcome, firstFailure, input, short, ite_true, core.convert.FromSame.from]
    · simp only [excess, ite_false, bind_tc_ok,
        frontier.FrontierQuery.impl.query, query.Query.impl.formula,
        frontier.FrontierQuery.impl.observation, presentation.Presentation.impl.reachability,
        reachability.Reachability.impl.rows, formula.Formula.impl.nodes,
        rows.Rows.impl.prefixes, rows.Rows.worlds, formula.Formula.impl.atoms]
      have slotsBound : ¬limits.cells.val < (recordValues records).length := by
        rw [← slotCount_value]; exact excess
      change ∃ result, startCounts subject records limits = ok result ∧ Outcome subject records limits result
      unfold startCounts
      obtain ⟨counted0, countRun0, countOutcome0⟩ :=
        Intuit.Dense.count_implications subject.query.formula.nodes ⟨limits.work⟩
      rw [countRun0]
      simp only [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from, bind_tc_ok]
      cases counted0 with
      | Err refusal =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from, bind_tc_ok]
        refine ⟨_, rfl, ?_⟩
        have short : limits.work.val < subject.query.formula.nodes.val.length := countOutcome0.2
        simp only [Outcome, firstFailure, input, slotsBound, short, ite_false, ite_true, countOutcome0.1, core.convert.FromSame.from]
      | Ok pair =>
        rcases pair with ⟨implications, budget0⟩
        rcases countOutcome0 with ⟨implicationsValue, countWork0⟩
        change implications.val = Intuit.Dense.implications subject at implicationsValue
        change budget0.remaining.val + subject.query.formula.nodes.val.length = limits.work.val at countWork0
        have nodesWork : ¬limits.work.val < subject.query.formula.nodes.val.length := by omega
        simp only [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, bind_tc_ok]
        change ∃ result, afterImplications subject records limits implications budget0 = ok result ∧
          Outcome subject records limits result
        unfold afterImplications
        obtain ⟨counted1, countRun1, countOutcome1⟩ :=
          Intuit.Dense.count_pending subject.observation.reachability.rows.prefixes budget0
        rw [countRun1]
        simp only [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, bind_tc_ok]
        cases counted1 with
        | Err refusal =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from, bind_tc_ok]
          refine ⟨_, rfl, ?_⟩
          have short : limits.work.val < subject.query.formula.nodes.val.length +
              subject.observation.reachability.rows.prefixes.val.length := by
            have := countOutcome1.2; omega
          simp only [Outcome, firstFailure, input, slotsBound, nodesWork, short,
            ite_false, ite_true, countOutcome1.1, core.convert.FromSame.from]
        | Ok pair =>
          rcases pair with ⟨pending, budget1⟩
          rcases countOutcome1 with ⟨pendingValue, countWork1⟩
          change pending.val = Intuit.Dense.pendingWorlds subject at pendingValue
          change budget1.remaining.val + subject.observation.reachability.rows.prefixes.val.length =
            budget0.remaining.val at countWork1
          have worldsWork : ¬limits.work.val < subject.query.formula.nodes.val.length +
              subject.observation.reachability.rows.prefixes.val.length := by omega
          simp only [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            core.convert.FromSame.from, bind_tc_ok]
          change ∃ result, afterPending subject records limits implications pending budget1 = ok result ∧
            Outcome subject records limits result
          unfold afterPending
          obtain ⟨counted2, countRun2, countOutcome2⟩ := Counts.records records budget1
          rw [countRun2]
          simp only [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            core.convert.FromSame.from, bind_tc_ok]
          cases counted2 with
          | Err refusal =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from, bind_tc_ok]
            refine ⟨_, rfl, ?_⟩
            have short : limits.work.val < subject.query.formula.nodes.val.length +
                subject.observation.reachability.rows.prefixes.val.length +
                  (recordValues records).length := by
              have := countOutcome2.2; omega
            simp only [Outcome, firstFailure, input, slotsBound, nodesWork, worldsWork, short,
              ite_false, ite_true, countOutcome2.1, core.convert.FromSame.from]
          | Ok pair =>
            rcases pair with ⟨present, budget2⟩
            rcases countOutcome2 with ⟨presentCount, countWork2⟩
            change present.val = (recordValues records).countP Option.isSome at presentCount
            change budget2.remaining.val + (recordValues records).length = budget1.remaining.val at countWork2
            have recordsWork : ¬limits.work.val < subject.query.formula.nodes.val.length +
                subject.observation.reachability.rows.prefixes.val.length +
                  (recordValues records).length := by omega
            have presentValue : present.val = (presentIndices records).length := by
              rw [presentCount, Counts.present_count]
            have spent : budget2.remaining ≤ limits.work := by scalar_tac
            simp only [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              core.convert.FromSame.from, bind_tc_ok]
            change ∃ result,
              finish (Slice.len subject.observation.reachability.rows.prefixes)
                subject.query.formula.atoms (Slice.len subject.query.formula.nodes)
                implications pending (slotCount records) present budget2 limits = ok result ∧
                Outcome subject records limits result
            obtain ⟨result, actual, outcome⟩ := numeric
              (Slice.len subject.observation.reachability.rows.prefixes) subject.query.formula.atoms
              (Slice.len subject.query.formula.nodes) implications pending (slotCount records)
              present budget2 limits spent
            have sizingValue : limits.work.val - budget2.remaining.val =
                subject.query.formula.nodes.val.length +
                  subject.observation.reachability.rows.prefixes.val.length +
                    (recordValues records).length := by omega
            have exactFailure : firstFailure subject records limits =
                numericFailure subject.observation.reachability.rows.prefixes.val.length
                  subject.query.formula.atoms.val subject.query.formula.nodes.val.length
                  implications.val pending.val (slotCount records).val present.val
                  (limits.work.val - budget2.remaining.val) limits := by
              simp only [firstFailure, input, slotsBound, nodesWork, worldsWork, recordsWork, ite_false]
              rw [sizingValue, slotCount_value, presentValue]
              rw [implicationsValue, pendingValue]

            refine ⟨result, actual, ?_⟩
            cases result with
            | Err refusal => exact exactFailure.trans outcome
            | Ok result =>
              rcases outcome with ⟨clear, meaning⟩
              refine ⟨exactFailure.trans clear, ?_⟩
              rcases meaning with ⟨atomsEq, implicationsEq, pendingEq, recordsEq,
                nodesEq, workEq, nodesBound, cellsBound, trace⟩
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by omega, nodesBound, cellsBound, ?_⟩
              · rw [atomsEq, implicationsValue, pendingValue]
                rfl
              · rw [implicationsEq]
                exact implicationsValue
              · rw [pendingEq]
                exact pendingValue
              · rw [recordsEq]
                exact presentValue
              · rw [nodesEq, presentValue, implicationsValue]
                exact size_subject subject (presentIndices records).length
              · rw [workEq, sizingValue, slotCount_value, presentValue, implicationsValue]
                change subject.query.formula.nodes.val.length +
                  subject.observation.reachability.rows.prefixes.val.length +
                    (recordValues records).length +
                    subject.observation.reachability.rows.prefixes.val.length * subject.query.formula.atoms.val +
                    subject.observation.reachability.rows.prefixes.val.length * (recordValues records).length +
                    size subject.observation.reachability.rows.prefixes.val.length
                      subject.query.formula.nodes.val.length (Intuit.Dense.implications subject)
                      (presentIndices records).length = writerWork subject records
                rw [size_subject]
                rfl
              · rcases trace with ⟨dims, dimsRun, dimsMeaning, totalRun⟩
                refine ⟨dims, ?_, ?_, totalRun⟩
                · rw [implicationsEq, recordsEq]
                  exact dimsRun
                · rw [implicationsEq, recordsEq]
                  exact dimsMeaning

private def NumericReady (worlds atoms nodes implications pending slots records sizing : Nat)
    (limits : error.Limits) : Prop :=
  pending * implications ≤ Usize.max ∧ pending * implications ≤ limits.atoms.val ∧
    Dimensions.Fits worlds nodes implications records ∧
    size worlds nodes implications records ≤ Usize.max ∧
    size worlds nodes implications records ≤ limits.nodes.val ∧
    size worlds nodes implications records ≤ limits.cells.val ∧
    worlds * atoms ≤ Usize.max ∧ worlds * slots ≤ Usize.max ∧
    sizing + worlds * atoms ≤ Usize.max ∧ sizing + worlds * atoms + worlds * slots ≤ Usize.max ∧
    sizing + worlds * atoms + worlds * slots + size worlds nodes implications records ≤ Usize.max

set_option maxHeartbeats 1200000 in
private theorem numericFailure_none_iff (worlds atoms nodes implications pending slots records sizing : Nat)
    (limits : error.Limits) :
    numericFailure worlds atoms nodes implications pending slots records sizing limits = none ↔
      NumericReady worlds atoms nodes implications pending slots records sizing limits := by
  unfold numericFailure NumericReady
  dsimp (config := { zeta := true }) only []
  split_ifs <;> simp_all

private theorem ready_numeric (subject : frontier.FrontierQuery) (records : Records) (limits : error.Limits) :
    Ready subject records limits ↔
      Intuit.Dense.Reconstruct.inputFailure subject limits = none ∧
      (recordValues records).length ≤ limits.cells.val ∧
      subject.query.formula.nodes.val.length + subject.observation.reachability.rows.prefixes.val.length +
        (recordValues records).length ≤ limits.work.val ∧
      NumericReady subject.observation.reachability.rows.prefixes.val.length subject.query.formula.atoms.val
        subject.query.formula.nodes.val.length (Intuit.Dense.implications subject)
        (Intuit.Dense.pendingWorlds subject) (recordValues records).length (presentIndices records).length
        (subject.query.formula.nodes.val.length + subject.observation.reachability.rows.prefixes.val.length +
          (recordValues records).length) limits := by
  simp only [Ready, NumericReady, writerWork, Intuit.Dense.assignmentBits, size_subject]

/-- The independent thresholds characterize admission without supplying a native success. -/
theorem firstFailure_none_iff (subject : frontier.FrontierQuery) (records : Records)
    (limits : error.Limits) : firstFailure subject records limits = none ↔ Ready subject records limits := by
  rw [ready_numeric]
  unfold firstFailure
  dsimp (config := { zeta := true }) only []
  cases input : Intuit.Dense.Reconstruct.inputFailure subject limits with
  | some refusal => simp
  | none =>
    simp only [true_and]
    split_ifs <;> simp_all [numericFailure_none_iff] <;> omega

/-- An actual successful native layout retains all exact counts, work and dimensions. -/
theorem returned (subject : frontier.FrontierQuery) (records : Records) (limits : error.Limits)
    (value : dense.boundary.BoundaryLayout)
    (run : dense.boundary.layout subject records limits = ok (.Ok value)) :
    Meaning subject records limits value := by
  obtain ⟨result, actual, outcome⟩ := layout subject records limits
  rw [run] at actual
  cases actual
  exact outcome.2

theorem layout_accept_iff (subject : frontier.FrontierQuery) (records : Records) (limits : error.Limits) :
    (∃ value, dense.boundary.layout subject records limits = ok (.Ok value)) ↔ Ready subject records limits := by
  obtain ⟨result, actual, outcome⟩ := layout subject records limits
  rw [actual]
  cases result with
  | Err refusal =>
    constructor
    · rintro ⟨_, impossible⟩; cases impossible
    · intro ready
      change firstFailure subject records limits = some refusal at outcome
      rw [(firstFailure_none_iff subject records limits).mpr ready] at outcome
      cases outcome
  | Ok value => exact ⟨fun _ => (firstFailure_none_iff subject records limits).mp outcome.1,
      fun _ => ⟨value, rfl⟩⟩

theorem refusal (subject : frontier.FrontierQuery) (records : Records) (limits : error.Limits)
    (failure : error.Refusal) (failed : firstFailure subject records limits = some failure) :
    dense.boundary.layout subject records limits = ok (.Err failure) := by
  obtain ⟨result, actual, outcome⟩ := layout subject records limits
  cases result with
  | Err cause =>
    rw [outcome] at failed
    cases failed
    exact actual
  | Ok value =>
    rw [outcome.1] at failed
    cases failed

/-- The seven existing input bounds precede slot and sizing work. -/
theorem input_before_sizing (subject : frontier.FrontierQuery) (records : Records) (limits : error.Limits)
    (failure : error.Refusal) (failed : Intuit.Dense.Reconstruct.inputFailure subject limits = some failure) :
    dense.boundary.layout subject records limits = ok (.Err failure) := by
  apply refusal subject records limits failure
  simp only [firstFailure, failed]

/-- All physical slots must fit before any count scan spends work. -/
theorem slots_before_work (subject : frontier.FrontierQuery) (records : Records) (limits : error.Limits)
    (passed : Intuit.Dense.Reconstruct.inputFailure subject limits = none)
    (short : limits.cells.val < (recordValues records).length) :
    dense.boundary.layout subject records limits = ok (.Err (.Budget .Cells)) := by
  apply refusal subject records limits (.Budget .Cells)
  simp only [firstFailure, passed, short, ite_true]

/-- Inclusive physical scans share one allowance and precede arithmetic admission. -/
theorem sizing_before_arithmetic (subject : frontier.FrontierQuery) (records : Records) (limits : error.Limits)
    (passed : Intuit.Dense.Reconstruct.inputFailure subject limits = none)
    (slotsFit : (recordValues records).length ≤ limits.cells.val)
    (short : limits.work.val < subject.query.formula.nodes.val.length +
      subject.observation.reachability.rows.prefixes.val.length + (recordValues records).length) :
    dense.boundary.layout subject records limits = ok (.Err (.Budget .Work)) := by
  apply refusal subject records limits (.Budget .Work)
  simp only [firstFailure, passed, not_lt_of_ge slotsFit, ite_false, short, ite_true]
  split_ifs <;> rfl

/-- Missing records still reserve the native atom-scan term in reported work. -/
theorem reported_work_without_records (subject : frontier.FrontierQuery) (limits : error.Limits)
    (value : dense.boundary.BoundaryLayout)
    (run : dense.boundary.layout subject none limits = ok (.Ok value)) :
    value.work.val = subject.query.formula.nodes.val.length +
      subject.observation.reachability.rows.prefixes.val.length +
      subject.observation.reachability.rows.prefixes.val.length * subject.query.formula.atoms.val +
      nodeCount subject 0 := by
  rcases returned subject none limits value run with ⟨_, _, _, _, _, workEq, _, _, _, _⟩
  simpa only [writerWork, recordValues, presentIndices, List.length_nil, List.range_zero,
    List.filter_nil, Nat.add_zero, Nat.mul_zero] using workEq

/-- Layout may report more work than was supplied for sizing; the writer checks it later. -/
theorem reported_work_can_exceed_allowance (subject : frontier.FrontierQuery) (records : Records)
    (limits : error.Limits) (ready : Ready subject records limits)
    (reported : limits.work.val < writerWork subject records) :
    ∃ value, dense.boundary.layout subject records limits = ok (.Ok value) ∧
      limits.work.val < value.work.val := by
  obtain ⟨value, run⟩ := (layout_accept_iff subject records limits).mpr ready
  rcases returned subject records limits value run with ⟨_, _, _, _, _, workEq, _, _, _, _⟩
  exact ⟨value, run, workEq.symm ▸ reported⟩

end Minerva.Verification.Intuit.BoundaryFormula.Admission

/--
info: 'Minerva.Verification.Intuit.BoundaryFormula.Admission.firstFailure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Admission.firstFailure

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Admission.Ready' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Admission.Ready

/--
info: 'Minerva.Verification.Intuit.BoundaryFormula.Admission.slotCount' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Admission.slotCount

/--
info: 'Minerva.Verification.Intuit.BoundaryFormula.Admission.slotCount_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Admission.slotCount_value

/--
info: 'Minerva.Verification.Intuit.BoundaryFormula.Admission.Meaning' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Admission.Meaning

/--
info: 'Minerva.Verification.Intuit.BoundaryFormula.Admission.Outcome' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Admission.Outcome

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Admission.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Admission.total

/--
info: 'Minerva.Verification.Intuit.BoundaryFormula.Admission.layout' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Admission.layout

/--
info: 'Minerva.Verification.Intuit.BoundaryFormula.Admission.firstFailure_none_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Admission.firstFailure_none_iff

/--
info: 'Minerva.Verification.Intuit.BoundaryFormula.Admission.returned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Admission.returned

/--
info: 'Minerva.Verification.Intuit.BoundaryFormula.Admission.layout_accept_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Admission.layout_accept_iff

/--
info: 'Minerva.Verification.Intuit.BoundaryFormula.Admission.refusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Admission.refusal

/--
info: 'Minerva.Verification.Intuit.BoundaryFormula.Admission.input_before_sizing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Admission.input_before_sizing

/--
info: 'Minerva.Verification.Intuit.BoundaryFormula.Admission.slots_before_work' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Admission.slots_before_work

/--
info: 'Minerva.Verification.Intuit.BoundaryFormula.Admission.sizing_before_arithmetic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Admission.sizing_before_arithmetic

/--
info: 'Minerva.Verification.Intuit.BoundaryFormula.Admission.reported_work_without_records' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Admission.reported_work_without_records

/--
info: 'Minerva.Verification.Intuit.BoundaryFormula.Admission.reported_work_can_exceed_allowance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Admission.reported_work_can_exceed_allowance
