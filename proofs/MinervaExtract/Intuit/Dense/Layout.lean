import Intuit.Dense.Counts

/-! The generated layout preserves its subject and admits exact machine-sized tables. -/

namespace Intuit.Dense

open Aeneas Aeneas.Std Result ControlFlow WP
open intuit intuit.error

abbrev Subject := intuit.frontier.FrontierQuery
abbrev Limits := intuit.error.Limits

def InputsReady (subject : Subject) (limits : Limits) : Prop :=
  subject.observation.reachability.rows.prefixes.val.length ≤ limits.worlds.val ∧
    subject.query.formula.atoms.val ≤ limits.atoms.val ∧
    subject.query.formula.nodes.val.length ≤ limits.nodes.val ∧
    subject.query.model.frame.access.val.length ≤ limits.cells.val ∧
    subject.query.model.values.val.length ≤ limits.cells.val ∧
    subject.observation.reachability.rows.entries.val.length ≤ limits.cells.val ∧
    subject.query.formula.nodes.val.length ≤ limits.cells.val

theorem preflight (subject : Subject) (limits : Limits) :
    ∃ result, dense.preflight subject limits = ok result ∧
      match result with
      | .Err _ => ¬InputsReady subject limits
      | .Ok _ => InputsReady subject limits := by
  simp only [dense.preflight,
    intuit.frontier.FrontierQuery.impl.query, intuit.query.Query.impl.model,
    intuit.query.Query.impl.formula, intuit.frontier.FrontierQuery.impl.observation,
    intuit.presentation.Presentation.impl.reachability, intuit.reachability.Reachability.impl.rows,
    intuit.rows.Rows.worlds, intuit.formula.Formula.impl.atoms, intuit.formula.Formula.impl.nodes,
    intuit.model.Model.impl.frame, intuit.frame.Frame.accessibility,
    intuit.model.Model.valuation, intuit.rows.Rows.impl.entries, bind_tc_ok]
  by_cases worlds : Slice.len subject.observation.reachability.rows.prefixes > limits.worlds
  · simp only [bound, worlds, ite_true, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]
    exact ⟨_, rfl, fun ready => (not_le_of_gt worlds) ready.1⟩
  · simp only [bound, worlds, ite_false, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
    by_cases atoms : subject.query.formula.atoms > limits.atoms
    · simp only [atoms, ite_true, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]
      exact ⟨_, rfl, fun ready => (not_le_of_gt atoms) ready.2.1⟩
    · simp only [atoms, ite_false, bind_tc_ok]
      by_cases nodes : Slice.len subject.query.formula.nodes > limits.nodes
      · simp only [nodes, ite_true, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]
        exact ⟨_, rfl, fun ready => (not_le_of_gt nodes) ready.2.2.1⟩
      · simp only [nodes, ite_false, bind_tc_ok]
        by_cases access : Slice.len subject.query.model.frame.access > limits.cells
        · simp only [access, ite_true, bind_tc_ok,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]
          exact ⟨_, rfl, fun ready => (not_le_of_gt access) ready.2.2.2.1⟩
        · simp only [access, ite_false, bind_tc_ok]
          by_cases values : Slice.len subject.query.model.values > limits.cells
          · simp only [values, ite_true, bind_tc_ok,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]
            exact ⟨_, rfl, fun ready => (not_le_of_gt values) ready.2.2.2.2.1⟩
          · simp only [values, ite_false, bind_tc_ok]
            by_cases slots : Slice.len subject.observation.reachability.rows.entries > limits.cells
            · simp only [slots, ite_true, bind_tc_ok,
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]
              exact ⟨_, rfl, fun ready => (not_le_of_gt slots) ready.2.2.2.2.2.1⟩
            · simp only [slots, ite_false, bind_tc_ok]
              by_cases formula : Slice.len subject.query.formula.nodes > limits.cells
              · simp only [formula, ite_true]
                exact ⟨_, rfl, fun ready => (not_le_of_gt formula) ready.2.2.2.2.2.2⟩
              · simp only [formula, ite_false]
                exact ⟨_, rfl, le_of_not_gt worlds, le_of_not_gt atoms, le_of_not_gt nodes, le_of_not_gt access, le_of_not_gt values, le_of_not_gt slots, le_of_not_gt formula⟩

def implications (subject : Subject) : ℕ := subject.query.formula.nodes.val.countP isImplication

def pendingWorlds (subject : Subject) : ℕ :=
  subject.observation.reachability.rows.prefixes.val.countP isPending

def signatureBits (subject : Subject) : ℕ := subject.query.formula.atoms.val + implications subject

def assignmentBits (subject : Subject) : ℕ := pendingWorlds subject * implications subject

def sizingWork (subject : Subject) : ℕ :=
  subject.query.formula.nodes.val.length + subject.observation.reachability.rows.prefixes.val.length +
    signatureBits subject + assignmentBits subject

structure Ready (subject : Subject) (limits : Limits) : Prop where
  input : InputsReady subject limits
  signatures : 2 ^ signatureBits subject ≤ limits.cells.val
  cases : 2 ^ assignmentBits subject ≤ limits.cells.val
  work : sizingWork subject ≤ limits.work.val

structure Matches (subject : Subject) (layout : dense.DenseLayout) : Prop where
  retained : layout.subject = subject
  implications : layout.implications.val = Intuit.Dense.implications subject
  pending : layout.pending_worlds.val = pendingWorlds subject
  signatureBits : layout.signature_bits.val = Intuit.Dense.signatureBits subject
  assignmentBits : layout.assignment_bits.val = Intuit.Dense.assignmentBits subject
  signatures : layout.signatures.val = 2 ^ Intuit.Dense.signatureBits subject
  cases : layout.cases.val = 2 ^ Intuit.Dense.assignmentBits subject
  work : layout.sizing_work.val = sizingWork subject

theorem layout (subject : Subject) (limits : Limits) :
    ∃ result, dense.FrontierQuery.dense_layout subject limits = ok result ∧
      match result with
      | .Err _ => ¬Ready subject limits
      | .Ok sized => Matches subject sized ∧ Ready subject limits := by
  rw [dense.FrontierQuery.dense_layout]
  obtain ⟨inputResult, inputRun, inputOutcome⟩ := preflight subject limits
  rw [inputRun]
  simp only [bind_tc_ok]
  cases inputResult with
  | Err refusal =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
    exact ⟨_, rfl, fun ready => inputOutcome ready.input⟩
  | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      intuit.frontier.FrontierQuery.impl.query, intuit.query.Query.impl.formula,
      intuit.frontier.FrontierQuery.impl.observation, intuit.presentation.Presentation.impl.reachability,
      intuit.reachability.Reachability.impl.rows, intuit.formula.Formula.impl.nodes,
      intuit.rows.Rows.impl.prefixes, intuit.formula.Formula.impl.atoms]
    obtain ⟨nodeResult, nodeRun, nodeOutcome⟩ :=
      count_implications subject.query.formula.nodes { remaining := limits.work }
    rw [nodeRun]
    simp only [bind_tc_ok]
    cases nodeResult with
    | Err refusal =>
      simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from, bind_tc_ok]
      refine ⟨_, rfl, ?_⟩
      intro ready
      have fits := ready.work
      have short := nodeOutcome.2
      dsimp [sizingWork] at fits
      dsimp at short
      omega
    | Ok nodePair =>
      rcases nodePair with ⟨nodeCount, nodeBudget⟩
      obtain ⟨nodeExact, nodeWork⟩ := nodeOutcome
      dsimp at nodeExact nodeWork
      simp only [bind_tc_ok, uncurry_apply_pair]
      obtain ⟨rowResult, rowRun, rowOutcome⟩ :=
        count_pending subject.observation.reachability.rows.prefixes nodeBudget
      rw [rowRun]
      simp only [bind_tc_ok]
      cases rowResult with
      | Err refusal =>
        simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, bind_tc_ok]
        refine ⟨_, rfl, ?_⟩
        intro ready
        have fits := ready.work
        have short := rowOutcome.2
        dsimp [sizingWork] at fits
        omega
      | Ok rowPair =>
        rcases rowPair with ⟨rowCount, rowBudget⟩
        obtain ⟨rowExact, rowWork⟩ := rowOutcome
        dsimp at rowExact rowWork
        simp only [bind_tc_ok, uncurry_apply_pair]
        obtain ⟨bitResult, bitRun, bitOutcome⟩ :=
          coordinates subject.query.formula.atoms nodeCount rowCount
        rw [bitRun]
        simp only [bind_tc_ok]
        cases bitResult with
        | Err refusal =>
          simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            core.convert.FromSame.from, bind_tc_ok]
          refine ⟨_, rfl, ?_⟩
          intro ready
          have fits := ready.work
          have capacity := limits.work.hBounds
          dsimp [sizingWork, signatureBits, assignmentBits, implications, pendingWorlds] at fits
          rw [← nodeExact, ← rowExact] at fits
          rcases bitOutcome.2 with overflow | overflow <;> scalar_tac
        | Ok bitPair =>
          rcases bitPair with ⟨signatureWidth, caseWidth⟩
          obtain ⟨signatureWidthValue, caseWidthValue⟩ := bitOutcome
          have signatureWidthExact : signatureWidth.val = signatureBits subject := by
            simpa [signatureBits, implications, nodeExact] using signatureWidthValue
          have caseWidthExact : caseWidth.val = assignmentBits subject := by
            simpa [assignmentBits, pendingWorlds, implications, nodeExact, rowExact] using caseWidthValue
          simp only [bind_tc_ok, uncurry_apply_pair]
          obtain ⟨signatureResult, signatureRun, signatureOutcome⟩ := power signatureWidth limits.cells rowBudget
          simp only [PowerOutcome, signatureWidthExact] at signatureOutcome
          rw [signatureRun]
          simp only [bind_tc_ok]
          cases signatureResult with
          | Err refusal =>
            simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              core.convert.FromSame.from, bind_tc_ok]
            refine ⟨_, rfl, ?_⟩
            intro ready
            rcases signatureOutcome with short | overflow | excessive
            · have fits := ready.work
              dsimp [sizingWork] at fits
              omega
            · have fits := ready.signatures
              have capacity := limits.cells.hBounds
              scalar_tac
            · have fits := ready.signatures
              omega
          | Ok signaturePair =>
            rcases signaturePair with ⟨signatureCount, signatureBudget⟩
            obtain ⟨signatureExact, signatureBound, signatureWork⟩ := signatureOutcome
            dsimp at signatureExact signatureBound signatureWork
            simp only [bind_tc_ok, uncurry_apply_pair]
            obtain ⟨caseResult, caseRun, caseOutcome⟩ := power caseWidth limits.cells signatureBudget
            simp only [PowerOutcome, caseWidthExact] at caseOutcome
            rw [caseRun]
            simp only [bind_tc_ok]
            cases caseResult with
            | Err refusal =>
              simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                core.convert.FromSame.from, bind_tc_ok]
              refine ⟨_, rfl, ?_⟩
              intro ready
              rcases caseOutcome with short | overflow | excessive
              · have fits := ready.work
                dsimp [sizingWork] at fits
                omega
              · have fits := ready.cases
                have capacity := limits.cells.hBounds
                scalar_tac
              · have fits := ready.cases
                omega
            | Ok casePair =>
              rcases casePair with ⟨caseCount, finalBudget⟩
              obtain ⟨caseExact, caseBound, caseWork⟩ := caseOutcome
              dsimp at caseExact caseBound caseWork
              simp only [bind_tc_ok, uncurry_apply_pair]
              have consumed : finalBudget.remaining.val + sizingWork subject = limits.work.val := by
                dsimp [sizingWork]
                omega
              obtain ⟨used, usedRun, usedValue⟩ := spec_imp_exists
                (Std.Usize.sub_spec (x := limits.work) (y := finalBudget.remaining) (by scalar_tac))
              have usedExact : used.val = sizingWork subject := by
                have difference := usedValue.1
                omega
              rw [usedRun]
              simp only [bind_tc_ok]
              refine ⟨_, rfl, ?_, ?_⟩
              · exact ⟨rfl, nodeExact, rowExact, signatureWidthExact, caseWidthExact,
                  signatureExact, caseExact, usedExact⟩
              · exact ⟨inputOutcome, by omega, by omega, by omega⟩

theorem layout_accept_iff (subject : Subject) (limits : Limits) :
    (∃ sized, dense.FrontierQuery.dense_layout subject limits = ok (.Ok sized)) ↔ Ready subject limits := by
  obtain ⟨result, run, outcome⟩ := layout subject limits
  rw [run]
  cases result with
  | Err refusal =>
    constructor
    · rintro ⟨_, impossible⟩; cases impossible
    · intro ready; exact False.elim (outcome ready)
  | Ok sized =>
    constructor
    · intro _; exact outcome.2
    · intro _; exact ⟨sized, rfl⟩

theorem layout_sound (subject : Subject) (limits : Limits) (sized : dense.DenseLayout)
    (accepted : dense.FrontierQuery.dense_layout subject limits = ok (.Ok sized)) :
    Matches subject sized ∧ Ready subject limits := by
  obtain ⟨result, run, outcome⟩ := layout subject limits
  rw [run] at accepted
  cases result with
  | Err refusal => cases accepted
  | Ok actual => cases accepted; exact outcome

end Intuit.Dense

/-- info: 'Intuit.Dense.preflight' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.preflight

/-- info: 'Intuit.Dense.layout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.layout

/-- info: 'Intuit.Dense.layout_accept_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.layout_accept_iff

/-- info: 'Intuit.Dense.layout_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.layout_sound
