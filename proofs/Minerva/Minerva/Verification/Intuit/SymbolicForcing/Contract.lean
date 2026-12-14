import Minerva.Verification.Intuit.SymbolicForcing.Prepare
import Minerva.Verification.Intuit.SymbolicForcing.Neutral
import Minerva.Verification.Intuit.SymbolicForcing.Rows
import Minerva.Verification.Intuit.SymbolicForcing.Query
import Minerva.Verification.Intuit.SymbolicForcing.Readiness

/-! Actual constructor outcomes bind admission, ordered checks, retained data and query meaning. -/

namespace Minerva.Verification.Intuit.SymbolicForcing.Contract

open Aeneas Aeneas.Std Result WP intuit
open Representation Minerva.Intuit.SymbolicForcing

def work (program : formula.Formula) (weights demands : Slice Std.Usize)
    (layout : symbolic.check.Layout) : Nat :=
  Prepare.work program weights demands + layout.masks.val * (1 + layout.weights.val.length) +
    Neutral.work layout + layout.cells.val +
    Rows.workPrefix (Rows.nodeWork layout) layout.formula.nodes.val.length

def implicationBit (program : formula.Formula) (index : Nat) : Nat :=
  match program.nodes.val.getD index .Bottom with
  | .Imp _ _ => 1
  | _ => 0

def implications (program : formula.Formula) : Nat :=
  ∑ index ∈ Finset.range program.nodes.val.length, implicationBit program index

def gcdWork (demands : Slice Std.Usize) : Nat :=
  ∑ index ∈ Finset.range demands.val.length,
    Gcd.steps (Demands.modulus demands index) (Demands.value demands index)

def closedWork (program : formula.Formula) (demands : Slice Std.Usize) (masks delta : Nat) : Nat :=
  2 * program.atoms.val + demands.val.length + gcdWork demands +
    (program.nodes.val.length + 1) * masks * (program.atoms.val + 1) +
    delta * (demands.val.length + 3) + program.nodes.val.length +
    2 * program.nodes.val.length * masks * delta +
    implications program * masks * delta * (delta + program.atoms.val)

theorem demands_work_eq (demands : Slice Std.Usize) (stop : Nat) :
    Demands.work demands stop = stop + ∑ index ∈ Finset.range stop,
      Gcd.steps (Demands.modulus demands index) (Demands.value demands index) := by
  induction stop with
  | zero => simp [Demands.work]
  | succ stop ih => simp only [Demands.work, ih, Finset.sum_range_succ]; omega

theorem rows_work_eq (layout : symbolic.check.Layout) :
    Rows.workPrefix (Rows.nodeWork layout) layout.formula.nodes.val.length =
      layout.formula.nodes.val.length * (1 + layout.masks.val *
        (1 + layout.weights.val.length + layout.delta.val)) +
      implications layout.formula * layout.masks.val * layout.delta.val *
        (layout.delta.val + layout.weights.val.length) := by
  have nodeWork (index : Nat) : Rows.nodeWork layout index =
      1 + layout.masks.val * (1 + layout.weights.val.length + layout.delta.val) +
        layout.masks.val * layout.delta.val * Rows.equationWork layout index := by
    simp [Rows.nodeWork, Rows.maskWork, Rows.workPrefix]
    ring_nf
  have equationWork (index : Nat) : Rows.equationWork layout index =
      implicationBit layout.formula index * (layout.delta.val + layout.weights.val.length) := by
    unfold Rows.equationWork implicationBit
    cases layout.formula.nodes.val.getD index .Bottom <;> simp
  unfold Rows.workPrefix implications
  simp_rw [nodeWork, equationWork]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
    Finset.sum_mul]
  ring_nf

theorem work_eq_closed (program : formula.Formula) (weights demands : Slice Std.Usize)
    (candidate : symbolic.SymbolicCandidate) (layout : symbolic.check.Layout) (prepared : Prepared layout)
    (retained : Prepare.Retained layout program weights demands candidate) :
    work program weights demands layout = closedWork program demands layout.masks.val layout.delta.val := by
  rcases retained with ⟨rfl, rfl, rfl, _⟩
  rw [work, rows_work_eq, Prepare.work, demands_work_eq, prepared.weightsLength, prepared.cellsEq]
  unfold closedWork gcdWork Neutral.work
  ring_nf

def Checks (layout : symbolic.check.Layout) (candidate : symbolic.SymbolicCandidate) : Prop :=
  Readiness.PhaseGood layout ∧ Readiness.NeutralGood layout candidate ∧
    (∀ position, position < layout.cells.val → Rows.PayloadValid layout candidate position) ∧
    (∀ node, node < layout.formula.nodes.val.length → Rows.NodeGood layout candidate node)

def Ready (program : formula.Formula) (weights demands : Slice Std.Usize)
    (candidate : symbolic.SymbolicCandidate) (limits : error.Limits) : Prop :=
  ∃ layout : symbolic.check.Layout, ∃ _ : Prepared layout, ∃ _ : Tables layout candidate,
    Prepare.Retained layout program weights demands candidate ∧
    Prepare.Inputs program weights demands candidate limits ∧ layout.cells.val ≤ limits.cells.val ∧
    Checks layout candidate ∧ work program weights demands layout ≤ limits.work.val

def Success (program : formula.Formula) (weights demands : Slice Std.Usize)
    (candidate : symbolic.SymbolicCandidate) (limits : error.Limits)
    (artifact : symbolic.SymbolicArtifact) : Prop :=
  artifact.evidence = candidate ∧
    ∃ prepared : Prepared artifact.layout, ∃ tables : Tables artifact.layout artifact.evidence,
      Prepare.Retained artifact.layout program weights demands candidate ∧
      Prepare.Inputs program weights demands candidate limits ∧
      artifact.layout.cells.val ≤ limits.cells.val ∧
      Checks artifact.layout artifact.evidence ∧
      (Representation.artifact prepared tables).Accepted (cost prepared) (menu prepared)
        (menu_nonempty prepared) ∧
      artifact.work.val = work program weights demands artifact.layout ∧
      work program weights demands artifact.layout ≤ limits.work.val

inductive Failure (program : formula.Formula) (weights demands : Slice Std.Usize)
    (candidate : symbolic.SymbolicCandidate) (limits : error.Limits) :
    symbolic.error.SymbolicError → Prop where
  | prepare {failure : symbolic.error.SymbolicError}
      (failed : Prepare.Outcome program weights demands candidate limits ⟨limits.work⟩ (.Err failure)) :
      Failure program weights demands candidate limits failure
  | phase {failure : symbolic.error.SymbolicError} (layout : symbolic.check.Layout)
      (afterPrepare : error.Budget) (prepared : Prepared layout) (tables : Tables layout candidate)
      (preparation : Prepare.LayoutFacts program weights demands candidate limits ⟨limits.work⟩
        (layout, afterPrepare))
      (failed : Phase.Outcome prepared afterPrepare (.Err failure)) :
      Failure program weights demands candidate limits failure
  | neutral {failure : symbolic.error.SymbolicError} (layout : symbolic.check.Layout)
      (afterPrepare : error.Budget) (prepared : Prepared layout) (tables : Tables layout candidate)
      (preparation : Prepare.LayoutFacts program weights demands candidate limits ⟨limits.work⟩
        (layout, afterPrepare)) (afterPhase : error.Budget)
      (phase : Phase.Outcome prepared afterPrepare (.Ok afterPhase))
      (failed : Neutral.Outcome prepared tables afterPhase (.Err failure)) :
      Failure program weights demands candidate limits failure
  | payloads {failure : symbolic.error.SymbolicError} (layout : symbolic.check.Layout)
      (afterPrepare : error.Budget) (prepared : Prepared layout) (tables : Tables layout candidate)
      (preparation : Prepare.LayoutFacts program weights demands candidate limits ⟨limits.work⟩
        (layout, afterPrepare)) (afterPhase : error.Budget)
      (phase : Phase.Outcome prepared afterPrepare (.Ok afterPhase)) (afterNeutral : error.Budget)
      (neutral : Neutral.Outcome prepared tables afterPhase (.Ok afterNeutral))
      (failed : Rows.PayloadOutcome layout candidate afterNeutral (.Err failure)) :
      Failure program weights demands candidate limits failure
  | rows {failure : symbolic.error.SymbolicError} (layout : symbolic.check.Layout)
      (afterPrepare : error.Budget) (prepared : Prepared layout) (tables : Tables layout candidate)
      (preparation : Prepare.LayoutFacts program weights demands candidate limits ⟨limits.work⟩
        (layout, afterPrepare)) (afterPhase : error.Budget)
      (phase : Phase.Outcome prepared afterPrepare (.Ok afterPhase)) (afterNeutral : error.Budget)
      (neutral : Neutral.Outcome prepared tables afterPhase (.Ok afterNeutral)) (afterPayloads : error.Budget)
      (payloads : Rows.PayloadOutcome layout candidate afterNeutral (.Ok afterPayloads))
      (failed : Rows.CheckOutcome layout candidate afterPayloads (.Err failure)) :
      Failure program weights demands candidate limits failure

def Outcome (program : formula.Formula) (weights demands : Slice Std.Usize)
    (candidate : symbolic.SymbolicCandidate) (limits : error.Limits)
    (result : core.result.Result symbolic.SymbolicArtifact symbolic.error.SymbolicError) : Prop :=
  match result with
  | .Ok artifact => Success program weights demands candidate limits artifact
  | .Err failure => Failure program weights demands candidate limits failure

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
theorem run (program : formula.Formula) (weights demands : Slice Std.Usize)
    (candidate : symbolic.SymbolicCandidate) (limits : error.Limits)
    (valid : Intuit.Formula.Valid program.atoms.val program.nodes)
    (nonempty : program.nodes.val.length ≠ 0) :
    ∃ result, symbolic.Formula.check_symbolic program weights demands candidate limits = ok result ∧
      Outcome program weights demands candidate limits result := by
  rw [symbolic.Formula.check_symbolic]
  obtain ⟨preparationResult, preparationRun, preparationOutcome⟩ :=
    Prepare.check program weights demands candidate limits ⟨limits.work⟩ valid nonempty
  rw [preparationRun]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  cases preparationResult with
  | Err failure =>
    simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
    exact ⟨_, rfl, Failure.prepare preparationOutcome⟩
  | Ok pair =>
    rcases pair with ⟨layout, afterPrepare⟩
    simp only [bind_tc_ok, Std.uncurry]
    rcases preparationOutcome with ⟨facts, tables⟩
    let prepared := facts.2.1
    obtain ⟨phaseResult, phaseRun, phaseOutcome⟩ := Phase.phase prepared afterPrepare
    rw [phaseRun]
    simp only [bind_tc_ok]
    cases phaseResult with
    | Err failure =>
      simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from, bind_tc_ok]
      exact ⟨_, rfl, Failure.phase layout afterPrepare prepared tables facts phaseOutcome⟩
    | Ok afterPhase =>
      simp only [bind_tc_ok]
      obtain ⟨neutralResult, neutralRun, neutralOutcome⟩ := Neutral.check prepared tables afterPhase
      rw [neutralRun]
      simp only [bind_tc_ok]
      cases neutralResult with
      | Err failure =>
        simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, bind_tc_ok]
        exact ⟨_, rfl, Failure.neutral layout afterPrepare prepared tables facts afterPhase
          phaseOutcome neutralOutcome⟩
      | Ok afterNeutral =>
        simp only [bind_tc_ok]
        obtain ⟨payloadResult, payloadRun, payloadOutcome⟩ := Rows.payloads prepared tables afterNeutral
        rw [payloadRun]
        simp only [bind_tc_ok]
        cases payloadResult with
        | Err failure =>
          simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            core.convert.FromSame.from, bind_tc_ok]
          exact ⟨_, rfl, Failure.payloads layout afterPrepare prepared tables facts afterPhase
            phaseOutcome afterNeutral neutralOutcome payloadOutcome⟩
        | Ok afterPayloads =>
          simp only [bind_tc_ok]
          obtain ⟨rowsResult, rowsRun, rowsOutcome⟩ := Rows.check prepared tables afterPayloads
          rw [rowsRun]
          simp only [bind_tc_ok]
          cases rowsResult with
          | Err failure =>
            simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              core.convert.FromSame.from, bind_tc_ok]
            exact ⟨_, rfl, Failure.rows layout afterPrepare prepared tables facts afterPhase
              phaseOutcome afterNeutral neutralOutcome afterPayloads payloadOutcome rowsOutcome⟩
          | Ok remaining =>
            simp only [bind_tc_ok]
            simp only [Phase.Outcome] at phaseOutcome
            simp only [Neutral.Outcome] at neutralOutcome
            simp only [Rows.PayloadOutcome] at payloadOutcome
            simp only [Rows.CheckOutcome, Rows.ScanOutcome] at rowsOutcome
            have account : remaining.remaining.val + work program weights demands layout = limits.work.val := by
              have preparationAccount := facts.2.2.2.2
              have phaseAccount := phaseOutcome.2
              have neutralAccount := neutralOutcome.2
              have payloadAccount := payloadOutcome.2
              have rowsAccount := rowsOutcome.2
              dsimp only at preparationAccount
              unfold work
              omega
            obtain ⟨spent, subtraction, spentValue⟩ := spec_imp_exists
              (Std.Usize.sub_spec (x := limits.work) (y := remaining.remaining) (by scalar_tac))
            rw [subtraction]
            simp only [bind_tc_ok]
            refine ⟨_, rfl, rfl, prepared, tables, facts.1, facts.2.2.1, facts.2.2.2.1, ?_, ?_, ?_, ?_⟩
            · exact ⟨Readiness.phase_good prepared phaseOutcome.1,
                Readiness.neutral_good prepared tables afterPhase afterNeutral neutralRun,
                payloadOutcome.1, rowsOutcome.1⟩
            · exact ⟨phaseOutcome.1, neutralOutcome.1,
                fun node => Rows.payload_valid prepared tables payloadOutcome.1 node,
                Rows.program_equations prepared tables rowsOutcome.1⟩
            · change spent.val = work program weights demands layout
              have exactSpent : spent.val = limits.work.val - remaining.remaining.val := by
                simpa only using spentValue.1
              omega
            · change work program weights demands layout ≤ limits.work.val
              omega

theorem root (program : formula.Formula) (weights demands : Slice Std.Usize)
    (candidate : symbolic.SymbolicCandidate) (limits : error.Limits)
    (valid : Intuit.Formula.Valid program.atoms.val program.nodes)
    (nonempty : program.nodes.val.length ≠ 0) :
    ∃ result, intuit_symbolic_check_extraction_root program weights demands candidate limits = ok result ∧
      Outcome program weights demands candidate limits result :=
  run program weights demands candidate limits valid nonempty

theorem from_formula (atoms : Std.Usize) (nodes : Slice formula.Node)
    (formulaLimits : error.Limits) (program : formula.Formula)
    (constructed : formula.Formula.new atoms nodes formulaLimits = ok (.Ok program))
    (weights demands : Slice Std.Usize) (candidate : symbolic.SymbolicCandidate) (limits : error.Limits) :
    ∃ result, intuit_symbolic_check_extraction_root program weights demands candidate limits = ok result ∧
      Outcome program weights demands candidate limits result := by
  rcases (Intuit.Formula.new_eq_ok_iff atoms nodes formulaLimits program).mp constructed with ⟨rfl, ready⟩
  exact root _ weights demands candidate limits ready.2.2.2.1 ready.2.2.1

theorem success (program : formula.Formula) (weights demands : Slice Std.Usize)
    (candidate : symbolic.SymbolicCandidate) (limits : error.Limits)
    (valid : Intuit.Formula.Valid program.atoms.val program.nodes)
    (nonempty : program.nodes.val.length ≠ 0) (artifact : symbolic.SymbolicArtifact)
    (returned : intuit_symbolic_check_extraction_root program weights demands candidate limits = ok (.Ok artifact)) :
    Success program weights demands candidate limits artifact := by
  obtain ⟨result, actual, outcome⟩ := root program weights demands candidate limits valid nonempty
  rw [returned] at actual
  cases actual
  exact outcome

theorem success_iff (program : formula.Formula) (weights demands : Slice Std.Usize)
    (candidate : symbolic.SymbolicCandidate) (limits : error.Limits)
    (valid : Intuit.Formula.Valid program.atoms.val program.nodes)
    (nonempty : program.nodes.val.length ≠ 0) :
    (∃ artifact, intuit_symbolic_check_extraction_root program weights demands candidate limits = ok (.Ok artifact)) ↔
      Ready program weights demands candidate limits := by
  constructor
  · rintro ⟨artifact, returned⟩
    have accepted := success program weights demands candidate limits valid nonempty artifact returned
    rcases accepted with ⟨rfl, prepared, tables, retained, inputs, cells, checks, _, _, enough⟩
    exact ⟨artifact.layout, prepared, tables, retained, inputs, cells, checks, enough⟩
  · rintro ⟨layout, prepared, tables, retained, inputs, cells, checks, enough⟩
    rcases retained with ⟨rfl, rfl, rfl, phaseEq⟩
    obtain ⟨afterPrepare, prepareRun, prepareAccount⟩ := Readiness.prepare layout prepared candidate tables
      limits inputs phaseEq cells ⟨limits.work⟩ (by dsimp only; unfold work at enough; omega)
    obtain ⟨afterPhase, phaseRun, phaseOutcome⟩ := Readiness.phase prepared afterPrepare checks.1
      (by unfold work at enough; dsimp only at prepareAccount; omega)
    simp only [Phase.Outcome] at phaseOutcome
    obtain ⟨afterNeutral, neutralRun, neutralOutcome⟩ := Readiness.neutral prepared tables afterPhase checks.2.1
      (by unfold work at enough; dsimp only at prepareAccount; omega)
    simp only [Neutral.Outcome] at neutralOutcome
    obtain ⟨afterPayloads, payloadRun⟩ := (Rows.payloads_success_iff prepared tables afterNeutral).mpr
      ⟨checks.2.2.1, by unfold work at enough; dsimp only at prepareAccount; omega⟩
    obtain ⟨payloadResult, payloadActual, payloadOutcome⟩ := Rows.payloads prepared tables afterNeutral
    rw [payloadRun] at payloadActual
    cases payloadActual
    simp only [Rows.PayloadOutcome] at payloadOutcome
    obtain ⟨remaining, rowsRun⟩ := (Rows.check_success_iff prepared tables afterPayloads).mpr
      ⟨checks.2.2.2, by unfold work at enough; dsimp only at prepareAccount; omega⟩
    obtain ⟨rowsResult, rowsActual, rowsOutcome⟩ := Rows.check prepared tables afterPayloads
    rw [rowsRun] at rowsActual
    cases rowsActual
    simp only [Rows.CheckOutcome, Rows.ScanOutcome] at rowsOutcome
    have account : remaining.remaining.val + work layout.formula layout.weights layout.demands layout = limits.work.val := by
      unfold work
      dsimp only at prepareAccount
      omega
    obtain ⟨spent, subtraction, _⟩ := spec_imp_exists
      (Std.Usize.sub_spec (x := limits.work) (y := remaining.remaining) (by scalar_tac))
    rw [intuit_symbolic_check_extraction_root, symbolic.Formula.check_symbolic, prepareRun]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Std.uncurry]
    rw [phaseRun]
    simp only [bind_tc_ok]
    rw [neutralRun]
    simp only [bind_tc_ok]
    rw [payloadRun]
    simp only [bind_tc_ok]
    rw [rowsRun]
    simp only [bind_tc_ok]
    rw [subtraction]
    exact ⟨_, rfl⟩

theorem ready_iff_closed (program : formula.Formula) (weights demands : Slice Std.Usize)
    (candidate : symbolic.SymbolicCandidate) (limits : error.Limits) :
    Ready program weights demands candidate limits ↔
      ∃ layout : symbolic.check.Layout, ∃ _ : Prepared layout, ∃ _ : Tables layout candidate,
        Prepare.Retained layout program weights demands candidate ∧
        Prepare.Inputs program weights demands candidate limits ∧ layout.cells.val ≤ limits.cells.val ∧
        Checks layout candidate ∧ closedWork program demands layout.masks.val layout.delta.val ≤ limits.work.val := by
  constructor
  · rintro ⟨layout, prepared, tables, retained, inputs, cells, checks, enough⟩
    exact ⟨layout, prepared, tables, retained, inputs, cells, checks,
      by simpa only [work_eq_closed program weights demands candidate layout prepared retained] using enough⟩
  · rintro ⟨layout, prepared, tables, retained, inputs, cells, checks, enough⟩
    exact ⟨layout, prepared, tables, retained, inputs, cells, checks,
      by simpa only [work_eq_closed program weights demands candidate layout prepared retained] using enough⟩

theorem accepted_of_success (program : formula.Formula) (weights demands : Slice Std.Usize)
    (candidate : symbolic.SymbolicCandidate) (limits : error.Limits) (artifact : symbolic.SymbolicArtifact)
    (successful : Success program weights demands candidate limits artifact)
    (prepared : Prepared artifact.layout) (tables : Tables artifact.layout artifact.evidence) :
    (Representation.artifact prepared tables).Accepted (cost prepared) (menu prepared) (menu_nonempty prepared) := by
  rcases successful with ⟨_, _, _, _, _, _, _, accepted, _, _⟩
  exact accepted

universe u v

theorem query_forces_iff {State : Type u} {Return : Type v}
    (program : formula.Formula) (weights demands : Slice Std.Usize) (candidate : symbolic.SymbolicCandidate)
    (constructorLimits : error.Limits) (artifact : symbolic.SymbolicArtifact)
    (successful : Success program weights demands candidate constructorLimits artifact)
    (prepared : Prepared artifact.layout) (tables : Tables artifact.layout artifact.evidence)
    (e : Minerva.Intuit.WeightedObserver.Execution (Fin artifact.layout.formula.atoms.val) State Return)
    (policy : e.GlobalMenu (cost prepared) (menu prepared)) (uniform : e.Uniform (cost prepared))
    (source : State) (node mask credit : Std.Usize) (limits : error.Limits)
    (nodeBound : node.val < artifact.layout.formula.nodes.val.length)
    (maskBound : mask.val < artifact.layout.masks.val)
    (present : e.present source = Encoding.decodeMask ⟨mask.val, by rw [← prepared.masksEq]; exact maskBound⟩)
    (sourceCredit : e.credit source = credit.val) (answer : symbolic.query.SymbolicAnswer)
    (returned : intuit_symbolic_query_extraction_root artifact node mask credit limits = ok (.Ok answer)) :
    answer.forced = true ↔
      (e.model (cost prepared) policy.covered).Forces ⟨source⟩
        ((code prepared).formulas ⟨node.val, nodeBound⟩) := by
  have accepted := accepted_of_success program weights demands candidate constructorLimits artifact successful prepared tables
  rcases Query.success artifact prepared tables node mask credit limits answer returned with
    ⟨_, _, inPhase, _, _, _, _, forced, _, _⟩
  have rawScope := (Query.inPhase_iff_scope artifact prepared mask credit maskBound).mp inPhase
  have scope : (Representation.artifact prepared tables).InScope (cost prepared) (menu prepared)
      (menu_nonempty prepared) (e.present source) (e.credit source) := by
    simpa only [Artifact.InScope, Representation.artifact, present, sourceCredit] using rawScope
  rw [forced, Query.forcedValue_eq artifact prepared tables node mask credit nodeBound maskBound, ← present, ← sourceCredit]
  exact accepted_query_iff (cost prepared) (menu prepared) (menu_nonempty prepared) e policy uniform
    (code prepared) (Representation.artifact prepared tables) accepted source scope ⟨node.val, nodeBound⟩

theorem query_notForced_iff {State : Type u} {Return : Type v}
    (program : formula.Formula) (weights demands : Slice Std.Usize) (candidate : symbolic.SymbolicCandidate)
    (constructorLimits : error.Limits) (artifact : symbolic.SymbolicArtifact)
    (successful : Success program weights demands candidate constructorLimits artifact)
    (prepared : Prepared artifact.layout) (tables : Tables artifact.layout artifact.evidence)
    (e : Minerva.Intuit.WeightedObserver.Execution (Fin artifact.layout.formula.atoms.val) State Return)
    (policy : e.GlobalMenu (cost prepared) (menu prepared)) (uniform : e.Uniform (cost prepared))
    (source : State) (node mask credit : Std.Usize) (limits : error.Limits)
    (nodeBound : node.val < artifact.layout.formula.nodes.val.length)
    (maskBound : mask.val < artifact.layout.masks.val)
    (present : e.present source = Encoding.decodeMask ⟨mask.val, by rw [← prepared.masksEq]; exact maskBound⟩)
    (sourceCredit : e.credit source = credit.val) (answer : symbolic.query.SymbolicAnswer)
    (returned : intuit_symbolic_query_extraction_root artifact node mask credit limits = ok (.Ok answer)) :
    answer.forced = false ↔
      ¬ (e.model (cost prepared) policy.covered).Forces ⟨source⟩
        ((code prepared).formulas ⟨node.val, nodeBound⟩) := by
  have exactTrue := query_forces_iff program weights demands candidate constructorLimits artifact successful
    prepared tables e policy uniform source node mask credit limits nodeBound maskBound present sourceCredit answer returned
  constructor
  · intro falseAnswer forces
    have trueAnswer := exactTrue.mpr forces
    rw [falseAnswer] at trueAnswer
    cases trueAnswer
  · intro absent
    cases value : answer.forced with
    | false => rfl
    | true => exact False.elim (absent (exactTrue.mp value))

end Minerva.Verification.Intuit.SymbolicForcing.Contract

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Contract.work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Contract.work

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Contract.implicationBit' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Contract.implicationBit

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Contract.implications' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Contract.implications

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Contract.gcdWork' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Contract.gcdWork

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Contract.closedWork' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Contract.closedWork

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Contract.demands_work_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Contract.demands_work_eq

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Contract.rows_work_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Contract.rows_work_eq

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Contract.work_eq_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Contract.work_eq_closed

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Contract.Checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Contract.Checks

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Contract.Ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Contract.Ready

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Contract.Success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Contract.Success

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Contract.Failure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Contract.Failure

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Contract.Outcome' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Contract.Outcome

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Contract.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Contract.run

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Contract.root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Contract.root

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Contract.from_formula' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Contract.from_formula

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Contract.success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Contract.success

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Contract.success_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Contract.success_iff

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Contract.ready_iff_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Contract.ready_iff_closed

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Contract.accepted_of_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Contract.accepted_of_success

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Contract.query_forces_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Contract.query_forces_iff

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Contract.query_notForced_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Contract.query_notForced_iff
