import Intuit.Cnf.Counts

/-! Exact arithmetic and admission for the generated encoder layout. -/

namespace Intuit.Cnf

open Aeneas Aeneas.Std Result intuit

def work (nodes : List formula.Node) : ℕ :=
  2 * nodes.length + (1 + total nodes Prod.fst) + (1 + total nodes Prod.snd)

structure LayoutMatches (atoms : Std.Usize) (nodes : Slice formula.Node) (layout : cnf.CnfLayout) : Prop where
  «variables» : layout.«variables».val = atoms.val + nodes.val.length
  clauses : layout.clauses.val = 1 + total nodes.val Prod.fst
  literals : layout.literals.val = 1 + total nodes.val Prod.snd
  work : layout.work.val = Cnf.work nodes.val

theorem dimensions (atoms : Std.Usize) (nodes : Slice formula.Node) :
    ∃ result, cnf.dimensions atoms nodes = ok result ∧
      match result with
      | .Err _ => Usize.max < atoms.val + nodes.val.length ∨ Usize.max < work nodes.val
      | .Ok layout => LayoutMatches atoms nodes layout := by
  rw [cnf.dimensions]
  obtain ⟨varResult, varRun, varOutcome⟩ := add atoms (Slice.len nodes)
  rw [varRun]
  simp only [bind_tc_ok]
  cases varResult with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
    exact ⟨_, rfl, Or.inl (by simpa using varOutcome)⟩
  | Ok variableCount =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    obtain ⟨countResult, countRun, countOutcome⟩ := counts nodes
    rw [countRun]
    simp only [bind_tc_ok]
    cases countResult with
    | Err e =>
      simp only [
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from, bind_tc_ok]
      refine ⟨_, rfl, Or.inr ?_⟩
      dsimp [work]
      rcases countOutcome with overflow | overflow <;> omega
    | Ok pair =>
      simp only [bind_tc_ok]
      obtain ⟨visitResult, visitRun, visitOutcome⟩ := add (Slice.len nodes) (Slice.len nodes)
      rw [visitRun]
      simp only [bind_tc_ok]
      cases visitResult with
      | Err e =>
        simp only [
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, bind_tc_ok]
        exact ⟨_, rfl, Or.inr (by dsimp [work]; simp only [Slice.len_val, Slice.length] at visitOutcome; omega)⟩
      | Ok visits =>
        simp only [bind_tc_ok]
        obtain ⟨firstResult, firstRun, firstOutcome⟩ := add visits pair.clauses
        rw [firstRun]
        simp only [bind_tc_ok]
        cases firstResult with
        | Err e =>
          simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            core.convert.FromSame.from, bind_tc_ok]
          refine ⟨_, rfl, Or.inr ?_⟩
          dsimp [work]
          dsimp [Counted] at countOutcome
          simp only [Slice.len_val, Slice.length] at visitOutcome
          omega
        | Ok first =>
          simp only [bind_tc_ok]
          obtain ⟨workResult, workRun, workOutcome⟩ := add first pair.literals
          rw [workRun]
          simp only [bind_tc_ok]
          cases workResult with
          | Err e =>
            simp only [
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              core.convert.FromSame.from, bind_tc_ok]
            refine ⟨_, rfl, Or.inr ?_⟩
            dsimp [work]
            dsimp [Counted] at countOutcome
            simp only [Slice.len_val, Slice.length] at visitOutcome
            omega
          | Ok used =>
            simp only [bind_tc_ok]
            refine ⟨_, rfl, ?_, countOutcome.1, countOutcome.2, ?_⟩
            · simpa using varOutcome
            · dsimp [work]
              dsimp [Counted] at countOutcome
              simp only [Slice.len_val, Slice.length] at visitOutcome
              omega

structure LayoutReady (F : formula.Formula) (limits : error.Limits) : Prop where
  atoms : F.atoms.val ≤ limits.atoms.val
  nodes : F.nodes.val.length ≤ limits.nodes.val
  scan : F.nodes.val.length ≤ limits.work.val
  «variables» : F.atoms.val + F.nodes.val.length ≤ limits.cells.val
  clauses : 1 + total F.nodes.val Prod.fst ≤ limits.cells.val
  literals : 1 + total F.nodes.val Prod.snd ≤ limits.cells.val
  work : Cnf.work F.nodes.val ≤ Usize.max

theorem layout (F : formula.Formula) (limits : error.Limits) :
    ∃ result, cnf.Formula.cnf_layout F limits = ok result ∧
      match result with
      | .Err _ => ¬LayoutReady F limits
      | .Ok layout => LayoutMatches F.atoms F.nodes layout ∧ LayoutReady F limits := by
  simp only [cnf.Formula.cnf_layout, error.bound]
  by_cases ha : F.atoms > limits.atoms
  · simp only [ha, ite_true, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]
    exact ⟨_, rfl, fun ready => (not_le_of_gt ha) ready.atoms⟩
  · simp only [ha, ite_false, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
    by_cases hn : Slice.len F.nodes > limits.nodes
    · simp only [hn, ite_true, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]
      exact ⟨_, rfl, fun ready => (not_le_of_gt hn) ready.nodes⟩
    · simp only [hn, ite_false, bind_tc_ok]
      by_cases hw : Slice.len F.nodes > limits.work
      · simp only [hw, ite_true, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]
        exact ⟨_, rfl, fun ready => (not_le_of_gt hw) ready.scan⟩
      · simp only [hw, ite_false, bind_tc_ok]
        obtain ⟨dimensionResult, dimensionRun, dimensionOutcome⟩ := dimensions F.atoms F.nodes
        rw [dimensionRun]
        simp only [bind_tc_ok]
        cases dimensionResult with
        | Err e =>
          simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            core.convert.FromSame.from, bind_tc_ok]
          refine ⟨_, rfl, ?_⟩
          intro ready
          rcases dimensionOutcome with overflow | overflow
          · have bound := ready.«variables»
            have capacity := limits.cells.hBounds
            scalar_tac
          · exact (not_le_of_gt overflow) ready.work
        | Ok layout =>
          simp only [bind_tc_ok]
          by_cases hv : layout.«variables» > limits.cells
          · simp only [hv, ite_true, bind_tc_ok,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]
            refine ⟨_, rfl, ?_⟩
            intro ready
            have := dimensionOutcome.«variables»
            have := ready.«variables»
            scalar_tac
          · simp only [hv, ite_false, bind_tc_ok]
            by_cases hc : layout.clauses > limits.cells
            · simp only [hc, ite_true, bind_tc_ok,
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]
              refine ⟨_, rfl, ?_⟩
              intro ready
              have := dimensionOutcome.clauses
              have := ready.clauses
              scalar_tac
            · simp only [hc, ite_false, bind_tc_ok]
              by_cases hl : layout.literals > limits.cells
              · simp only [hl, ite_true, bind_tc_ok,
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]
                refine ⟨_, rfl, ?_⟩
                intro ready
                have := dimensionOutcome.literals
                have := ready.literals
                scalar_tac
              · simp only [hl, ite_false, bind_tc_ok]
                refine ⟨_, rfl, dimensionOutcome, ?_⟩
                exact ⟨le_of_not_gt ha, le_of_not_gt hn, le_of_not_gt hw,
                  dimensionOutcome.«variables» ▸ le_of_not_gt hv,
                  dimensionOutcome.clauses ▸ le_of_not_gt hc,
                  dimensionOutcome.literals ▸ le_of_not_gt hl,
                  dimensionOutcome.work ▸ (by have := layout.work.hBounds; scalar_tac)⟩

end Intuit.Cnf

/-- info: 'Intuit.Cnf.dimensions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Cnf.dimensions

/-- info: 'Intuit.Cnf.layout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Cnf.layout
