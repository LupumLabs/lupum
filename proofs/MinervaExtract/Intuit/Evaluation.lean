import Intuit.Table
import Intuit.Classification
import Intuit.Query

/-! Evaluation preserves a checked query and can only refuse resources. -/

namespace Intuit.Evaluation

open Aeneas Aeneas.Std Result ControlFlow WP
open intuit
open MinervaOrder.Intuitionistic.Finite
open Intuit.Query (Subject)

structure Capacity (Q : query.Query) (scratch : Slice Bool) (limits : error.Limits) : Prop where
  worlds : Q.model.frame.worlds.val ≤ limits.worlds.val
  atoms : Q.model.atoms.val ≤ limits.atoms.val
  nodes : Q.formula.nodes.val.length ≤ limits.nodes.val
  access : Q.model.frame.access.val.length ≤ limits.cells.val
  values : Q.model.values.val.length ≤ limits.cells.val
  cells : Q.cells.val ≤ limits.cells.val
  storage : Q.cells.val ≤ scratch.val.length

abbrev root {M : model.Model} {F : formula.Formula} {w : Std.Usize} (subject : Subject M F w) :
    Fin F.nodes.val.length := ⟨F.nodes.val.length - 1, by have := subject.nonempty; omega⟩

abbrev rootFormula {M : model.Model} {F : formula.Formula} {w : Std.Usize} (subject : Subject M F w) :
    MinervaOrder.Intuitionistic.Formula (Fin M.atoms.val) :=
  (Intuit.Formula.program F.nodes subject.nodes F.nodes.val.length le_rfl).formulas (root subject)

def work (Q : query.Query) (valid : Intuit.Model.Valid Q.model) (checked : Query.Valid Q) : ℕ :=
  Table.work Q.model.frame.worlds.val Q.formula.nodes Q.formula.nodes.val.length +
    if Table.values Q.model valid Q.formula.nodes checked.subject.nodes
      (root checked.subject) ⟨Q.world.val, checked.subject.world⟩ then 0
    else Q.model.frame.worlds.val

def Outcome (Q : query.Query) (valid : Intuit.Model.Valid Q.model) (checked : Query.Valid Q)
    (scratch : Slice Bool) (limits : error.Limits)
    (pair : core.result.Result evaluate.Judgement error.Refusal × Slice Bool) : Prop :=
  Preserves scratch pair.2 0 Q.cells.val ∧
    match pair.1 with
    | .Err e => e = workRefusal ∧ limits.work.val < work Q valid checked
    | .Ok judgement =>
      judgement.query = Q ∧ judgement.work.val = work Q valid checked ∧
      work Q valid checked ≤ limits.work.val ∧
      ForcesTruth (Intuit.Model.semantic Q.model valid).semantic
        ⟨⟨Q.world.val, checked.subject.world⟩⟩ (rootFormula checked.subject) judgement.truth

private theorem bound_ok (actual maximum : Std.Usize) (resource : error.LimitKind)
    (h : actual.val ≤ maximum.val) : error.bound actual maximum resource = ok (.Ok ()) := by
  simp only [error.bound, show ¬actual > maximum from not_lt_of_ge h, ite_false]

theorem run (Q : query.Query) (valid : Intuit.Model.Valid Q.model) (checked : Query.Valid Q)
    (scratch : Slice Bool) (limits : error.Limits) (capacity : Capacity Q scratch limits) :
    ∃ pair, evaluate.Query.evaluate Q scratch limits = ok pair ∧ Outcome Q valid checked scratch limits pair := by
  have subject := checked.subject
  have storage : Q.formula.nodes.val.length * Q.model.frame.worlds.val ≤ scratch.val.length := by
    simpa only [checked.cells] using capacity.storage
  simp only [evaluate.Query.evaluate, bound_ok _ _ _ capacity.worlds,
    bound_ok _ _ _ capacity.atoms,
    bound_ok (Slice.len Q.formula.nodes) limits.nodes .Nodes (by simpa using capacity.nodes),
    bound_ok (Slice.len Q.model.frame.access) limits.cells .Cells (by simpa using capacity.access),
    bound_ok (Slice.len Q.model.values) limits.cells .Cells (by simpa using capacity.values),
    bound_ok Q.cells limits.cells .Cells capacity.cells,
    bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
  have hstorage : ¬Slice.len scratch < Q.cells := by have := capacity.storage; scalar_tac
  simp only [hstorage, ite_false]
  obtain ⟨⟨result, updated⟩, htable, preserved, hrows⟩ :=
    Table.table Q.model valid Q.formula subject.nodes scratch ⟨limits.work⟩ storage
  erw [htable]
  simp only [bind_tc_ok]
  cases result with
  | Err e =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from]
    refine ⟨_, rfl, (by simpa only [checked.cells] using preserved), hrows.1, ?_⟩
    have hshort : limits.work.val < Table.work Q.model.frame.worlds.val Q.formula.nodes Q.formula.nodes.val.length := hrows.2
    dsimp only [work]
    omega
  | Ok rest =>
    have hbefore : rest.remaining.val + Table.work Q.model.frame.worlds.val Q.formula.nodes Q.formula.nodes.val.length = limits.work.val := hrows.1
    obtain ⟨last, hlast, hlval⟩ := spec_imp_exists
      (Std.Usize.sub_spec (x := Slice.len Q.formula.nodes) (y := 1#usize)
        (by have := subject.nonempty; scalar_tac))
    have hlval' : last.val = Q.formula.nodes.val.length - 1 := by simpa using hlval.1
    erw [hlast]
    simp only [bind_tc_ok]
    have hroot : (last.val + 1) * Q.model.frame.worlds.val ≤ updated.val.length := by
      have := subject.nonempty
      rw [preserved.1]
      have he : last.val + 1 = Q.formula.nodes.val.length := by omega
      simpa only [he] using storage
    have hvalue (v : Fin Q.model.frame.worlds.val) :
        updated.val.getD (last.val * Q.model.frame.worlds.val + v.val) false =
          Table.values Q.model valid Q.formula.nodes subject.nodes (root subject) v := by
      simpa only [root, hlval'] using hrows.2 (root subject) v
    obtain ⟨result, hclass, classified⟩ := classify Q.model updated last Q.world rest valid.1.1 subject.world hroot
    change ∃ pair, (do
      let result ← evaluate.classify Q.model updated last Q.world rest
      let branch ← core.result.Result.Insts.CoreOpsTry.branch result
      match branch with
      | core.ops.control_flow.ControlFlow.Continue pair =>
        let (truth, remaining) := pair
        let used ← limits.work - remaining.remaining
        ok (core.result.Result.Ok
          ({ query := Q, truth, work := used } : evaluate.Judgement), updated)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let result ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          evaluate.Judgement (core.convert.FromSame error.Refusal) residual
        ok (result, updated)) = ok pair ∧ Outcome Q valid checked scratch limits pair
    rw [hclass]
    simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
    cases result with
    | Err e =>
      simp only [bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from]
      refine ⟨_, rfl, (by simpa only [checked.cells] using preserved), classified.1, ?_⟩
      have hc := classified.2.1
      rw [hvalue ⟨Q.world.val, subject.world⟩] at hc
      simp only [work, hc, Bool.false_eq_true, ite_false]
      have := classified.2.2
      omega
    | Ok pair =>
      rcases pair with ⟨truth, remaining⟩
      change ∃ pair, (do
        let used ← limits.work - remaining.remaining
        ok (core.result.Result.Ok
          ({ query := Q, truth, work := used } : evaluate.Judgement), updated)) =
          ok pair ∧ Outcome Q valid checked scratch limits pair
      have hc := classified.1
      rw [hvalue ⟨Q.world.val, subject.world⟩] at hc
      have hcost : remaining.remaining.val + work Q valid checked = limits.work.val := by
        dsimp only [work]
        omega
      obtain ⟨used, hused, huval⟩ := spec_imp_exists
        (Std.Usize.sub_spec (x := limits.work) (y := remaining.remaining) (by scalar_tac))
      rw [hused]
      simp only [bind_tc_ok]
      refine ⟨_, rfl, (by simpa only [checked.cells] using preserved), rfl, ?_, by omega, ?_⟩
      · have hu : used.val = limits.work.val - remaining.remaining.val := by simpa using huval.1
        dsimp
        omega
      · apply (classified_iff_forces Q.model updated last Q.world subject.world
          (Intuit.Frame.semantic Q.model.frame valid.1) (Intuit.Model.semantic Q.model valid)
          (rootFormula subject) (fun _ => rfl) ?_ truth).mp classified.2
        intro v
        rw [hvalue v, Table.values, Program.evaluate_eq]

private theorem bound_refused (actual maximum : Std.Usize) (resource : error.LimitKind)
    (h : maximum.val < actual.val) :
    error.bound actual maximum resource = ok (.Err (.Budget resource)) := by
  simp only [error.bound, show actual > maximum from h, ite_true]

theorem preflight_refuse (Q : query.Query) (scratch : Slice Bool) (limits : error.Limits)
    (refused : ¬Capacity Q scratch limits) :
    ∃ e, evaluate.Query.evaluate Q scratch limits = ok (.Err e, scratch) := by
  rw [evaluate.Query.evaluate]
  by_cases hw : Q.model.frame.worlds.val ≤ limits.worlds.val
  case neg =>
    simp only [bound_refused _ _ _ (Nat.lt_of_not_ge hw), bind_tc_ok,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from]
    exact ⟨_, rfl⟩
  simp only [bound_ok _ _ _ hw, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
  by_cases ha : Q.model.atoms.val ≤ limits.atoms.val
  case neg =>
    simp only [bound_refused _ _ _ (Nat.lt_of_not_ge ha), bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from]
    exact ⟨_, rfl⟩
  simp only [bound_ok _ _ _ ha, bind_tc_ok]
  by_cases hn : Q.formula.nodes.val.length ≤ limits.nodes.val
  case neg =>
    simp only [bound_refused (Slice.len Q.formula.nodes) limits.nodes .Nodes (by simpa using Nat.lt_of_not_ge hn),
      bind_tc_ok, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from]
    exact ⟨_, rfl⟩
  simp only [bound_ok (Slice.len Q.formula.nodes) limits.nodes .Nodes (by simpa using hn), bind_tc_ok]
  by_cases hf : Q.model.frame.access.val.length ≤ limits.cells.val
  case neg =>
    simp only [bound_refused (Slice.len Q.model.frame.access) limits.cells .Cells (by simpa using Nat.lt_of_not_ge hf),
      bind_tc_ok, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from]
    exact ⟨_, rfl⟩
  simp only [bound_ok (Slice.len Q.model.frame.access) limits.cells .Cells (by simpa using hf), bind_tc_ok]
  by_cases hv : Q.model.values.val.length ≤ limits.cells.val
  case neg =>
    simp only [bound_refused (Slice.len Q.model.values) limits.cells .Cells (by simpa using Nat.lt_of_not_ge hv),
      bind_tc_ok, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from]
    exact ⟨_, rfl⟩
  simp only [bound_ok (Slice.len Q.model.values) limits.cells .Cells (by simpa using hv), bind_tc_ok]
  by_cases hc : Q.cells.val ≤ limits.cells.val
  case neg =>
    simp only [bound_refused _ _ _ (Nat.lt_of_not_ge hc), bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from]
    exact ⟨_, rfl⟩
  simp only [bound_ok _ _ _ hc, bind_tc_ok]
  by_cases storage : Slice.len scratch < Q.cells
  · simp only [storage, ite_true]
    exact ⟨_, rfl⟩
  · exact False.elim (refused ⟨hw, ha, hn, hf, hv, hc, by simpa using le_of_not_gt storage⟩)

def Ready (Q : query.Query) (valid : Intuit.Model.Valid Q.model) (checked : Query.Valid Q)
    (scratch : Slice Bool) (limits : error.Limits) : Prop :=
  Capacity Q scratch limits ∧ work Q valid checked ≤ limits.work.val

def PublicOutcome (Q : query.Query) (valid : Intuit.Model.Valid Q.model) (checked : Query.Valid Q)
    (scratch : Slice Bool) (limits : error.Limits)
    (pair : core.result.Result evaluate.Judgement error.Refusal × Slice Bool) : Prop :=
  Preserves scratch pair.2 0 Q.cells.val ∧
    match pair.1 with
    | .Err _ => ¬Ready Q valid checked scratch limits
    | .Ok _ => Ready Q valid checked scratch limits ∧ Outcome Q valid checked scratch limits pair

theorem evaluate (Q : query.Query) (valid : Intuit.Model.Valid Q.model) (checked : Query.Valid Q)
    (scratch : Slice Bool) (limits : error.Limits) :
    ∃ pair, intuit.evaluate.Query.evaluate Q scratch limits = ok pair ∧
      PublicOutcome Q valid checked scratch limits pair := by
  classical
  by_cases capacity : Capacity Q scratch limits
  · obtain ⟨⟨result, updated⟩, hr, preserved, outcome⟩ := run Q valid checked scratch limits capacity
    refine ⟨(result, updated), hr, preserved, ?_⟩
    cases result with
    | Err e =>
      rintro ⟨_, sufficient⟩
      have := outcome.2
      omega
    | Ok judgement =>
      have ⟨_, _, sufficient, _⟩ := outcome
      exact ⟨⟨capacity, sufficient⟩, preserved, outcome⟩
  · obtain ⟨e, hr⟩ := preflight_refuse Q scratch limits capacity
    exact ⟨(.Err e, scratch), hr, ⟨rfl, fun _ _ => rfl⟩, fun ready => capacity ready.1⟩

theorem accepts_iff (Q : query.Query) (valid : Intuit.Model.Valid Q.model) (checked : Query.Valid Q)
    (scratch : Slice Bool) (limits : error.Limits) :
    (∃ judgement updated, intuit.evaluate.Query.evaluate Q scratch limits = ok (.Ok judgement, updated)) ↔
      Ready Q valid checked scratch limits := by
  obtain ⟨⟨result, updated⟩, hr, _, outcome⟩ := evaluate Q valid checked scratch limits
  rw [hr]
  cases result with
  | Err e =>
    constructor
    · rintro ⟨j, s, he⟩; cases he
    · intro ready; exact False.elim (outcome ready)
  | Ok judgement =>
    exact ⟨fun _ => outcome.1, fun _ => ⟨judgement, updated, rfl⟩⟩

end Intuit.Evaluation

/-- info: 'Intuit.Evaluation.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Evaluation.run

/-- info: 'Intuit.Evaluation.evaluate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Evaluation.evaluate

/-- info: 'Intuit.Evaluation.accepts_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Evaluation.accepts_iff

/-- info: 'Intuit.Evaluation.preflight_refuse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Evaluation.preflight_refuse
