import Intuit.Cnf.Layout

/-! Work and named output capacities are admitted before the writer runs. -/

namespace Intuit.Cnf

open Aeneas Aeneas.Std Result intuit

structure Admitted (layout : cnf.CnfLayout) (ends literals work : Std.Usize) : Prop where
  work : layout.work.val ≤ work.val
  ends : layout.clauses.val ≤ ends.val
  literals : layout.literals.val ≤ literals.val

theorem admit (layout : cnf.CnfLayout) (ends literals work : Std.Usize) :
    ∃ result, cnf.admit layout ends literals work = ok result ∧
      match result with
      | .Err _ => ¬Admitted layout ends literals work
      | .Ok _ => Admitted layout ends literals work := by
  simp only [cnf.admit, error.bound, cnf.storage]
  by_cases hw : layout.work > work
  · simp only [hw, ite_true, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      cnf.EncodingError.Insts.CoreConvertFromRefusal.from]
    exact ⟨_, rfl, fun admitted => (not_le_of_gt hw) admitted.work⟩
  · simp only [hw, ite_false, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
    by_cases he : ends < layout.clauses
    · simp only [he, ite_true, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from]
      exact ⟨_, rfl, fun admitted => (not_le_of_gt he) admitted.ends⟩
    · simp only [he, ite_false, bind_tc_ok]
      by_cases hl : literals < layout.literals
      · simp only [hl, ite_true]
        exact ⟨_, rfl, fun admitted => (not_le_of_gt hl) admitted.literals⟩
      · simp only [hl, ite_false]
        exact ⟨_, rfl, le_of_not_gt hw, le_of_not_gt he, le_of_not_gt hl⟩

structure Ready (F : formula.Formula) (ends : Slice Std.Usize) (literals : Slice cnf.Literal)
    (limits : error.Limits) : Prop where
  layout : LayoutReady F limits
  work : Cnf.work F.nodes.val ≤ limits.work.val
  ends : 1 + total F.nodes.val Prod.fst ≤ ends.val.length
  literals : 1 + total F.nodes.val Prod.snd ≤ literals.val.length

theorem admitted_iff (F : formula.Formula) (layout : cnf.CnfLayout)
    (ends : Slice Std.Usize) (literals : Slice cnf.Literal) (limits : error.Limits)
    (dimensions : LayoutMatches F.atoms F.nodes layout) (ready : LayoutReady F limits) :
    Admitted layout (Slice.len ends) (Slice.len literals) limits.work ↔ Ready F ends literals limits := by
  constructor
  · intro admitted
    exact ⟨ready, dimensions.work ▸ admitted.work, dimensions.clauses ▸ admitted.ends, dimensions.literals ▸ admitted.literals⟩
  · intro available
    exact ⟨dimensions.work ▸ available.work, dimensions.clauses ▸ available.ends, dimensions.literals ▸ available.literals⟩

end Intuit.Cnf

/-- info: 'Intuit.Cnf.admit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Cnf.admit

/-- info: 'Intuit.Cnf.admitted_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Cnf.admitted_iff
