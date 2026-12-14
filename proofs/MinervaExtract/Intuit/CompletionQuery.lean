import Intuit.Query
import Intuit.Presentation

namespace Intuit.CompletionQuery

open Aeneas Aeneas.Std Result WP intuit

def Ready (C : completion.Completion) (F : formula.Formula) (world : Std.Usize) : Prop :=
  ∃ inside : world.val < C.embedding.val.length,
    Query.Ready (Presentation.rawModel C.candidate) F C.embedding.val[world.val]

def Matches (C : completion.Completion) (F : formula.Formula) (world : Std.Usize)
    (Q : completion.query.CompletionQuery) : Prop :=
  Q.completion = C ∧ Q.world = world ∧ ∃ inside : world.val < C.embedding.val.length,
    Query.Matches (Presentation.rawModel C.candidate) F C.embedding.val[world.val] Q.query

structure Valid (Q : completion.query.CompletionQuery) : Prop where
  query : Query.Valid Q.query
  model : Q.query.model = Presentation.rawModel Q.completion.candidate
  world : Q.world.val < Q.completion.embedding.val.length
  image : Q.query.world = Q.completion.embedding.val[Q.world.val]

theorem construct (C : completion.Completion) (F : formula.Formula) (world : Std.Usize) :
    ∃ result, completion.query.Completion.query C F world = ok result ∧
      match result with
      | .Err _ => ¬Ready C F world
      | .Ok Q => Matches C F world Q ∧ Ready C F world := by
  simp only [completion.query.Completion.query, completion.Completion.impl.embedding,
    bind_tc_ok]
  by_cases inside : world.val < C.embedding.val.length
  · have test : ¬world ≥ Slice.len C.embedding := by scalar_tac
    obtain ⟨_, selected, rfl⟩ := spec_imp_exists (Slice.index_usize_spec C.embedding world inside)
    obtain ⟨result, returned, outcome⟩ := Query.construct
      (Presentation.rawModel C.candidate) F C.embedding.val[world.val]
    simp only [test, ite_false, completion.Completion.impl.candidate,
      presentation.Presentation.model, reachability.Reachability.impl.frame, bind_tc_ok,
      selected, returned, core.result.Result.Insts.CoreOpsTry.branch]
    cases result with
    | Err error =>
      simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from]
      exact ⟨_, rfl, fun ⟨_, ready⟩ => outcome ready⟩
    | Ok query => exact ⟨_, rfl, ⟨rfl, rfl, inside, outcome.1⟩, inside, outcome.2⟩
  · have test : world ≥ Slice.len C.embedding := by scalar_tac
    simp only [test, ite_true, core.convert.IntoFrom.into,
      error.Error.Insts.CoreConvertFromRejection.from, bind_tc_ok]
    exact ⟨_, rfl, fun ⟨bound, _⟩ => inside bound⟩

theorem query_eq_ok_iff (C : completion.Completion) (F : formula.Formula) (world : Std.Usize)
    (Q : completion.query.CompletionQuery) :
    completion.query.Completion.query C F world = ok (.Ok Q) ↔
      Matches C F world Q ∧ Ready C F world := by
  obtain ⟨result, returned, outcome⟩ := construct C F world
  rw [returned]
  cases result with
  | Err error =>
    constructor
    · intro impossible; cases impossible
    · intro accepted; exact False.elim (outcome accepted.2)
  | Ok current =>
    constructor
    · intro equal
      have same := core.result.Result.Ok.inj (Result.ok.inj equal)
      exact same ▸ outcome
    · intro accepted
      obtain ⟨sameCompletion, point, inside, query⟩ := outcome.1
      obtain ⟨sameCompletion', point', inside', query'⟩ := accepted.1
      have built := (Query.new_eq_ok_iff _ _ _ _).mpr ⟨query, outcome.2.choose_spec⟩
      have built' := (Query.new_eq_ok_iff _ _ _ _).mpr ⟨query', accepted.2.choose_spec⟩
      have sameQuery := core.result.Result.Ok.inj (Result.ok.inj (built.symm.trans built'))
      have same : current = Q := by
        cases current; cases Q
        simp_all only
      rw [same]

theorem valid_of_query (C : completion.Completion) (F : formula.Formula) (world : Std.Usize)
    (nodes : Intuit.Formula.Valid F.atoms.val F.nodes) (nonempty : F.nodes.val.length ≠ 0)
    (Q : completion.query.CompletionQuery)
    (returned : completion.query.Completion.query C F world = ok (.Ok Q)) : Valid Q := by
  obtain ⟨⟨same, point, inside, matched⟩, ready⟩ := (query_eq_ok_iff C F world Q).mp returned
  have built := (Query.new_eq_ok_iff _ _ _ _).mpr ⟨matched, ready.choose_spec⟩
  refine ⟨Query.valid_of_query _ _ _ nodes nonempty _ built, ?_, ?_, ?_⟩
  · simpa only [same] using matched.1
  · simpa only [same, point] using inside
  · simpa only [same, point] using matched.2.2.1

end Intuit.CompletionQuery

/-- info: 'Intuit.CompletionQuery.Ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.CompletionQuery.Ready

/-- info: 'Intuit.CompletionQuery.Matches' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.CompletionQuery.Matches

/-- info: 'Intuit.CompletionQuery.Valid' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.CompletionQuery.Valid

/-- info: 'Intuit.CompletionQuery.construct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.CompletionQuery.construct

/-- info: 'Intuit.CompletionQuery.query_eq_ok_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.CompletionQuery.query_eq_ok_iff

/-- info: 'Intuit.CompletionQuery.valid_of_query' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.CompletionQuery.valid_of_query
