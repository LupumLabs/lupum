import Intuit.Dense.LocalityMeaning

/-! Each charged raw node either extends the checked prefix or supplies its first violation. -/

namespace Intuit.Dense.Locality

open Aeneas Aeneas.Std Result ControlFlow WP intuit

theorem obeys_run (values : Slice Bool) (position : Std.Usize) (node : formula.Node)
    {atoms : ℕ} (valid : Intuit.Formula.NodeValid atoms position.val node)
    (inside : position.val < values.val.length) :
    dense.locality.obeys values position node = ok (obeys values position.val node) := by
  cases node with
  | Imp left right =>
    have leftInside : left.val < values.val.length := lt_trans valid.1 inside
    have rightInside : right.val < values.val.length := lt_trans valid.2 inside
    simp only [dense.locality.obeys, slice_index values position false inside,
      slice_index values left false leftInside, slice_index values right false rightInside, bind_tc_ok, obeys]
    cases values.val.getD position.val false <;> cases values.val.getD left.val false <;> rfl
  | _ => rfl

def ScanOutcome (nodes : Slice formula.Node) (values : Slice Bool) (work : ℕ) :
    core.result.Result (Bool × error.Budget) error.Refusal → Prop
  | .Err refusal => refusal = workRefusal ∧ work < nodes.val.length ∧ Prefix nodes values work
  | .Ok (true, budget) => budget.remaining.val + nodes.val.length = work ∧ Prefix nodes values nodes.val.length
  | .Ok (false, budget) => ∃ position < nodes.val.length, Prefix nodes values position ∧
      obeys values position (nodes.val.getD position .Bottom) = false ∧ budget.remaining.val + (position + 1) = work

theorem loop_run {atoms : ℕ} (nodes : Slice formula.Node) (valid : Intuit.Formula.Valid atoms nodes)
    (values : Slice Bool) (capacity : nodes.val.length ≤ values.val.length) (initial : error.Budget) :
    ∃ result, dense.locality.scan_loop initial nodes values 0#usize = ok result ∧
      ScanOutcome nodes values initial.remaining.val result := by
  unfold dense.locality.scan_loop
  let inv := fun state : error.Budget × Std.Usize =>
    state.2.val ≤ nodes.val.length ∧ state.1.remaining.val + state.2.val = initial.remaining.val ∧
      Prefix nodes values state.2.val
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun state => nodes.val.length - state.2.val)
  · rintro ⟨budget, position⟩ ⟨bound, spent, checked⟩
    dsimp at bound spent checked ⊢
    rw [dense.locality.scan_loop.body]
    by_cases inside : position < Slice.len nodes
    · have before : position.val < nodes.val.length := inside
      simp only [if_pos inside]
      obtain ⟨result, charged, cost⟩ := spend budget
      rw [charged]
      simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
      cases result with
      | Err refusal =>
        simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, bind_tc_ok, spec_ok, ScanOutcome]
        have finished : initial.remaining.val = position.val := by omega
        exact ⟨cost.1, by omega, finished ▸ checked⟩
      | Ok rest =>
        rw [slice_index nodes position .Bottom before]
        simp only [bind_tc_ok]
        rw [obeys_run values position (nodes.val.getD position.val .Bottom)
          (by simpa only [List.getD_eq_getElem (hn := before)] using valid ⟨position.val, before⟩)
          (lt_of_lt_of_le before capacity)]
        simp only [bind_tc_ok]
        cases law : obeys values position.val (nodes.val.getD position.val .Bottom) with
        | false =>
          simp only [Bool.false_eq_true, ite_false, spec_ok, ScanOutcome]
          exact ⟨position.val, before, checked, law, by omega⟩
        | true =>
          simp only [ite_true]
          obtain ⟨next, advanced, nextSpec⟩ := spec_imp_exists
            (Std.Usize.add_spec (x := position) (y := 1#usize) (by have := Slice.length_ineq nodes; scalar_tac))
          have nextPosition : next.val = position.val + 1 := by simpa using nextSpec
          rw [advanced]
          simp only [bind_tc_ok, spec_ok]
          dsimp only [inv, Prod.fst, Prod.snd]
          refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
          intro index beforeNext
          by_cases earlier : index < position.val
          · exact checked index earlier
          · have same : index = position.val := by omega
            simpa only [same] using law
    · have finished : position.val = nodes.val.length := by
        change ¬position.val < nodes.val.length at inside
        omega
      simp only [if_neg inside, spec_ok, ScanOutcome]
      exact ⟨by omega, finished ▸ checked⟩
  · exact ⟨by simp, by simp, fun _ impossible => by cases impossible⟩

theorem scan_run (decoded : dense.decode.DenseValues)
    (valid : Intuit.Formula.Valid decoded.signature.layout.subject.query.formula.atoms.val
      decoded.signature.layout.subject.query.formula.nodes)
    (capacity : decoded.signature.layout.subject.query.formula.nodes.val.length ≤ decoded.values.val.length)
    (initial : error.Budget) :
    ∃ result, dense.locality.scan decoded initial = ok result ∧
      ScanOutcome decoded.signature.layout.subject.query.formula.nodes decoded.values initial.remaining.val result := by
  simp only [dense.locality.scan, dense.decode.DenseValues.impl.signature,
    dense.access.DenseSignature.impl.layout, dense.DenseLayout.impl.subject,
    frontier.FrontierQuery.impl.query, query.Query.impl.formula, formula.Formula.impl.nodes,
    dense.decode.DenseValues.impl.values, bind_tc_ok]
  exact loop_run _ valid decoded.values capacity initial

end Intuit.Dense.Locality

/-- info: 'Intuit.Dense.Locality.obeys_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Locality.obeys_run

/-- info: 'Intuit.Dense.Locality.loop_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Locality.loop_run

/-- info: 'Intuit.Dense.Locality.scan_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Locality.scan_run
