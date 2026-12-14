import Vav.RecordSource

/-! Bounded constructor inputs produce owned bodies carrying their source invariants. -/

namespace Vav.RecordConstruction

open Aeneas Aeneas.Std Result vav_core Indexed Observation RecordSource

private theorem size_add (left right : Usize) (bound : left.val + right.val ≤ Usize.max) :
    ∃ sum, core.add_size left right = ok (.Ok sum) ∧ sum.val = left.val + right.val := by
  have exactAdd := Usize.checked_add_bv_spec left right
  cases computed : Usize.checked_add left right with
  | none => simp only [computed] at exactAdd; omega
  | some sum =>
      simp only [computed] at exactAdd
      exact ⟨sum, by simp only [core.add_size, computed, lift, bind_tc_ok], exactAdd.2.1⟩

private theorem deeper (left right : Usize) :
    ∃ result, core.deeper left right = ok result ∧ result.val = max left.val right.val := by
  unfold core.deeper
  split
  · exact ⟨left, rfl, by scalar_tac⟩
  · exact ⟨right, rfl, by scalar_tac⟩

theorem size {arity : Nat} {term : core.Term} {indexed : Indexed.Term arity}
    (encoding : Indexed.Encodes term indexed) (bound : indexed.measure.nodes ≤ 193) :
    ∃ nodes depth, core.size term = ok (.Ok (nodes, depth)) ∧
      nodes.val = indexed.measure.nodes ∧ depth.val = indexed.measure.depth := by
  induction encoding with
  | literal value => exact ⟨1#usize, 1#usize, by rw [core.size], rfl, rfl⟩
  | parameter index scope => exact ⟨1#usize, 1#usize, by rw [core.size], rfl, rfl⟩
  | @conditional condition yes no c y n ec ey en ihc ihy ihn =>
      have sumBound : 1 + c.measure.nodes + y.measure.nodes + n.measure.nodes ≤ 193 := bound
      obtain ⟨cn, cd, crun, cNodes, cDepth⟩ := ihc (by omega)
      obtain ⟨yn, yd, yrun, yNodes, yDepth⟩ := ihy (by omega)
      obtain ⟨nn, nd, nrun, nNodes, nDepth⟩ := ihn (by omega)
      have cLimit := c.measure.depth_le_nodes
      have yLimit := y.measure.depth_le_nodes
      have nLimit := n.measure.depth_le_nodes
      obtain ⟨cy, acy, vcy⟩ := size_add cn yn (by scalar_tac)
      obtain ⟨cyn, acyn, vcyn⟩ := size_add cy nn (by scalar_tac)
      obtain ⟨nodes, anodes, vnodes⟩ := size_add cyn 1#usize (by scalar_tac)
      obtain ⟨dcy, adcy, vdcy⟩ := deeper cd yd
      obtain ⟨deepest, adeepest, vdeepest⟩ := deeper dcy nd
      obtain ⟨depth, adepth, vdepth⟩ := size_add deepest 1#usize (by scalar_tac)
      refine ⟨nodes, depth, ?_, ?_, ?_⟩
      · simp only [core.size, crun, yrun, nrun, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTry.branch]
        conv_lhs => whnf
        simp only [acy, acyn, anodes, adcy, adeepest, adepth, bind_tc_ok]
      · change nodes.val = 1 + c.measure.nodes + y.measure.nodes + n.measure.nodes
        scalar_tac
      · change depth.val = 1 + max c.measure.depth (max y.measure.depth n.measure.depth)
        scalar_tac

theorem check_iff (arity nodes depth : Usize) :
    record.Body.check arity nodes depth = ok (.Ok ()) ↔
      arity.val ≤ 8 ∧ nodes.val ≤ 193 ∧ depth.val ≤ 32 := by
  simp only [record.Body.check, record.MAX_BODY_NODES, record.MAX_BODY_DEPTH]
  split <;> (try split) <;> (try split) <;> simp_all

private theorem bounded {arity : Nat} (scope nodes depth : Usize)
    (expression : record.Expression) (entry : Entry arity)
    (context : scope.val = arity) (encoding : RecordSource.Encodes arity expression entry)
    (nodeCount : nodes.val = (measure entry).nodes)
    (depthCount : depth.val = (measure entry).depth)
    (arityBound : arity ≤ 8) (nodeBound : (measure entry).nodes ≤ 193)
    (depthBound : (measure entry).depth ≤ 32) :
    ∃ body, record.Body.bounded scope expression nodes depth = ok (.Ok body) ∧ Checked body entry := by
  have passed := (check_iff scope nodes depth).mpr
    ⟨context ▸ arityBound, nodeCount ▸ nodeBound, depthCount ▸ depthBound⟩
  refine ⟨⟨scope, expression, nodes, depth⟩, ?_,
    ⟨context, encoding, nodeCount, depthCount, arityBound, nodeBound, depthBound⟩⟩
  simp only [record.Body.bounded, passed, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]

theorem value {arity : Nat} (source : program.Program) (lowered : term.Term)
    (indexed : Indexed.Term arity) (run : program.Program.lower source = ok lowered)
    (scope : sourceScoped arity source.body) (sourceContext : source.arity.val = arity)
    (context : lowered.arity.val = arity) (encoding : Indexed.Encodes lowered.body indexed)
    (arityBound : arity ≤ 8) (nodeBound : indexed.measure.nodes ≤ 193)
    (depthBound : indexed.measure.depth ≤ 32) :
    ∃ body, value_record source = ok (.Ok body) ∧ Checked body (.value indexed) := by
  obtain ⟨nodes, depth, measured, nodeCount, depthCount⟩ := size encoding nodeBound
  obtain ⟨body, accepted, checked⟩ := bounded source.arity nodes depth
    (.Value source lowered) (.value indexed) sourceContext
    (.value source lowered indexed run scope context encoding)
    nodeCount depthCount arityBound nodeBound depthBound
  refine ⟨body, ?_, checked⟩
  simp only [value_record, record.Body.value, run, term.Term.size, measured,
    program.Program.impl.arity, bind_tc_ok]
  exact accepted

theorem first (arity : Usize) (bound : arity.val ≤ 8) :
    ∃ body, first_record arity = ok (.Ok body) ∧ Checked body (.first : Entry arity.val) := by
  exact bounded arity 1#usize 1#usize .First .first rfl .first rfl rfl bound
    (by norm_num [RecordSource.measure, Size.leaf]) (by norm_num [RecordSource.measure, Size.leaf])

theorem last (arity : Usize) (bound : arity.val ≤ 8) :
    ∃ body, last_record arity = ok (.Ok body) ∧ Checked body (.last : Entry arity.val) := by
  exact bounded arity 1#usize 1#usize .Last .last rfl .last rfl rfl bound
    (by norm_num [RecordSource.measure, Size.leaf]) (by norm_num [RecordSource.measure, Size.leaf])

private theorem add (left right : Usize) (bound : left.val + right.val ≤ Usize.max) :
    ∃ sum, record.add left right = ok (.Ok sum) ∧ sum.val = left.val + right.val := by
  have exactAdd := Usize.checked_add_bv_spec left right
  cases computed : Usize.checked_add left right with
  | none => simp only [computed] at exactAdd; omega
  | some sum =>
      simp only [computed] at exactAdd
      exact ⟨sum, by simp only [record.add, computed, lift, bind_tc_ok], exactAdd.2.1⟩

theorem branch {arity : Nat} (condition yes no : record.Body) (c y n : Entry arity)
    (hc : Checked condition c) (hy : Checked yes y) (hn : Checked no n)
    (nodeBound : (measure (.branch c y n)).nodes ≤ 193)
    (depthBound : (measure (.branch c y n)).depth ≤ 32) :
    ∃ body, branch_record condition yes no = ok (.Ok body) ∧ Checked body (.branch c y n) := by
  have sumBound : 1 + condition.nodes.val + yes.nodes.val + no.nodes.val ≤ 193 := by
    rw [hc.nodes, hy.nodes, hn.nodes]
    exact nodeBound
  have maxBound : 1 + max condition.depth.val (max yes.depth.val no.depth.val) ≤ 32 := by
    rw [hc.depth, hy.depth, hn.depth]
    exact depthBound
  obtain ⟨cy, acy, vcy⟩ := add condition.nodes yes.nodes (by scalar_tac)
  obtain ⟨cyn, acyn, vcyn⟩ := add cy no.nodes (by scalar_tac)
  obtain ⟨nodes, anodes, vnodes⟩ := add cyn 1#usize (by scalar_tac)
  let first := if condition.depth > yes.depth then condition.depth else yes.depth
  let deepest := if first > no.depth then first else no.depth
  have firstValue : first.val = max condition.depth.val yes.depth.val := by
    dsimp [first]; split <;> scalar_tac
  have deepestValue : deepest.val = max condition.depth.val (max yes.depth.val no.depth.val) := by
    dsimp [deepest]; split <;> scalar_tac
  obtain ⟨depth, adepth, vdepth⟩ := add deepest 1#usize (by scalar_tac)
  have nodeCount : nodes.val = (measure (.branch c y n)).nodes := by
    change nodes.val = 1 + (measure c).nodes + (measure y).nodes + (measure n).nodes
    rw [← hc.nodes, ← hy.nodes, ← hn.nodes]
    scalar_tac
  have depthCount : depth.val = (measure (.branch c y n)).depth := by
    change depth.val = 1 + max (measure c).depth (max (measure y).depth (measure n).depth)
    rw [← hc.depth, ← hy.depth, ← hn.depth]
    scalar_tac
  have accepted := (check_iff condition.arity nodes depth).mpr
    ⟨hc.context ▸ hc.arity_bound, nodeCount ▸ nodeBound, depthCount ▸ depthBound⟩
  have sameYes : condition.arity = yes.arity := UScalar.eq_of_val_eq (hc.context.trans hy.context.symm)
  have sameNo : condition.arity = no.arity := UScalar.eq_of_val_eq (hc.context.trans hn.context.symm)
  have firstRun : (if condition.depth > yes.depth then ok condition.depth else ok yes.depth) =
      (ok first : Result Usize) := by
    dsimp only [first]
    split <;> rfl
  have deepestRun : (if first > no.depth then ok first else ok no.depth) =
      (ok deepest : Result Usize) := by
    dsimp only [deepest]
    split <;> rfl
  refine ⟨⟨condition.arity, .Branch condition.expression yes.expression no.expression, nodes, depth⟩,
    ?_, ⟨hc.context, .branch hc.encoding hy.encoding hn.encoding, nodeCount, depthCount,
      hc.arity_bound, nodeBound, depthBound⟩⟩
  simp only [branch_record, record.Body.branch, ← sameYes, ← sameNo, bne_self_eq_false,
    Bool.false_eq_true, if_false, acy, acyn, anodes, firstRun, deepestRun, adepth, accepted, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry.branch]

theorem branch_scope (condition yes no : record.Body)
    (mismatch : condition.arity ≠ yes.arity ∨ condition.arity ≠ no.arity) :
    branch_record condition yes no = ok (.Err .Scope) := by
  simp only [branch_record, record.Body.branch, bne_iff_ne]
  split
  · rfl
  · next same =>
      split
      · rfl
      · next other => exact False.elim (mismatch.elim same other)

end Vav.RecordConstruction

/-- info: 'Vav.RecordConstruction.size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordConstruction.size

/-- info: 'Vav.RecordConstruction.check_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordConstruction.check_iff

/-- info: 'Vav.RecordConstruction.value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordConstruction.value

/-- info: 'Vav.RecordConstruction.first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordConstruction.first

/-- info: 'Vav.RecordConstruction.last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordConstruction.last

/-- info: 'Vav.RecordConstruction.branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordConstruction.branch

/-- info: 'Vav.RecordConstruction.branch_scope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordConstruction.branch_scope
