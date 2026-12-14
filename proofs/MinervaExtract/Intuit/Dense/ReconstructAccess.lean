import Intuit.Dense.Reconstruct

/-! Actual constructors and getters retain the checked assignment and its complete semantic rows. -/

namespace Intuit.Dense.Reconstruct

open Aeneas Aeneas.Std Result intuit
open MinervaOrder.Intuitionistic.Finite

theorem extraction_root (selected : dense.access.DenseAssignment) (scratch : Slice Bool) (limits : error.Limits) :
    intuit_dense_reconstruct_extraction_root selected scratch limits =
      dense.reconstruct.DenseAssignment.reconstruct selected scratch limits := rfl

theorem assignment_getter (rows : dense.reconstruct.DenseRows) :
    dense.reconstruct.DenseRows.impl.assignment rows = ok rows.assignment ∧
      intuit_dense_rows_assignment_extraction_root rows = ok rows.assignment := ⟨rfl, rfl⟩

theorem values_getter (rows : dense.reconstruct.DenseRows) :
    dense.reconstruct.DenseRows.impl.values rows = ok rows.values ∧
      intuit_dense_rows_values_extraction_root rows = ok rows.values := ⟨rfl, rfl⟩

theorem work_getter (rows : dense.reconstruct.DenseRows) :
    dense.reconstruct.DenseRows.impl.work rows = ok rows.work ∧
      intuit_dense_rows_work_extraction_root rows = ok rows.work := ⟨rfl, rfl⟩

theorem value_extraction_root (rows : dense.reconstruct.DenseRows) (world node : Std.Usize) :
    intuit_dense_rows_value_extraction_root rows world node =
      dense.reconstruct.DenseRows.value rows world node := rfl

theorem returned (selected : dense.access.DenseAssignment) (valid : Access.ValidAssignment selected)
    (checked : Frontier.Query.Valid selected.layout.subject) (scratch after : Slice Bool)
    (limits : error.Limits) (rows : dense.reconstruct.DenseRows)
    (accepted : dense.reconstruct.DenseAssignment.reconstruct selected scratch limits = ok (.Ok rows, after)) :
    Preserves scratch after 0 (required selected).val ∧ Ready selected limits ∧
      (required selected).val ≤ scratch.val.length ∧ work selected ≤ limits.work.val ∧ View selected checked after rows := by
  obtain ⟨pair, actual, outcome⟩ := run selected valid checked scratch limits
  rw [accepted] at actual
  cases actual
  exact outcome

theorem accept_iff (selected : dense.access.DenseAssignment) (valid : Access.ValidAssignment selected)
    (checked : Frontier.Query.Valid selected.layout.subject) (scratch : Slice Bool) (limits : error.Limits) :
    (∃ rows after, intuit_dense_reconstruct_extraction_root selected scratch limits = ok (.Ok rows, after)) ↔
      Ready selected limits ∧ (required selected).val ≤ scratch.val.length ∧ work selected ≤ limits.work.val := by
  rw [extraction_root]
  constructor
  · rintro ⟨rows, after, accepted⟩
    obtain ⟨_, ready, capacity, allowance, _⟩ := returned selected valid checked scratch after limits rows accepted
    exact ⟨ready, capacity, allowance⟩
  · rintro ⟨ready, capacity, allowance⟩
    obtain ⟨⟨result, after⟩, actual, preserved, outcome⟩ := run selected valid checked scratch limits
    cases result with
    | Ok rows => exact ⟨rows, after, actual⟩
    | Err refusal =>
      rcases outcome with bad | ⟨_, storage | insufficient⟩
      · exact False.elim (bad.1 ready)
      · have := storage.1; omega
      · have short : limits.work.val < work selected := insufficient.2.1
        omega

theorem value_getter (selected : dense.access.DenseAssignment)
    (checked : Frontier.Query.Valid selected.layout.subject) (after : Slice Bool)
    (rows : dense.reconstruct.DenseRows) (view : View selected checked after rows) (world node : Std.Usize) :
    dense.reconstruct.DenseRows.value rows world node =
      ok (if hw : world.val < (frame selected).worlds.val then
        if hn : node.val < selected.layout.subject.query.formula.nodes.val.length then
          some (values selected checked ⟨node.val, hn⟩ ⟨world.val, hw⟩)
        else none
      else none) := by
  simp only [dense.reconstruct.DenseRows.value, dense.access.DenseAssignment.impl.layout,
    view.assignment, dense.DenseLayout.impl.subject, frontier.FrontierQuery.impl.query,
    query.Query.impl.model, model.Model.impl.frame, frame.Frame.impl.worlds,
    query.Query.impl.formula, formula.Formula.impl.nodes, bind_tc_ok, checked.model,
    Intuit.Presentation.rawModel]
  by_cases hw : world.val < (frame selected).worlds.val
  · have inside : world < (frame selected).worlds := hw
    simp only [inside, hw, _root_.dite_true, ite_true]
    by_cases hn : node.val < selected.layout.subject.query.formula.nodes.val.length
    · have chosen : node < Slice.len selected.layout.subject.query.formula.nodes := hn
      have cell : node.val * (frame selected).worlds.val + world.val < rows.values.val.length := by
        rw [view.length, required_cells selected checked]
        nlinarith
      simp only [chosen, hn, _root_.dite_true, ite_true,
        matrix_index_bind rows.values (frame selected).worlds node world cell,
        view.content ⟨node.val, hn⟩ ⟨world.val, hw⟩]
    · have absent : ¬node < Slice.len selected.layout.subject.query.formula.nodes := hn
      simp only [absent, hn, _root_.dite_false, ite_false]
  · have absent : ¬world < (frame selected).worlds := hw
    simp only [absent, hw, _root_.dite_false, ite_false]

theorem returned_semantic (selected : dense.access.DenseAssignment) (valid : Access.ValidAssignment selected)
    (checked : Frontier.Query.Valid selected.layout.subject) (scratch after : Slice Bool)
    (limits : error.Limits) (rows : dense.reconstruct.DenseRows)
    (accepted : dense.reconstruct.DenseAssignment.reconstruct selected scratch limits = ok (.Ok rows, after)) :
    rows.assignment = selected ∧ rows.values.val.length = (required selected).val ∧
      rows.work.val = work selected ∧ ∀ i w,
        rows.values.val.getD (i.val * (frame selected).worlds.val + w.val) false =
          BoundaryAssignment.rows (Intuit.Presentation.semantic checked.observation)
            (interpretation selected checked) (BoundaryCoverage.program selected.layout.subject checked)
            ((StorageNumbering.assignmentIndex (Intuit.Presentation.semantic checked.observation)
              (BoundaryCoverage.program selected.layout.subject checked)).symm
                (Access.assignmentIndex selected valid checked)) i w := by
  obtain ⟨_, _, _, _, view⟩ := returned selected valid checked scratch after limits rows accepted
  exact ⟨view.assignment, view.length, view.work, fun i w =>
    (view.content i w).trans (congrFun (congrFun (semantic_values selected valid checked) i) w)⟩

theorem constructed (P : presentation.Presentation) (valid : Intuit.Presentation.Valid P)
    (F : formula.Formula) (nodes : Intuit.Formula.Valid F.atoms.val F.nodes)
    (nonempty : F.nodes.val.length ≠ 0) (world : Std.Usize) (Q : frontier.FrontierQuery)
    (queried : frontier.Presentation.frontier_query P F world = ok (.Ok Q))
    (sizing : error.Limits) (layout : dense.DenseLayout)
    (admitted : dense.FrontierQuery.dense_layout Q sizing = ok (.Ok layout))
    (index : Std.Usize) (selected : dense.access.DenseAssignment)
    (chosen : dense.access.DenseLayout.assignment layout index = ok (some selected))
    (scratch : Slice Bool) (limits : error.Limits) :
    selected.layout.subject = Q ∧ selected.index = index ∧ Access.ValidAssignment selected ∧
      ∃ checked : Frontier.Query.Valid selected.layout.subject, ∃ pair,
        intuit_dense_reconstruct_extraction_root selected scratch limits = ok pair ∧
          Outcome selected checked scratch limits pair := by
  obtain ⟨_, _, checked⟩ := Frontier.Query.valid_of_construction P valid F nodes nonempty world Q queried
  obtain ⟨retained, word, assignmentValid⟩ := Access.constructed_assignment Q sizing layout admitted index selected chosen
  have selectedChecked : Frontier.Query.Valid selected.layout.subject := retained ▸ checked
  exact ⟨retained, word, assignmentValid, selectedChecked, run selected assignmentValid selectedChecked scratch limits⟩

end Intuit.Dense.Reconstruct

/-- info: 'Intuit.Dense.Reconstruct.extraction_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Reconstruct.extraction_root

/-- info: 'Intuit.Dense.Reconstruct.assignment_getter' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Dense.Reconstruct.assignment_getter

/-- info: 'Intuit.Dense.Reconstruct.values_getter' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Dense.Reconstruct.values_getter

/-- info: 'Intuit.Dense.Reconstruct.work_getter' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Dense.Reconstruct.work_getter

/-- info: 'Intuit.Dense.Reconstruct.value_extraction_root' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Reconstruct.value_extraction_root

/-- info: 'Intuit.Dense.Reconstruct.returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Reconstruct.returned

/-- info: 'Intuit.Dense.Reconstruct.accept_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Reconstruct.accept_iff

/-- info: 'Intuit.Dense.Reconstruct.value_getter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Reconstruct.value_getter

/-- info: 'Intuit.Dense.Reconstruct.returned_semantic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Reconstruct.returned_semantic

/-- info: 'Intuit.Dense.Reconstruct.constructed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Reconstruct.constructed
