import Intuit.Dense.DecodeTable

/-! Only successful reconstruction returns a view of the complete initialized prefix. -/

namespace Intuit.Dense.Decode

open Aeneas Aeneas.Std Result WP intuit
open MinervaOrder.Intuitionistic.Finite

def nodesValid (selected : dense.access.DenseSignature) (checked : Frontier.Query.Valid selected.layout.subject) :
    Intuit.Formula.Valid selected.layout.subject.query.formula.atoms.val selected.layout.subject.query.formula.nodes := by
  simpa only [checked.query.subject.vocabulary] using checked.query.subject.nodes

def Outcome (selected : dense.access.DenseSignature) (checked : Frontier.Query.Valid selected.layout.subject)
    (scratch : Slice Bool) (limits : error.Limits)
    (pair : core.result.Result dense.decode.DenseValues error.Refusal × Slice Bool) : Prop :=
  let Q := selected.layout.subject
  let F := Q.query.formula
  match pair.1 with
  | .Err refusal =>
    (¬InputsReady Q limits ∧ pair.2 = scratch) ∨
    (InputsReady Q limits ∧ scratch.val.length < F.nodes.val.length ∧ pair.2 = scratch ∧
      refusal = .Storage (Slice.len F.nodes) (Slice.len scratch)) ∨
    (InputsReady Q limits ∧ F.nodes.val.length ≤ scratch.val.length ∧ limits.work.val < F.nodes.val.length ∧
      refusal = workRefusal ∧ Written F (nodesValid selected checked) selected.index scratch pair.2 limits.work.val)
  | .Ok decoded =>
    InputsReady Q limits ∧ F.nodes.val.length ≤ scratch.val.length ∧ F.nodes.val.length ≤ limits.work.val ∧
      decoded.signature = selected ∧ decoded.values.val = pair.2.val.take F.nodes.val.length ∧
      Written F (nodesValid selected checked) selected.index scratch pair.2 F.nodes.val.length

theorem signature (decoded : dense.decode.DenseValues) :
    dense.decode.DenseValues.impl.signature decoded = ok decoded.signature ∧
      intuit_dense_values_signature_extraction_root decoded = ok decoded.signature := ⟨rfl, rfl⟩

theorem decoded_values (decoded : dense.decode.DenseValues) :
    dense.decode.DenseValues.impl.values decoded = ok decoded.values ∧
      intuit_dense_values_extraction_root decoded = ok decoded.values := ⟨rfl, rfl⟩

theorem work (decoded : dense.decode.DenseValues) :
    dense.decode.DenseValues.work decoded = ok (Slice.len decoded.values) ∧
      intuit_dense_decode_work_extraction_root decoded = ok (Slice.len decoded.values) := ⟨rfl, rfl⟩

theorem extraction_root (selected : dense.access.DenseSignature) (scratch : Slice Bool) (limits : error.Limits) :
    intuit_dense_decode_extraction_root selected scratch limits =
      dense.decode.DenseSignature.decode selected scratch limits := rfl

theorem input_refusal (selected : dense.access.DenseSignature) (scratch : Slice Bool)
    (limits : error.Limits) (refusal : error.Refusal)
    (refused : dense.preflight selected.layout.subject limits = ok (.Err refusal)) :
    dense.decode.DenseSignature.decode selected scratch limits = ok (.Err refusal, scratch) := by
  simp only [dense.decode.DenseSignature.decode, dense.access.DenseSignature.impl.layout,
    dense.DenseLayout.impl.subject, refused, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame.from]

def BudgetOutcome (selected : dense.access.DenseSignature) (checked : Frontier.Query.Valid selected.layout.subject)
    (scratch : Slice Bool) (budget : error.Budget)
    (pair : core.result.Result (dense.decode.DenseValues × error.Budget) error.Refusal × Slice Bool) : Prop :=
  let F := selected.layout.subject.query.formula
  match pair.1 with
  | .Err refusal =>
    (scratch.val.length < F.nodes.val.length ∧ pair.2 = scratch ∧
      refusal = .Storage (Slice.len F.nodes) (Slice.len scratch)) ∨
    (F.nodes.val.length ≤ scratch.val.length ∧ budget.remaining.val < F.nodes.val.length ∧
      refusal = workRefusal ∧ Written F (nodesValid selected checked) selected.index scratch pair.2 budget.remaining.val)
  | .Ok (decoded, rest) =>
    F.nodes.val.length ≤ scratch.val.length ∧ rest.remaining.val + F.nodes.val.length = budget.remaining.val ∧
      decoded.signature = selected ∧ decoded.values.val = pair.2.val.take F.nodes.val.length ∧
      Written F (nodesValid selected checked) selected.index scratch pair.2 F.nodes.val.length

theorem budget_storage_refusal (selected : dense.access.DenseSignature) (scratch : Slice Bool)
    (budget : error.Budget) (short : scratch.val.length < selected.layout.subject.query.formula.nodes.val.length) :
    dense.decode.DenseSignature.decode_with_budget selected scratch budget = ok
      (.Err (.Storage (Slice.len selected.layout.subject.query.formula.nodes) (Slice.len scratch)), scratch) := by
  have rawShort : Slice.len scratch < Slice.len selected.layout.subject.query.formula.nodes := short
  simp only [dense.decode.DenseSignature.decode_with_budget, dense.access.DenseSignature.impl.layout,
    dense.DenseLayout.impl.subject, bind_tc_ok, frontier.FrontierQuery.impl.query,
    query.Query.impl.formula, formula.Formula.impl.nodes, rawShort, ite_true]

theorem budget_run (selected : dense.access.DenseSignature) (valid : Access.ValidSignature selected)
    (checked : Frontier.Query.Valid selected.layout.subject) (scratch : Slice Bool) (budget : error.Budget) :
    ∃ pair, dense.decode.DenseSignature.decode_with_budget selected scratch budget = ok pair ∧
      BudgetOutcome selected checked scratch budget pair := by
  by_cases short : scratch.val.length < selected.layout.subject.query.formula.nodes.val.length
  · exact ⟨_, budget_storage_refusal selected scratch budget short, Or.inl ⟨short, rfl, rfl⟩⟩
  · have capacity : selected.layout.subject.query.formula.nodes.val.length ≤ scratch.val.length := by omega
    have rawShort : ¬Slice.len scratch < Slice.len selected.layout.subject.query.formula.nodes := short
    simp only [dense.decode.DenseSignature.decode_with_budget, dense.access.DenseSignature.impl.layout,
      dense.DenseLayout.impl.subject, bind_tc_ok, frontier.FrontierQuery.impl.query,
      query.Query.impl.formula, formula.Formula.impl.nodes, rawShort, ite_false, dense.access.DenseSignature.impl.index]
    obtain ⟨⟨result, updated⟩, tableRun, written, outcome⟩ := table selected.layout.subject.query.formula
      (nodesValid selected checked) selected.index scratch budget capacity (Access.signature_width_bound valid.1)
    rw [tableRun]
    simp only [bind_tc_ok, uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch]
    cases result with
    | Err refusal =>
      simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from, bind_tc_ok]
      refine ⟨_, rfl, Or.inr ⟨capacity, outcome.2, outcome.1, ?_⟩⟩
      simpa only [min_eq_left (Nat.le_of_lt outcome.2)] using written
    | Ok rest =>
      have enough : selected.layout.subject.query.formula.nodes.val.length ≤ budget.remaining.val := by omega
      have updatedCapacity : selected.layout.subject.query.formula.nodes.val.length ≤ updated.val.length := by
        rw [written.1.1]
        exact capacity
      obtain ⟨prefixValues, prefixRun, prefixContents⟩ := Access.slice_prefix updated
        (Slice.len selected.layout.subject.query.formula.nodes) updatedCapacity
      rw [prefixRun]
      simp only [bind_tc_ok]
      refine ⟨_, rfl, capacity, outcome, rfl, prefixContents, ?_⟩
      simpa only [min_eq_right enough] using written

theorem storage_refusal (selected : dense.access.DenseSignature) (scratch : Slice Bool)
    (limits : error.Limits) (ready : InputsReady selected.layout.subject limits)
    (short : scratch.val.length < selected.layout.subject.query.formula.nodes.val.length) :
    dense.decode.DenseSignature.decode selected scratch limits = ok
      (.Err (.Storage (Slice.len selected.layout.subject.query.formula.nodes) (Slice.len scratch)), scratch) := by
  simp only [dense.decode.DenseSignature.decode, dense.access.DenseSignature.impl.layout,
    dense.DenseLayout.impl.subject, Access.preflight_ready selected.layout.subject limits ready,
    bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
    budget_storage_refusal selected scratch ⟨limits.work⟩ short, uncurry_apply_pair,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame.from]

theorem run (selected : dense.access.DenseSignature) (valid : Access.ValidSignature selected)
    (checked : Frontier.Query.Valid selected.layout.subject) (scratch : Slice Bool) (limits : error.Limits) :
    ∃ pair, dense.decode.DenseSignature.decode selected scratch limits = ok pair ∧
      Outcome selected checked scratch limits pair := by
  obtain ⟨input, inputRun, inputOutcome⟩ := preflight selected.layout.subject limits
  cases input with
  | Err refusal => exact ⟨_, input_refusal selected scratch limits refusal inputRun, Or.inl ⟨inputOutcome, rfl⟩⟩
  | Ok done =>
    cases done
    simp only [dense.decode.DenseSignature.decode, dense.access.DenseSignature.impl.layout,
      dense.DenseLayout.impl.subject, inputRun, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
    obtain ⟨⟨result, updated⟩, decodedRun, outcome⟩ := budget_run selected valid checked scratch ⟨limits.work⟩
    rw [decodedRun]
    simp only [bind_tc_ok, uncurry_apply_pair]
    cases result with
    | Err refusal =>
      simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from, bind_tc_ok]
      refine ⟨_, rfl, ?_⟩
      rcases outcome with storage | work
      · exact Or.inr (Or.inl ⟨inputOutcome, storage⟩)
      · exact Or.inr (Or.inr ⟨inputOutcome, work⟩)
    | Ok pair =>
      rcases pair with ⟨decoded, rest⟩
      have spent : rest.remaining.val + selected.layout.subject.query.formula.nodes.val.length =
          limits.work.val := outcome.2.1
      exact ⟨_, rfl, inputOutcome, outcome.1, by omega, outcome.2.2⟩

theorem returned (selected : dense.access.DenseSignature) (valid : Access.ValidSignature selected)
    (checked : Frontier.Query.Valid selected.layout.subject) (scratch after : Slice Bool)
    (limits : error.Limits) (decoded : dense.decode.DenseValues)
    (accepted : dense.decode.DenseSignature.decode selected scratch limits = ok (.Ok decoded, after)) :
    InputsReady selected.layout.subject limits ∧
      selected.layout.subject.query.formula.nodes.val.length ≤ scratch.val.length ∧
      selected.layout.subject.query.formula.nodes.val.length ≤ limits.work.val ∧
      decoded.signature = selected ∧
      decoded.values.val = after.val.take selected.layout.subject.query.formula.nodes.val.length ∧
      Written selected.layout.subject.query.formula (nodesValid selected checked) selected.index scratch after
        selected.layout.subject.query.formula.nodes.val.length := by
  obtain ⟨pair, actual, outcome⟩ := run selected valid checked scratch limits
  rw [accepted] at actual
  cases actual
  exact outcome

theorem accept_iff (selected : dense.access.DenseSignature) (valid : Access.ValidSignature selected)
    (checked : Frontier.Query.Valid selected.layout.subject) (scratch : Slice Bool) (limits : error.Limits) :
    (∃ decoded after, intuit_dense_decode_extraction_root selected scratch limits = ok (.Ok decoded, after)) ↔
      InputsReady selected.layout.subject limits ∧
      selected.layout.subject.query.formula.nodes.val.length ≤ scratch.val.length ∧
      selected.layout.subject.query.formula.nodes.val.length ≤ limits.work.val := by
  rw [extraction_root]
  constructor
  · rintro ⟨decoded, after, accepted⟩
    obtain ⟨ready, capacity, work, _⟩ := returned selected valid checked scratch after limits decoded accepted
    exact ⟨ready, capacity, work⟩
  · rintro ⟨ready, capacity, work⟩
    obtain ⟨⟨result, after⟩, actual, outcome⟩ := run selected valid checked scratch limits
    cases result with
    | Ok decoded => exact ⟨decoded, after, actual⟩
    | Err refusal =>
      rcases outcome with bad | bad | bad
      · exact False.elim (bad.1 ready)
      · have := bad.2.1; omega
      · have := bad.2.2.1; omega

theorem constructed (P : presentation.Presentation) (valid : Presentation.Valid P)
    (F : formula.Formula) (nodes : Intuit.Formula.Valid F.atoms.val F.nodes)
    (nonempty : F.nodes.val.length ≠ 0) (world : Std.Usize) (Q : frontier.FrontierQuery)
    (queried : frontier.Presentation.frontier_query P F world = ok (.Ok Q))
    (sizing : error.Limits) (layout : dense.DenseLayout)
    (admitted : dense.FrontierQuery.dense_layout Q sizing = ok (.Ok layout))
    (index : Std.Usize) (selected : dense.access.DenseSignature)
    (chosen : dense.access.DenseLayout.signature layout index = ok (some selected))
    (scratch : Slice Bool) (limits : error.Limits) :
    selected.layout.subject = Q ∧ selected.index = index ∧
      ∃ checked : Frontier.Query.Valid selected.layout.subject, ∃ pair,
        intuit_dense_decode_extraction_root selected scratch limits = ok pair ∧
        Outcome selected checked scratch limits pair := by
  obtain ⟨_, _, checked⟩ := Frontier.Query.valid_of_construction P valid F nodes nonempty world Q queried
  obtain ⟨retained, word, signatureValid⟩ := Access.constructed_signature Q sizing layout admitted index selected chosen
  have selectedChecked : Frontier.Query.Valid selected.layout.subject := retained ▸ checked
  exact ⟨retained, word, selectedChecked, run selected signatureValid selectedChecked scratch limits⟩

theorem semantic_values (selected : dense.access.DenseSignature) (valid : Access.ValidSignature selected)
    (checked : Frontier.Query.Valid selected.layout.subject) :
    values selected.index.val selected.layout.subject.query.formula.nodes (nodesValid selected checked) =
      Signature.values (BoundaryCoverage.program selected.layout.subject checked)
        ((StorageNumbering.signatureIndex (BoundaryCoverage.program selected.layout.subject checked)).symm
          (Access.signatureIndex selected valid checked)) := by
  rw [numbering]
  apply vocabulary
  exact congrArg (fun atom : Std.Usize => atom.val) (Frontier.Check.subject selected.layout.subject checked).vocabulary

theorem returned_semantic (selected : dense.access.DenseSignature) (valid : Access.ValidSignature selected)
    (checked : Frontier.Query.Valid selected.layout.subject) (scratch after : Slice Bool)
    (limits : error.Limits) (decoded : dense.decode.DenseValues)
    (accepted : dense.decode.DenseSignature.decode selected scratch limits = ok (.Ok decoded, after)) :
    decoded.signature = selected ∧ decoded.values.val.length = selected.layout.subject.query.formula.nodes.val.length ∧
      ∀ i : Fin selected.layout.subject.query.formula.nodes.val.length, decoded.values.val.getD i.val false =
        Signature.values (BoundaryCoverage.program selected.layout.subject checked)
          ((StorageNumbering.signatureIndex (BoundaryCoverage.program selected.layout.subject checked)).symm
            (Access.signatureIndex selected valid checked)) i := by
  obtain ⟨_, capacity, _, retained, contents, preserved, initialized⟩ :=
    returned selected valid checked scratch after limits decoded accepted
  refine ⟨retained, ?_, ?_⟩
  · rw [contents, List.length_take, preserved.1, min_eq_left capacity]
  · intro i
    rw [← semantic_values selected valid checked]
    rw [contents]
    have same : (after.val.take selected.layout.subject.query.formula.nodes.val.length).getD i.val false =
        after.val.getD i.val false := by
      simp only [List.getD, List.getElem?_take, i.isLt, ite_true]
    rw [same]
    exact initialized i i.isLt

theorem budget_returned (selected : dense.access.DenseSignature) (valid : Access.ValidSignature selected)
    (checked : Frontier.Query.Valid selected.layout.subject) (scratch after : Slice Bool)
    (budget rest : error.Budget) (decoded : dense.decode.DenseValues)
    (accepted : dense.decode.DenseSignature.decode_with_budget selected scratch budget = ok (.Ok (decoded, rest), after)) :
    selected.layout.subject.query.formula.nodes.val.length ≤ scratch.val.length ∧
      rest.remaining.val + selected.layout.subject.query.formula.nodes.val.length = budget.remaining.val ∧
      decoded.signature = selected ∧
      decoded.values.val = after.val.take selected.layout.subject.query.formula.nodes.val.length ∧
      Written selected.layout.subject.query.formula (nodesValid selected checked) selected.index scratch after
        selected.layout.subject.query.formula.nodes.val.length := by
  obtain ⟨pair, actual, outcome⟩ := budget_run selected valid checked scratch budget
  rw [accepted] at actual
  cases actual
  exact outcome

theorem budget_semantic (selected : dense.access.DenseSignature) (valid : Access.ValidSignature selected)
    (checked : Frontier.Query.Valid selected.layout.subject) (scratch after : Slice Bool)
    (budget rest : error.Budget) (decoded : dense.decode.DenseValues)
    (accepted : dense.decode.DenseSignature.decode_with_budget selected scratch budget = ok (.Ok (decoded, rest), after)) :
    decoded.signature = selected ∧ decoded.values.val.length = selected.layout.subject.query.formula.nodes.val.length ∧
      ∀ i : Fin selected.layout.subject.query.formula.nodes.val.length, decoded.values.val.getD i.val false =
        Signature.values (BoundaryCoverage.program selected.layout.subject checked)
          ((StorageNumbering.signatureIndex (BoundaryCoverage.program selected.layout.subject checked)).symm
            (Access.signatureIndex selected valid checked)) i := by
  obtain ⟨capacity, _, retained, contents, preserved, initialized⟩ :=
    budget_returned selected valid checked scratch after budget rest decoded accepted
  refine ⟨retained, ?_, ?_⟩
  · rw [contents, List.length_take, preserved.1, min_eq_left capacity]
  · intro i
    rw [← semantic_values selected valid checked, contents]
    have same : (after.val.take selected.layout.subject.query.formula.nodes.val.length).getD i.val false =
        after.val.getD i.val false := by
      simp only [List.getD, List.getElem?_take, i.isLt, ite_true]
    rw [same]
    exact initialized i i.isLt

theorem budget_preserves (selected : dense.access.DenseSignature) (valid : Access.ValidSignature selected)
    (checked : Frontier.Query.Valid selected.layout.subject) (scratch after : Slice Bool)
    (budget : error.Budget) (result : core.result.Result (dense.decode.DenseValues × error.Budget) error.Refusal)
    (returned : dense.decode.DenseSignature.decode_with_budget selected scratch budget = ok (result, after)) :
    Preserves scratch after 0 selected.layout.subject.query.formula.nodes.val.length := by
  obtain ⟨pair, actual, outcome⟩ := budget_run selected valid checked scratch budget
  rw [returned] at actual
  cases actual
  cases result with
  | Err refusal =>
    rcases outcome with storage | work
    · have unchanged : after = scratch := storage.2.1
      rw [unchanged]
      exact preserves_refl scratch _ _
    · refine ⟨work.2.2.2.1.1, ?_⟩
      intro position outside
      exact work.2.2.2.1.2 position (by rcases outside with before | after; exact Or.inl before; exact Or.inr (by omega))
  | Ok pair => exact outcome.2.2.2.2.1

end Intuit.Dense.Decode

/-- info: 'Intuit.Dense.Decode.nodesValid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Decode.nodesValid

/-- info: 'Intuit.Dense.Decode.signature' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Dense.Decode.signature

/-- info: 'Intuit.Dense.Decode.decoded_values' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Dense.Decode.decoded_values

/-- info: 'Intuit.Dense.Decode.work' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Decode.work

/-- info: 'Intuit.Dense.Decode.extraction_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Decode.extraction_root

/-- info: 'Intuit.Dense.Decode.input_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Decode.input_refusal

/-- info: 'Intuit.Dense.Decode.storage_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Decode.storage_refusal

/-- info: 'Intuit.Dense.Decode.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Decode.run

/-- info: 'Intuit.Dense.Decode.returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Decode.returned

/-- info: 'Intuit.Dense.Decode.accept_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Decode.accept_iff

/-- info: 'Intuit.Dense.Decode.constructed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Decode.constructed

/-- info: 'Intuit.Dense.Decode.semantic_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Decode.semantic_values

/-- info: 'Intuit.Dense.Decode.returned_semantic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Decode.returned_semantic

/-- info: 'Intuit.Dense.Decode.budget_storage_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Decode.budget_storage_refusal

/-- info: 'Intuit.Dense.Decode.budget_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Decode.budget_run

/-- info: 'Intuit.Dense.Decode.budget_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Decode.budget_returned

/-- info: 'Intuit.Dense.Decode.budget_semantic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Decode.budget_semantic

/-- info: 'Intuit.Dense.Decode.budget_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Decode.budget_preserves
