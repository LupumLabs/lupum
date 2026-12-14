import ExactHistory.PhysicalRefinement

/-! Bounded generated replay checks every strict prefix of the supplied word. -/

namespace ExactHistory.Replay

open Aeneas Aeneas.Std Result ControlFlow WP exact_history replay physical

deriving instance DecidableEq for ReplayError, BirthState, CheckedReplay

def PriorChecked (r : core.result.Result (Bool × Std.Usize) ReplayError)
    (present : Prop) (cost budget : ℕ) : Prop :=
  match r with
  | .Ok (found, remaining) => (found = true ↔ present) ∧ cost + remaining.val = budget
  | .Err error => error = .WorkBudget ∧ budget < cost

theorem prior (word : Slice Std.Usize) (end_ event budget : Std.Usize)
    (bound : end_.val ≤ word.val.length) :
    ∃ r, CheckedReplay.prior word end_ event budget = ok r ∧
      PriorChecked r (event ∈ word.val.take end_.val) end_.val budget.val := by
  let inv := fun p : Std.Usize × Bool × Std.Usize => p.2.2.val ≤ end_.val ∧
    p.2.2.val + p.1.val = budget.val ∧ (p.2.1 = true ↔ event ∈ word.val.take p.2.2.val)
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun p => end_.val - p.2.2.val)
  · rintro ⟨remaining, found, i⟩ ⟨hi, spent, seen⟩
    dsimp at hi spent seen ⊢
    rw [CheckedReplay.prior_loop.body]
    by_cases hlt : i.val < end_.val
    · have less : i < end_ := hlt
      have inside : i.val < word.val.length := lt_of_lt_of_le hlt bound
      simp only [less, if_pos]
      by_cases zero : remaining = 0#usize
      · simp only [zero, if_pos, spec_ok, PriorChecked]
        refine ⟨trivial, ?_⟩
        have exhausted : remaining.val = 0 := by simp [zero]
        omega
      · simp only [zero, if_false]
        obtain ⟨rest, hrest, rest_value⟩ := spec_imp_exists
          (Std.Usize.sub_spec (x := remaining) (y := 1#usize) (by scalar_tac))
        have rest_eq : rest.val = remaining.val - 1 := by simpa using rest_value.1
        obtain ⟨next, hnext, next_value⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
        have next_eq : next.val = i.val + 1 := by simpa using next_value
        rw [hrest]
        simp only [bind_tc_ok, slice_index word i inside]
        rw [hnext]
        simp only [bind_tc_ok, spec_ok]
        dsimp! only [inv]
        refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
        · have nonzero : remaining.val ≠ 0 := by simpa using zero
          omega
        · simp only [next_eq, List.take_succ_eq_append_getElem inside, List.mem_append,
            List.mem_singleton, Bool.or_eq_true, decide_eq_true_eq]
          exact or_congr seen eq_comm
    · have less : ¬i < end_ := hlt
      have equal : i.val = end_.val := by omega
      simp only [less, if_false, spec_ok, PriorChecked]
      exact ⟨by simpa [equal] using seen, by simpa [equal] using spent⟩
  · exact ⟨by simp, by simp, by simp⟩

def Born (history : List Std.Usize) : Birth → Prop
  | .Seed => True
  | .Event event => event ∈ history

def birthWork (position : ℕ) : Birth → ℕ
  | .Seed => 0
  | .Event _ => position

def BirthChecked (r : core.result.Result (BirthState × Std.Usize) ReplayError)
    (present : Prop) (cost budget : ℕ) : Prop :=
  match r with
  | .Ok (state, remaining) => (state = .Ready ↔ present) ∧ cost + remaining.val = budget
  | .Err error => error = .WorkBudget ∧ budget < cost

theorem birth (word : Slice Std.Usize) (position budget : Std.Usize) (b : Birth)
    (bound : position.val ≤ word.val.length) :
    ∃ r, CheckedReplay.birth word position b budget = ok r ∧
      BirthChecked r (Born (word.val.take position.val) b) (birthWork position.val b) budget.val := by
  cases b with
  | Seed => exact ⟨.Ok (.Ready, budget), rfl, by simp [BirthChecked, Born, birthWork]⟩
  | Event event =>
      obtain ⟨r, hr, hp⟩ := prior word position event budget bound
      rw [CheckedReplay.birth, hr]
      cases r with
      | Err error => exact ⟨.Err error, rfl, hp⟩
      | Ok pair =>
          rcases pair with ⟨found, rest⟩
          cases found
          · exact ⟨.Ok (.Waiting event, rest), rfl,
              by simpa [PriorChecked, BirthChecked, Born, birthWork] using hp⟩
          · exact ⟨.Ok (.Ready, rest), rfl,
              by simpa [PriorChecked, BirthChecked, Born, birthWork] using hp⟩

private def edgeTest (edges : Slice Prerequisite) (word : Slice Std.Usize)
    (position event index budget : Std.Usize) : Result (core.result.Result Std.Usize ReplayError) := do
  let edge ← Slice.index_usize edges index
  if edge.after = event then
    let result ← CheckedReplay.prior word position edge.before budget
    match result with
    | .Err error => ok (.Err error)
    | .Ok (found, rest) =>
        if found then ok (.Ok rest) else ok (.Err (ReplayError.Prerequisite position index))
  else ok (.Ok budget)

def prerequisiteWork (edges : List Prerequisite) (position : ℕ) (event : Std.Usize) : ℕ :=
  BudgetScan.work (fun j => match edges[j]? with
    | none => 0
    | some edge => if edge.after = event then position else 0)
    edges.length

theorem prerequisites (edges : Slice Prerequisite) (word : Slice Std.Usize)
    (position event budget : Std.Usize) (bound : position.val ≤ word.val.length) :
    ∃ r, CheckedReplay.prerequisites edges word position event budget = ok r ∧
      BudgetScan.Checked r (∀ edge ∈ edges.val, edge.after = event →
        edge.before ∈ word.val.take position.val) (prerequisiteWork edges.val position.val event)
        budget.val := by
  let P := fun j => ∀ hj : j < edges.val.length,
    edges.val[j].after = event → edges.val[j].before ∈ word.val.take position.val
  let extra := fun (j : ℕ) => match edges.val[j]? with
    | none => 0
    | some edge => if edge.after = event then position.val else 0
  obtain ⟨r, hr, hp⟩ := BudgetScan.scan ReplayError.WorkBudget (Slice.len edges) budget P extra
    (edgeTest edges word position event) (by
      intro index remaining inside
      have hi : index.val < edges.val.length := inside
      simp only [edgeTest, slice_index edges index hi, bind_tc_ok]
      by_cases same : edges.val[index.val].after = event
      · simp only [same, if_pos]
        obtain ⟨r, hr, hp⟩ := prior word position edges.val[index.val].before remaining bound
        rw [hr]
        cases r with
        | Err error =>
            refine ⟨.Err error, rfl, ?_⟩
            simp only [PriorChecked] at hp
            simp [BudgetScan.Checked, extra, List.getElem?_eq_getElem hi, same]
            omega
        | Ok pair =>
            rcases pair with ⟨found, rest⟩
            cases found
            · refine ⟨.Err (.Prerequisite position index), rfl, ?_⟩
              simp only [PriorChecked, Bool.false_eq_true, false_iff] at hp
              simp [BudgetScan.Checked, P, extra, hi, same, hp.1]
            · refine ⟨.Ok rest, rfl, ?_⟩
              simp only [PriorChecked] at hp
              simpa [BudgetScan.Checked, P, extra, hi, List.getElem?_eq_getElem hi, same] using hp
      · exact ⟨.Ok remaining, by simp [same],
          by simp [BudgetScan.Checked, P, extra, hi, same]⟩)
  have properties : (∀ j, j < edges.val.length → P j) ↔
      ∀ edge ∈ edges.val, edge.after = event → edge.before ∈ word.val.take position.val := by
    constructor
    · intro all edge member
      obtain ⟨j, hj, same⟩ := List.getElem_of_mem member
      exact same ▸ all j hj hj
    · intro all j hj _
      exact all _ (List.getElem_mem hj)
  refine ⟨r, ?_, ?_⟩
  · have bodies : (fun (rem, i) => CheckedReplay.prerequisites_loop.body edges word position event rem i) =
        (fun (rem, i) => BudgetScan.body ReplayError.WorkBudget (Slice.len edges)
          (edgeTest edges word position event) rem i) := by
      funext ⟨rem, i⟩
      simp only [CheckedReplay.prerequisites_loop.body, BudgetScan.body, edgeTest, bind_assoc]
      split
      · split
        · rfl
        · congr 1
          funext rest
          congr 1
          funext edge
          split
          · simp only [bind_assoc]
            congr 1
            funext result
            cases result with
            | Err error => rfl
            | Ok pair => rcases pair with ⟨found, budget⟩; cases found <;> rfl
          · rfl
      · rfl
    simpa only [CheckedReplay.prerequisites, CheckedReplay.prerequisites_loop, bodies] using hr
  · cases r <;> simpa only [BudgetScan.Checked, prerequisiteWork, extra, Slice.len_val, properties] using hp

def rowWork (rows : List Endpoint) (index : Std.Usize) (position : ℕ) : ℕ :=
  if h : index.val < rows.length then 1 + birthWork position rows[index.val].birth else 0

private def endpointTest (rows : Slice Endpoint) (index : Std.Usize)
    (word : Slice Std.Usize) (position : Std.Usize) (failure : Std.Usize → ReplayError)
    (budget : Std.Usize) : Result (core.result.Result Std.Usize ReplayError) := do
  if budget = 0#usize then ok (.Err .WorkBudget)
  else
    let remaining ← budget - 1#usize
    let endpoint ← Slice.index_usize rows index
    let result ← CheckedReplay.birth word position endpoint.birth remaining
    let cf ← core.result.Result.Insts.CoreOpsTry.branch result
    match cf with
    | core.ops.control_flow.ControlFlow.Continue value =>
        let (state, rest) := value
        match state with
        | .Ready => ok (.Ok rest)
        | .Waiting event => ok (.Err (failure event))
    | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Std.Usize (core.convert.FromSame ReplayError) residual

private theorem endpoint_checked (rows : Slice Endpoint) (index : Std.Usize)
    (word : Slice Std.Usize) (position : Std.Usize) (failure : Std.Usize → ReplayError)
    (budget : Std.Usize) (inside : index.val < rows.val.length)
    (bound : position.val ≤ word.val.length) :
    ∃ r, endpointTest rows index word position failure budget = ok r ∧
      BudgetScan.Checked r (Born (word.val.take position.val) rows.val[index.val].birth)
        (rowWork rows.val index position.val) budget.val := by
  rw [endpointTest]
  by_cases zero : budget = 0#usize
  · exact ⟨.Err .WorkBudget, by simp [zero], by simp [BudgetScan.Checked, rowWork, inside, zero]⟩
  · simp only [zero, if_false]
    obtain ⟨remaining, hremaining, value⟩ := spec_imp_exists
      (Std.Usize.sub_spec (x := budget) (y := 1#usize) (by scalar_tac))
    have remaining_eq : remaining.val = budget.val - 1 := by simpa using value.1
    rw [hremaining]
    simp only [bind_tc_ok, slice_index rows index inside]
    obtain ⟨r, hr, hp⟩ := birth word position remaining rows.val[index.val].birth bound
    rw [hr]
    have nonzero : budget.val ≠ 0 := by simpa using zero
    cases r with
    | Err error =>
        refine ⟨.Err error, rfl, ?_⟩
        simp only [BirthChecked] at hp
        simp only [BudgetScan.Checked, rowWork, dif_pos inside]
        rintro ⟨_, enough⟩
        omega
    | Ok pair =>
        rcases pair with ⟨state, rest⟩
        cases state with
        | Waiting event =>
            refine ⟨.Err (failure event), rfl, ?_⟩
            rintro ⟨present, _⟩
            exact BirthState.noConfusion (hp.1.mpr present)
        | Ready =>
            refine ⟨.Ok rest, rfl, ?_⟩
            simp only [BirthChecked, true_iff] at hp
            exact ⟨hp.1, by simp only [rowWork, dif_pos inside]; omega⟩

def SelectedBorn (outputs inputs : List Endpoint) (history : List Std.Usize) : Selection → Prop
  | .Silent => True
  | .Pair output input => ∃ (ho : output.val < outputs.length) (hi : input.val < inputs.length),
      Born history outputs[output.val].birth ∧ Born history inputs[input.val].birth

def endpointsWork (outputs inputs : List Endpoint) (position : ℕ) : Selection → ℕ
  | .Silent => 0
  | .Pair output input => rowWork outputs output position + rowWork inputs input position

theorem endpoints (outputs inputs : Slice Endpoint) (word : Slice Std.Usize)
    (position budget : Std.Usize) (selection : Selection)
    (valid : Physical.SelectionValid outputs inputs selection) (bound : position.val ≤ word.val.length) :
    ∃ r, CheckedReplay.endpoints outputs inputs word position selection budget = ok r ∧
      BudgetScan.Checked r (SelectedBorn outputs.val inputs.val (word.val.take position.val) selection)
        (endpointsWork outputs.val inputs.val position.val selection) budget.val := by
  cases selection with
  | Silent => exact ⟨.Ok budget, rfl, by simp [BudgetScan.Checked, SelectedBorn, endpointsWork]⟩
  | Pair output input =>
      obtain ⟨ho, hi, _⟩ := valid
      let outputTest := endpointTest outputs output word position (ReplayError.OutputBirth position output)
      let inputTest := endpointTest inputs input word position (ReplayError.InputBirth position input)
      have result := BudgetScan.checked_bind (outputTest budget) inputTest
        (Born (word.val.take position.val) outputs.val[output.val].birth)
        (Born (word.val.take position.val) inputs.val[input.val].birth)
        (rowWork outputs.val output position.val) (rowWork inputs.val input position.val) budget.val
        (endpoint_checked outputs output word position _ budget ho bound)
        (fun remaining => endpoint_checked inputs input word position _ remaining hi bound)
      have program : CheckedReplay.endpoints outputs inputs word position (.Pair output input) budget =
          BudgetScan.chain (outputTest budget) inputTest := by
        simp only [CheckedReplay.endpoints, BudgetScan.chain, outputTest, inputTest, endpointTest]
        split
        · rfl
        · simp only [bind_assoc]
          congr 1
          funext remaining
          congr 1
          funext endpoint
          congr 1
          funext r
          cases r with
          | Err error => rfl
          | Ok pair => rcases pair with ⟨state, rest⟩; cases state <;> rfl
      obtain ⟨r, hr, hp⟩ := result
      refine ⟨r, program.trans hr, ?_⟩
      cases r <;> simpa [BudgetScan.Checked, SelectedBorn, endpointsWork, ho, hi] using hp

end ExactHistory.Replay

/-- info: 'ExactHistory.Replay.prior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Replay.prior

/-- info: 'ExactHistory.Replay.birth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Replay.birth

/-- info: 'ExactHistory.Replay.prerequisites' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Replay.prerequisites

/-- info: 'ExactHistory.Replay.endpoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Replay.endpoints
