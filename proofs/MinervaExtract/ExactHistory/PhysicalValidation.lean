import ExactHistory.Refinement
import ExactHistory.BudgetScan

/-! Total bounded validation of physical occurrence tables. -/

namespace ExactHistory.Physical

open Aeneas Aeneas.Std Result ControlFlow WP exact_history physical

deriving instance DecidableEq for Birth, Endpoint, Selection, Prerequisite, Tables, physical.Configuration, TableError

def BirthValid (events : ℕ) : Birth → Prop
  | .Seed => True
  | .Event b => b.val < events

def SelectionValid (outputs inputs : Slice Endpoint) : Selection → Prop
  | .Silent => True
  | .Pair o i => ∃ (ho : o.val < outputs.val.length) (hi : i.val < inputs.val.length),
      outputs.val[o.val].subject = inputs.val[i.val].subject

def Distinct : Selection → Selection → Prop
  | .Pair o i, .Pair p j => o ≠ p ∧ i ≠ j
  | _, _ => True

def EdgeValid (events : ℕ) (edge : Prerequisite) : Prop :=
  edge.before.val < events ∧ edge.after.val < events

def Valid (tables : Tables) : Prop :=
  (∀ e ∈ tables.outputs.val, BirthValid tables.events.val.length e.birth) ∧
  (∀ e ∈ tables.inputs.val, BirthValid tables.events.val.length e.birth) ∧
  (∀ s ∈ tables.events.val, SelectionValid tables.outputs tables.inputs s) ∧
  (∀ (a b : Fin tables.events.val.length), a.val < b.val →
    Distinct tables.events.val[a.val] tables.events.val[b.val]) ∧
  (∀ e ∈ tables.prerequisites.val, EdgeValid tables.events.val.length e)

abbrev Checked (r : core.result.Result Std.Usize TableError) (P : Prop) (work budget : ℕ) : Prop :=
  BudgetScan.Checked r P work budget

private abbrev scanWork := BudgetScan.work

private def scanBody (n : Std.Usize)
    (test : Std.Usize → Std.Usize → Result (core.result.Result Std.Usize TableError))
    (remaining i : Std.Usize) :=
  BudgetScan.body TableError.WorkBudget n test remaining i

private theorem scan (n budget : Std.Usize) (P : ℕ → Prop) (extra : ℕ → ℕ)
    (test : Std.Usize → Std.Usize → Result (core.result.Result Std.Usize TableError))
    (tested : ∀ i remaining, i.val < n.val → ∃ r, test i remaining = ok r ∧
      Checked r (P i.val) (extra i.val) remaining.val) :
    ∃ r, loop (fun (remaining, i) => scanBody n test remaining i) (budget, 0#usize) = ok r ∧
      Checked r (∀ j, j < n.val → P j) (scanWork extra n.val) budget.val := by
  simpa only [scanBody, scanWork, Checked] using
    (BudgetScan.scan TableError.WorkBudget n budget P extra test tested)

theorem output_birth (endpoint : Endpoint) (position events : Std.Usize) :
    ∃ r, Tables.output_birth endpoint position events = ok r ∧
      (r = .Ok () ↔ BirthValid events.val endpoint.birth) := by
  cases h : endpoint.birth <;> simp [Tables.output_birth, h, BirthValid]
  split <;> simp_all

theorem input_birth (endpoint : Endpoint) (position events : Std.Usize) :
    ∃ r, Tables.input_birth endpoint position events = ok r ∧
      (r = .Ok () ↔ BirthValid events.val endpoint.birth) := by
  cases h : endpoint.birth <;> simp [Tables.input_birth, h, BirthValid]
  split <;> simp_all

theorem selection (outputs inputs : Slice Endpoint) (s : Selection) (event : Std.Usize) :
    ∃ r, Tables.selection outputs inputs s event = ok r ∧
      (r = .Ok () ↔ SelectionValid outputs inputs s) := by
  cases s with
  | Silent => exact ⟨.Ok (), rfl, by simp [SelectionValid]⟩
  | Pair o i =>
      rw [Tables.selection]
      by_cases ho : o.val < outputs.val.length
      · have hno : ¬o >= Slice.len outputs := by simpa using Nat.not_le_of_lt ho
        simp only [hno]
        by_cases hi : i.val < inputs.val.length
        · have hni : ¬i >= Slice.len inputs := by simpa using Nat.not_le_of_lt hi
          simp only [hni, slice_index outputs o ho, slice_index inputs i hi, bind_tc_ok]
          split <;> simp_all [SelectionValid]
          split <;> simp_all
          exact UScalar.eq_of_val_eq (by assumption)
        · have hni : i >= Slice.len inputs := by simpa using Nat.le_of_not_gt hi
          simp [hni, SelectionValid, hi]
      · have hno : o >= Slice.len outputs := by simpa using Nat.le_of_not_gt ho
        simp [hno, SelectionValid, ho]

theorem distinct (left right : Selection) (first second : Std.Usize) :
    ∃ r, Tables.distinct left right first second = ok r ∧ (r = .Ok () ↔ Distinct left right) := by
  cases left <;> cases right <;> simp [Tables.distinct, Distinct]
  split <;> simp_all
  split <;> simp_all

theorem prerequisite (edge : Prerequisite) (position events : Std.Usize) :
    ∃ r, Tables.prerequisite edge position events = ok r ∧
      (r = .Ok () ↔ EdgeValid events.val edge) := by
  simp only [Tables.prerequisite]
  split <;> simp_all [EdgeValid]
  split <;> simp_all

private def unitTest (test : Result (core.result.Result Unit TableError)) (remaining : Std.Usize) :
    Result (core.result.Result Std.Usize TableError) :=
  test >>= fun r => match r with
  | .Ok _ => ok (.Ok remaining)
  | .Err e => ok (.Err e)

private theorem unit_checked (test : Result (core.result.Result Unit TableError)) (P : Prop)
    (checked : ∃ r, test = ok r ∧ (r = .Ok () ↔ P)) (remaining : Std.Usize) :
    ∃ r, unitTest test remaining = ok r ∧ Checked r P 0 remaining.val := by
  obtain ⟨r, hr, hp⟩ := checked
  cases r with
  | Ok u => cases u; exact ⟨.Ok remaining, by simp [unitTest, hr], by simp [Checked, BudgetScan.Checked, hp.mp rfl]⟩
  | Err e => exact ⟨.Err e, by simp [unitTest, hr], by simpa [Checked, BudgetScan.Checked] using hp.not.mp (by simp)⟩

private theorem scanWork_zero (n : ℕ) : scanWork (fun _ => 0) n = n := by
  induction n <;> simp_all [scanWork, BudgetScan.work]

private theorem scan_unit (n budget : Std.Usize) (P : ℕ → Prop)
    (test : Std.Usize → Result (core.result.Result Unit TableError))
    (tested : ∀ i, i.val < n.val → ∃ r, test i = ok r ∧ (r = .Ok () ↔ P i.val)) :
    ∃ r, loop (fun (remaining, i) => scanBody n (fun j rem => unitTest (test j) rem) remaining i)
      (budget, 0#usize) = ok r ∧ Checked r (∀ j, j < n.val → P j) n.val budget.val := by
  simpa only [scanWork_zero] using scan n budget P (fun _ => 0)
    (fun i rem => unitTest (test i) rem) (fun i rem hi => unit_checked _ _ (tested i hi) rem)

private theorem all_rows {α : Type} (rows : List α) (P : α → Prop) :
    (∀ j, j < rows.length → ∀ hj : j < rows.length, P rows[j]) ↔ ∀ row ∈ rows, P row := by
  constructor
  · intro all row member
    obtain ⟨j, hj, same⟩ := List.getElem_of_mem member
    exact same ▸ all j hj hj
  · intro all j hj _
    exact all _ (List.getElem_mem hj)

private theorem checked_congr {r : core.result.Result Std.Usize TableError} {P Q : Prop}
    {cost budget : ℕ} (same : P ↔ Q) : Checked r P cost budget ↔ Checked r Q cost budget := by
  cases r <;> simp [Checked, BudgetScan.Checked, same]

theorem output_births (outputs : Slice Endpoint) (events budget : Std.Usize) :
    ∃ r, Tables.output_births outputs events budget = ok r ∧
      Checked r (∀ e ∈ outputs.val, BirthValid events.val e.birth) outputs.val.length budget.val := by
  let test := fun i => Slice.index_usize outputs i >>= fun e => Tables.output_birth e i events
  obtain ⟨r, hr, hp⟩ := scan_unit (Slice.len outputs) budget
    (fun j => ∀ hj : j < outputs.val.length, BirthValid events.val outputs.val[j].birth) test (by
      intro i hi
      have bound : i.val < outputs.val.length := by simpa using hi
      dsimp [test]
      rw [slice_index outputs i bound]
      simpa [bound] using output_birth outputs.val[i.val] i events)
  refine ⟨r, ?_, (checked_congr (all_rows outputs.val _)).mp hp⟩
  have bodies : (fun (rem, i) => Tables.output_births_loop.body outputs events rem i) =
      (fun (rem, i) => scanBody (Slice.len outputs) (fun j rem => unitTest (test j) rem) rem i) := by
    funext ⟨rem, i⟩
    simp only [Tables.output_births_loop.body, scanBody, BudgetScan.body, test, unitTest, bind_assoc]
    split
    · split
      · rfl
      · congr 1
        funext rest
        congr 1
        funext e
        congr 1
        funext result
        cases result <;> rfl
    · rfl
  simpa only [Tables.output_births, Tables.output_births_loop, bodies] using hr

theorem input_births (inputs : Slice Endpoint) (events budget : Std.Usize) :
    ∃ r, Tables.input_births inputs events budget = ok r ∧
      Checked r (∀ e ∈ inputs.val, BirthValid events.val e.birth) inputs.val.length budget.val := by
  let test := fun i => Slice.index_usize inputs i >>= fun e => Tables.input_birth e i events
  obtain ⟨r, hr, hp⟩ := scan_unit (Slice.len inputs) budget
    (fun j => ∀ hj : j < inputs.val.length, BirthValid events.val inputs.val[j].birth) test (by
      intro i hi
      have bound : i.val < inputs.val.length := by simpa using hi
      dsimp [test]
      rw [slice_index inputs i bound]
      simpa [bound] using input_birth inputs.val[i.val] i events)
  refine ⟨r, ?_, (checked_congr (all_rows inputs.val _)).mp hp⟩
  have bodies : (fun (rem, i) => Tables.input_births_loop.body inputs events rem i) =
      (fun (rem, i) => scanBody (Slice.len inputs) (fun j rem => unitTest (test j) rem) rem i) := by
    funext ⟨rem, i⟩
    simp only [Tables.input_births_loop.body, scanBody, BudgetScan.body, test, unitTest, bind_assoc]
    split
    · split
      · rfl
      · congr 1
        funext rest
        congr 1
        funext e
        congr 1
        funext result
        cases result <;> rfl
    · rfl
  simpa only [Tables.input_births, Tables.input_births_loop, bodies] using hr

theorem dependencies (edges : Slice Prerequisite) (events budget : Std.Usize) :
    ∃ r, Tables.dependencies edges events budget = ok r ∧
      Checked r (∀ e ∈ edges.val, EdgeValid events.val e) edges.val.length budget.val := by
  let test := fun i => Slice.index_usize edges i >>= fun e => Tables.prerequisite e i events
  obtain ⟨r, hr, hp⟩ := scan_unit (Slice.len edges) budget
    (fun j => ∀ hj : j < edges.val.length, EdgeValid events.val edges.val[j]) test (by
      intro i hi
      have bound : i.val < edges.val.length := by simpa using hi
      dsimp [test]
      rw [slice_index edges i bound]
      simpa [bound] using prerequisite edges.val[i.val] i events)
  refine ⟨r, ?_, (checked_congr (all_rows edges.val _)).mp hp⟩
  have bodies : (fun (rem, i) => Tables.dependencies_loop.body edges events rem i) =
      (fun (rem, i) => scanBody (Slice.len edges) (fun j rem => unitTest (test j) rem) rem i) := by
    funext ⟨rem, i⟩
    simp only [Tables.dependencies_loop.body, scanBody, BudgetScan.body, test, unitTest, bind_assoc]
    split
    · split
      · rfl
      · congr 1
        funext rest
        congr 1
        funext e
        congr 1
        funext result
        cases result <;> rfl
    · rfl
  simpa only [Tables.dependencies, Tables.dependencies_loop, bodies] using hr

theorem prior (events : Slice Selection) (second budget : Std.Usize)
    (bound : second.val < events.val.length) :
    ∃ r, Tables.prior events second budget = ok r ∧
      Checked r (∀ a : Fin events.val.length, a.val < second.val →
        Distinct events.val[a.val] events.val[second.val]) second.val budget.val := by
  let test := fun i => Slice.index_usize events i >>= fun left =>
    Slice.index_usize events second >>= fun right => Tables.distinct left right i second
  obtain ⟨r, hr, hp⟩ := scan_unit second budget
    (fun j => ∀ hj : j < events.val.length, Distinct events.val[j] events.val[second.val]) test (by
      intro i hi
      have hilt : i.val < events.val.length := hi.trans bound
      dsimp [test]
      simp only [slice_index events i hilt, slice_index events second bound, bind_tc_ok]
      simpa [hilt] using distinct events.val[i.val] events.val[second.val] i second)
  refine ⟨r, ?_, (checked_congr ?_).mp hp⟩
  · have bodies : (fun (rem, i) => Tables.prior_loop.body events second rem i) =
        (fun (rem, i) => scanBody second (fun j rem => unitTest (test j) rem) rem i) := by
      funext ⟨rem, i⟩
      simp only [Tables.prior_loop.body, scanBody, BudgetScan.body, test, unitTest, bind_assoc]
      split
      · split
        · rfl
        · congr 1
          funext rest
          congr 1
          funext left
          congr 1
          funext right
          congr 1
          funext result
          cases result <;> rfl
      · rfl
    simpa only [Tables.prior, Tables.prior_loop, bodies] using hr
  · constructor
    · intro all a ha
      exact all a.val ha a.isLt
    · intro all j hj hj'
      exact all ⟨j, hj'⟩ hj

private theorem scanWork_id (n : ℕ) : scanWork id n = n * (n + 1) / 2 := by
  have double : 2 * scanWork id n = n * (n + 1) := by
    induction n with
    | zero => simp [scanWork, BudgetScan.work]
    | succ n ih => simp only [scanWork, BudgetScan.work, id_eq]; nlinarith
  omega

theorem matching (outputs inputs : Slice Endpoint) (events : Slice Selection) (budget : Std.Usize) :
    ∃ r, Tables.matching outputs inputs events budget = ok r ∧
      Checked r ((∀ s ∈ events.val, SelectionValid outputs inputs s) ∧
        ∀ (a b : Fin events.val.length), a.val < b.val → Distinct events.val[a.val] events.val[b.val])
        (events.val.length * (events.val.length + 1) / 2) budget.val := by
  let test := fun i rem => Slice.index_usize events i >>= fun s =>
    Tables.selection outputs inputs s i >>= fun r => match r with
    | .Err e => ok (.Err e)
    | .Ok _ => Tables.prior events i rem
  let P := fun j => ∀ hj : j < events.val.length,
    SelectionValid outputs inputs events.val[j] ∧
      ∀ a : Fin events.val.length, a.val < j → Distinct events.val[a.val] events.val[j]
  obtain ⟨r, hr, hp⟩ := scan (Slice.len events) budget P id test (by
    intro i rem hi
    have bound : i.val < events.val.length := by simpa using hi
    dsimp [test]
    rw [slice_index events i bound]
    simp only [bind_tc_ok]
    obtain ⟨r, hr, hp⟩ := selection outputs inputs events.val[i.val] i
    rw [hr]
    simp only [bind_tc_ok]
    cases r with
    | Err e =>
        refine ⟨.Err e, rfl, ?_⟩
        have invalid : ¬SelectionValid outputs inputs events.val[i.val] := hp.not.mp (by simp)
        simp [Checked, BudgetScan.Checked, P, bound, invalid]
    | Ok u =>
        cases u
        obtain ⟨r, hr, hprior⟩ := prior events i rem bound
        refine ⟨r, hr, ?_⟩
        have valid := hp.mp rfl
        cases r <;> simpa [Checked, BudgetScan.Checked, P, bound, valid] using hprior)
  refine ⟨r, ?_, (checked_congr ?_).mp (by simpa only [scanWork_id, Slice.len_val] using hp)⟩
  · have bodies : (fun (rem, i) => Tables.matching_loop.body outputs inputs events rem i) =
        (fun (rem, i) => scanBody (Slice.len events) test rem i) := by
      funext ⟨rem, i⟩
      simp only [Tables.matching_loop.body, scanBody, BudgetScan.body, test, bind_assoc]
      split
      · split
        · rfl
        · congr 1
          funext rest
          congr 1
          funext row
          congr 1
          funext checked
          cases checked with
          | Err e => rfl
          | Ok u =>
              simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
              congr 1
              funext result
              cases result <;> rfl
      · rfl
    simpa only [Tables.matching, Tables.matching_loop, bodies] using hr
  · dsimp [P]
    constructor
    · intro all
      constructor
      · refine (all_rows events.val (SelectionValid outputs inputs)).mp ?_
        intro j hj _
        exact (all j hj hj).1
      · intro a b hab
        exact (all b.val b.isLt b.isLt).2 a hab
    · rintro ⟨valid, unique⟩ j hj _
      exact ⟨valid _ (List.getElem_mem hj), fun a ha => unique a ⟨j, hj⟩ ha⟩

private def chain (first : Result (core.result.Result Std.Usize TableError))
    (next : Std.Usize → Result (core.result.Result Std.Usize TableError)) :=
  BudgetScan.chain first next

private theorem checked_bind (first : Result (core.result.Result Std.Usize TableError))
    (next : Std.Usize → Result (core.result.Result Std.Usize TableError))
    (P Q : Prop) (c d budget : ℕ)
    (first_checked : ∃ r, first = ok r ∧ Checked r P c budget)
    (next_checked : ∀ remaining, ∃ r, next remaining = ok r ∧ Checked r Q d remaining.val) :
    ∃ r, chain first next = ok r ∧ Checked r (P ∧ Q) (c + d) budget := by
  simpa only [chain, Checked] using
    (BudgetScan.checked_bind first next P Q c d budget first_checked next_checked)

def work (tables : Tables) : ℕ :=
  tables.outputs.val.length + tables.inputs.val.length +
    tables.events.val.length * (tables.events.val.length + 1) / 2 + tables.prerequisites.val.length

private def validate (tables : Tables) (budget : Std.Usize) :=
  chain (Tables.output_births tables.outputs (Slice.len tables.events) budget) fun remaining =>
    chain (Tables.input_births tables.inputs (Slice.len tables.events) remaining) fun remaining =>
      chain (Tables.matching tables.outputs tables.inputs tables.events remaining) fun remaining =>
        Tables.dependencies tables.prerequisites (Slice.len tables.events) remaining

private theorem validation (tables : Tables) (budget : Std.Usize) :
    ∃ r, validate tables budget = ok r ∧ Checked r (Valid tables) (work tables) budget.val := by
  have result := checked_bind _ _ _ _ _ _ _ (output_births tables.outputs (Slice.len tables.events) budget)
    (fun remaining => checked_bind _ _ _ _ _ _ _ (input_births tables.inputs (Slice.len tables.events) remaining)
      (fun remaining => checked_bind _ _ _ _ _ _ _ (matching tables.outputs tables.inputs tables.events remaining)
        (fun remaining => dependencies tables.prerequisites (Slice.len tables.events) remaining)))
  simpa only [validate, Valid, work, Slice.len_val, and_assoc, Nat.add_assoc] using result

theorem check (tables : Tables) (budget : Std.Usize) :
    ∃ r, Tables.check tables budget = ok r ∧
      match r with
      | .Err _ => ¬(Valid tables ∧ work tables ≤ budget.val)
      | .Ok (configuration, remaining) => configuration.tables = tables ∧ Valid tables ∧
          work tables + remaining.val = budget.val := by
  have program : Tables.check tables budget =
      (validate tables budget >>= fun r => match r with
      | .Err e => ok (.Err e)
      | .Ok remaining => ok (.Ok (⟨tables⟩, remaining))) := by
    simp only [Tables.check, validate, chain, BudgetScan.chain, bind_assoc]
    congr 1
    funext output
    cases output with
    | Err e => rfl
    | Ok out =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, bind_assoc]
        congr 1
        funext input
        cases input with
        | Err e => rfl
        | Ok inp =>
            simp only [bind_tc_ok, bind_assoc]
            congr 1
            funext matching
            cases matching with
            | Err e => rfl
            | Ok mat =>
                simp only [bind_tc_ok]
                congr 1
                funext edges
                cases edges <;> rfl
  obtain ⟨r, hr, hp⟩ := validation tables budget
  rw [program, hr]
  cases r with
  | Err e => exact ⟨.Err e, rfl, hp⟩
  | Ok rest => exact ⟨.Ok (⟨tables⟩, rest), rfl, rfl, hp⟩

theorem check_accepts_iff (tables : Tables) (budget : Std.Usize) :
    (∃ configuration remaining, Tables.check tables budget = ok (.Ok (configuration, remaining))) ↔
      Valid tables ∧ work tables ≤ budget.val := by
  obtain ⟨r, hr, hp⟩ := check tables budget
  cases r with
  | Err e => simp [hr, hp]
  | Ok pair =>
      obtain ⟨configuration, remaining⟩ := pair
      have enough : work tables ≤ budget.val := by omega
      simp [hr, hp.2.1, enough]

end ExactHistory.Physical

/-- info: 'ExactHistory.Physical.output_birth' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Physical.output_birth

/-- info: 'ExactHistory.Physical.input_birth' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Physical.input_birth

/-- info: 'ExactHistory.Physical.selection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Physical.selection

/-- info: 'ExactHistory.Physical.distinct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Physical.distinct

/-- info: 'ExactHistory.Physical.prerequisite' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Physical.prerequisite

/-- info: 'ExactHistory.Physical.output_births' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Physical.output_births

/-- info: 'ExactHistory.Physical.input_births' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Physical.input_births

/-- info: 'ExactHistory.Physical.dependencies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Physical.dependencies

/-- info: 'ExactHistory.Physical.prior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Physical.prior

/-- info: 'ExactHistory.Physical.matching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Physical.matching

/-- info: 'ExactHistory.Physical.check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Physical.check

/-- info: 'ExactHistory.Physical.check_accepts_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Physical.check_accepts_iff
