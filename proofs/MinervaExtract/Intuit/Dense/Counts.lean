import Intuit.Dense.Arithmetic

/-! Exact counter and work invariants for every stored node and row header. -/

namespace Intuit.Dense

open Aeneas Aeneas.Std Result ControlFlow WP
open intuit intuit.error

abbrev Node := intuit.formula.Node
abbrev RowPrefix := intuit.rows.RowPrefix

def isImplication : Node → Bool
  | .Imp _ _ => true
  | _ => false

def isPending (header : RowPrefix) : Bool := !header.exhausted

theorem count_step {α : Type} (input : List α) (selected : α → Bool) (fallback : α) (index : ℕ)
    (inside : index < input.length) :
    (input.drop index).countP selected =
      (if selected (input.getD index fallback) then 1 else 0) + (input.drop (index + 1)).countP selected := by
  rw [List.drop_eq_getElem_cons inside]
  simp only [List.countP_cons]
  simp [List.getD, inside, Nat.add_comm]

theorem pending_increment (header : RowPrefix) (count : Std.Usize) (bounded : count.val < Usize.max) :
    ∃ next : Std.Usize, (if header.exhausted then ok count else count + 1#usize) = ok next ∧
      next.val = count.val + if isPending header then 1 else 0 := by
  cases exhausted : header.exhausted with
  | true => exact ⟨count, by simp, by simp [isPending, exhausted]⟩
  | false =>
    obtain ⟨next, run, value⟩ := spec_imp_exists
      (Std.Usize.add_spec (x := count) (y := 1#usize) (by scalar_tac))
    exact ⟨next, by simpa only [exhausted, Bool.false_eq_true, ite_false] using run,
      by simpa [isPending, exhausted] using value⟩

theorem implication_increment (node : Node) (count : Std.Usize) (bounded : count.val < Usize.max) :
    ∃ next : Std.Usize, (match node with
      | .Atom _ => ok count
      | .Bottom => ok count
      | .Top => ok count
      | .And _ _ => ok count
      | .Or _ _ => ok count
      | .Imp _ _ => count + 1#usize) = ok next ∧
      next.val = count.val + if isImplication node then 1 else 0 := by
  cases node <;> try exact ⟨count, rfl, by simp [isImplication]⟩
  obtain ⟨next, run, value⟩ := spec_imp_exists
    (Std.Usize.add_spec (x := count) (y := 1#usize) (by scalar_tac))
  exact ⟨next, run, by simpa [isImplication] using value⟩

def CountOutcome {α : Type} (input : List α) (selected : α → Bool) (budget : Budget)
    (result : core.result.Result (Std.Usize × Budget) Refusal) : Prop :=
  match result with
  | .Err refusal => refusal = .Budget .Work ∧ budget.remaining.val < input.length
  | .Ok pair => pair.1.val = input.countP selected ∧
      pair.2.remaining.val + input.length = budget.remaining.val

theorem count_pending (prefixes : Slice RowPrefix) (budget : Budget) :
    ∃ result, dense.count_pending prefixes budget = ok result ∧
      CountOutcome prefixes.val isPending budget result := by
  let fallback : RowPrefix := ⟨0#usize, true⟩
  let inv := fun state : Budget × Std.Usize × Std.Usize =>
    state.2.2.val ≤ prefixes.val.length ∧ state.2.1.val ≤ state.2.2.val ∧
      state.2.1.val + (prefixes.val.drop state.2.2.val).countP isPending = prefixes.val.countP isPending ∧
      state.1.remaining.val + state.2.2.val = budget.remaining.val
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun state => prefixes.val.length - state.2.2.val)
  · rintro ⟨current, count, index⟩ ⟨bounded, countBound, exactCount, exactWork⟩
    dsimp at bounded countBound exactCount exactWork ⊢
    rw [dense.count_pending_loop.body]
    by_cases more : index.val < prefixes.val.length
    · have inside : index < Slice.len prefixes := by simpa using more
      simp only [inside, ite_true]
      obtain ⟨spent, spentRun, spentOutcome⟩ := spend current
      rw [spentRun]
      simp only [bind_tc_ok]
      cases spent with
      | Err refusal =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, bind_tc_ok, spec_ok]
        exact ⟨spentOutcome.1, by omega⟩
      | Ok remaining =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
          slice_index prefixes index fallback more]
        have countFits : count.val < Usize.max := by have := Slice.length_ineq prefixes; scalar_tac
        obtain ⟨nextCount, countRun, countValue⟩ :=
          pending_increment (prefixes.val.getD index.val fallback) count countFits
        rw [countRun]
        simp only [bind_tc_ok]
        obtain ⟨nextIndex, nextRun, nextValue⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := index) (y := 1#usize) (by have := Slice.length_ineq prefixes; scalar_tac))
        have nextPosition : nextIndex.val = index.val + 1 := by simpa using nextValue
        rw [nextRun]
        simp only [bind_tc_ok, spec_ok]
        have countStep := count_step prefixes.val isPending fallback index.val more
        change (nextIndex.val ≤ prefixes.val.length ∧ nextCount.val ≤ nextIndex.val ∧
          nextCount.val + (prefixes.val.drop nextIndex.val).countP isPending = prefixes.val.countP isPending ∧
          remaining.remaining.val + nextIndex.val = budget.remaining.val) ∧
          prefixes.val.length - nextIndex.val < prefixes.val.length - index.val
        rw [nextPosition]
        refine ⟨⟨by omega, ?_, by omega, by omega⟩, by omega⟩
        split at countValue <;> omega
    · have outside : ¬index < Slice.len prefixes := by simpa using more
      have last : index.val = prefixes.val.length := by omega
      simp only [outside, ite_false, spec_ok, CountOutcome]
      simp only [last, List.drop_length, List.countP_nil, Nat.add_zero] at exactCount
      exact ⟨exactCount, last ▸ exactWork⟩
  · simp [inv]

theorem count_implications (nodes : Slice Node) (budget : Budget) :
    ∃ result, dense.count_implications nodes budget = ok result ∧
      CountOutcome nodes.val isImplication budget result := by
  let inv := fun state : Budget × Std.Usize × Std.Usize =>
    state.2.2.val ≤ nodes.val.length ∧ state.2.1.val ≤ state.2.2.val ∧
      state.2.1.val + (nodes.val.drop state.2.2.val).countP isImplication = nodes.val.countP isImplication ∧
      state.1.remaining.val + state.2.2.val = budget.remaining.val
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun state => nodes.val.length - state.2.2.val)
  · rintro ⟨current, count, index⟩ ⟨bounded, countBound, exactCount, exactWork⟩
    dsimp at bounded countBound exactCount exactWork ⊢
    rw [dense.count_implications_loop.body]
    by_cases more : index.val < nodes.val.length
    · have inside : index < Slice.len nodes := by simpa using more
      simp only [inside, ite_true]
      obtain ⟨spent, spentRun, spentOutcome⟩ := spend current
      rw [spentRun]
      simp only [bind_tc_ok]
      cases spent with
      | Err refusal =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, bind_tc_ok, spec_ok]
        exact ⟨spentOutcome.1, by omega⟩
      | Ok remaining =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
          slice_index nodes index .Bottom more]
        have countFits : count.val < Usize.max := by have := Slice.length_ineq nodes; scalar_tac
        obtain ⟨nextCount, countRun, countValue⟩ :=
          implication_increment (nodes.val.getD index.val .Bottom) count countFits
        obtain ⟨nextIndex, nextRun, nextValue⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := index) (y := 1#usize) (by have := Slice.length_ineq nodes; scalar_tac))
        have nextPosition : nextIndex.val = index.val + 1 := by simpa using nextValue
        rw [nextRun]
        have countStep := count_step nodes.val isImplication .Bottom index.val more
        have advanced : inv (remaining, nextCount, nextIndex) ∧
            nodes.val.length - nextIndex.val < nodes.val.length - index.val := by
          dsimp [inv]
          rw [nextPosition]
          refine ⟨⟨by omega, ?_, by omega, by omega⟩, by omega⟩
          split at countValue <;> omega
        cases nodeEq : nodes.val.getD index.val .Bottom <;>
          simp only [nodeEq] at countRun ⊢ <;>
          simp only [countRun, bind_tc_ok, spec_ok] <;> exact advanced
    · have outside : ¬index < Slice.len nodes := by simpa using more
      have last : index.val = nodes.val.length := by omega
      simp only [outside, ite_false, spec_ok, CountOutcome]
      simp only [last, List.drop_length, List.countP_nil, Nat.add_zero] at exactCount
      exact ⟨exactCount, last ▸ exactWork⟩
  · simp [inv]

theorem count_pending_accept_iff (prefixes : Slice RowPrefix) (budget : Budget) :
    (∃ pair, dense.count_pending prefixes budget = ok (.Ok pair)) ↔
      prefixes.val.length ≤ budget.remaining.val := by
  obtain ⟨result, run, outcome⟩ := count_pending prefixes budget
  rw [run]
  cases result with
  | Err refusal =>
    constructor
    · rintro ⟨_, impossible⟩; cases impossible
    · intro fits; exact False.elim ((not_le_of_gt outcome.2) fits)
  | Ok pair =>
    constructor
    · intro _; dsimp [CountOutcome] at outcome; omega
    · intro _; exact ⟨pair, rfl⟩

theorem count_implications_accept_iff (nodes : Slice Node) (budget : Budget) :
    (∃ pair, dense.count_implications nodes budget = ok (.Ok pair)) ↔
      nodes.val.length ≤ budget.remaining.val := by
  obtain ⟨result, run, outcome⟩ := count_implications nodes budget
  rw [run]
  cases result with
  | Err refusal =>
    constructor
    · rintro ⟨_, impossible⟩; cases impossible
    · intro fits; exact False.elim ((not_le_of_gt outcome.2) fits)
  | Ok pair =>
    constructor
    · intro _; dsimp [CountOutcome] at outcome; omega
    · intro _; exact ⟨pair, rfl⟩

end Intuit.Dense


/-- info: 'Intuit.Dense.count_step' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Dense.count_step

/-- info: 'Intuit.Dense.pending_increment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.pending_increment

/-- info: 'Intuit.Dense.implication_increment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.implication_increment

/-- info: 'Intuit.Dense.count_pending' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.count_pending

/-- info: 'Intuit.Dense.count_implications' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.count_implications

/-- info: 'Intuit.Dense.count_pending_accept_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.count_pending_accept_iff

/-- info: 'Intuit.Dense.count_implications_accept_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.count_implications_accept_iff
