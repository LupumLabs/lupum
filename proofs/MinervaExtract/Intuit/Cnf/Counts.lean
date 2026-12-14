import Intuit.Formula

/-! The generated sizing scan counts every gate and the final root assertion. -/

namespace Intuit.Cnf

open Aeneas Aeneas.Std Result ControlFlow WP intuit

def nodeSize : formula.Node → ℕ × ℕ
  | .Atom _ => (2, 4)
  | .Bottom | .Top => (1, 1)
  | .And _ _ | .Or _ _ | .Imp _ _ => (3, 7)

def total (nodes : List formula.Node) (select : ℕ × ℕ → ℕ) : ℕ :=
  (nodes.map (fun node => select (nodeSize node))).sum

theorem total_step (nodes : Slice formula.Node) (select : ℕ × ℕ → ℕ) (i : ℕ)
    (inside : i < nodes.val.length) :
    total (nodes.val.drop i) select = select (nodeSize (nodes.val.getD i .Bottom)) +
      total (nodes.val.drop (i + 1)) select := by
  rw [List.drop_eq_getElem_cons inside]
  simp only [total, List.map_cons, List.sum_cons]
  congr 1
  simp [List.getD, inside]

theorem size (node : formula.Node) :
    ∃ sized, cnf.size node = ok sized ∧
      sized.clauses.val = (nodeSize node).1 ∧ sized.literals.val = (nodeSize node).2 := by
  cases node <;> exact ⟨_, rfl, rfl, rfl⟩

theorem add (left right : Std.Usize) :
    ∃ r, cnf.add left right = ok r ∧
      match r with
      | .Err _ => Usize.max < left.val + right.val
      | .Ok sum => sum.val = left.val + right.val := by
  have checked := Std.Usize.checked_add_bv_spec left right
  rw [cnf.add]
  cases result : Std.Usize.checked_add left right with
  | none =>
    simp only [result] at checked
    simp only [lift, bind_tc_ok]
    exact ⟨_, rfl, by scalar_tac⟩
  | some sum =>
    simp only [result] at checked
    simp only [lift, bind_tc_ok]
    exact ⟨_, rfl, checked.2.1⟩

def Counted (nodes : Slice formula.Node)
    (result : core.result.Result cnf.Size error.Refusal) : Prop :=
  match result with
  | .Err _ => Usize.max < 1 + total nodes.val Prod.fst ∨ Usize.max < 1 + total nodes.val Prod.snd
  | .Ok pair => pair.clauses.val = 1 + total nodes.val Prod.fst ∧ pair.literals.val = 1 + total nodes.val Prod.snd

theorem counts (nodes : Slice formula.Node) :
    ∃ result, cnf.counts nodes = ok result ∧ Counted nodes result := by
  let inv := fun state : Std.Usize × Std.Usize × Std.Usize =>
    state.2.2.val ≤ nodes.val.length ∧
      state.1.val + total (nodes.val.drop state.2.2.val) Prod.fst = 1 + total nodes.val Prod.fst ∧
      state.2.1.val + total (nodes.val.drop state.2.2.val) Prod.snd = 1 + total nodes.val Prod.snd
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun state => nodes.val.length - state.2.2.val)
  · rintro ⟨clauses, literals, position⟩ ⟨bounded, clauseTotal, literalTotal⟩
    dsimp at bounded clauseTotal literalTotal ⊢
    rw [cnf.counts_loop.body]
    by_cases more : position.val < nodes.val.length
    · have inside : position < Slice.len nodes := by simpa using more
      simp only [inside, ite_true, slice_index nodes position .Bottom more, bind_tc_ok]
      obtain ⟨sized, sizeRun, clauseSize, literalSize⟩ :=
        size (nodes.val.getD position.val .Bottom)
      rw [sizeRun]
      simp only [bind_tc_ok]
      have clauseStep := total_step nodes Prod.fst position.val more
      have literalStep := total_step nodes Prod.snd position.val more
      obtain ⟨clauseResult, clauseRun, clauseOutcome⟩ := add clauses sized.clauses
      simp only [clauseRun, bind_tc_ok]
      cases clauseResult with
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, bind_tc_ok, spec_ok]
        exact Or.inl (by omega)
      | Ok nextClauses =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
        obtain ⟨literalResult, literalRun, literalOutcome⟩ := add literals sized.literals
        rw [literalRun]
        simp only [bind_tc_ok]
        cases literalResult with
        | Err e =>
          simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            core.convert.FromSame.from, bind_tc_ok, spec_ok]
          exact Or.inr (by omega)
        | Ok nextLiterals =>
          obtain ⟨next, nextRun, nextValue⟩ := spec_imp_exists
            (Std.Usize.add_spec (x := position) (y := 1#usize) (by have := Slice.length_ineq nodes; scalar_tac))
          have nextIndex : next.val = position.val + 1 := by simpa using nextValue
          rw [nextRun]
          simp only [bind_tc_ok, spec_ok]
          change (next.val ≤ nodes.val.length ∧
            nextClauses.val + total (nodes.val.drop next.val) Prod.fst = 1 + total nodes.val Prod.fst ∧
            nextLiterals.val + total (nodes.val.drop next.val) Prod.snd = 1 + total nodes.val Prod.snd) ∧
            nodes.val.length - next.val < nodes.val.length - position.val
          rw [nextIndex]
          exact ⟨⟨by omega, by omega, by omega⟩, by omega⟩
    · have outside : ¬position < Slice.len nodes := by simpa using more
      have last : position.val = nodes.val.length := by omega
      simp only [outside, ite_false, spec_ok]
      simp only [last, List.drop_length, total, List.map_nil, List.sum_nil, Nat.add_zero] at clauseTotal literalTotal
      exact ⟨clauseTotal, literalTotal⟩
  · simp [inv]

theorem counts_accept_iff (nodes : Slice formula.Node) :
    (∃ pair, cnf.counts nodes = ok (.Ok pair)) ↔
      1 + total nodes.val Prod.fst ≤ Usize.max ∧ 1 + total nodes.val Prod.snd ≤ Usize.max := by
  obtain ⟨result, run, outcome⟩ := counts nodes
  rw [run]
  cases result with
  | Err e =>
    constructor
    · rintro ⟨_, h⟩; cases h
    · intro bounded
      rcases outcome with overflow | overflow <;> omega
  | Ok pair =>
    constructor
    · intro _
      have hc := pair.clauses.hBounds
      have hl := pair.literals.hBounds
      dsimp [Counted] at outcome
      scalar_tac
    · intro _; exact ⟨pair, rfl⟩

end Intuit.Cnf

/-- info: 'Intuit.Cnf.total_step' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Cnf.total_step

/-- info: 'Intuit.Cnf.size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Cnf.size

/-- info: 'Intuit.Cnf.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Cnf.add

/-- info: 'Intuit.Cnf.counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Cnf.counts

/-- info: 'Intuit.Cnf.counts_accept_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Cnf.counts_accept_iff
