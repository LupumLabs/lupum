import EvidenceQuery.Funs
import MinervaOrder.FinitePresentation

namespace EvidenceQuery

open Aeneas Aeneas.Std Result ControlFlow WP evidence_query

def origin : Seed → Origin
  | .Left => .Left
  | .Right => .Right

def originCode : Origin → Bool
  | .Left => false
  | .Right => true

def BoundRow (p : Predecessor) : Prop := p.origin = origin p.seed

theorem origin_eq (seed : Seed) : Seed.origin seed = ok (origin seed) := by
  cases seed <;> rfl

theorem origin_ne (a b : Origin) :
    core.cmp.PartialEq.ne.trait_default Origin.Insts.CoreCmpPartialEqOrigin a b =
      ok (decide (originCode a ≠ originCode b)) := by
  cases a <;> cases b <;> simp [core.cmp.PartialEq.ne.trait_default,
    core.cmp.PartialEq.ne.default, Origin.Insts.CoreCmpPartialEqOrigin.eq,
    Origin.read_discriminant, originCode]

private theorem bound_row (p : Predecessor) :
    originCode p.origin = originCode (origin p.seed) ↔ BoundRow p := by
  rcases p with ⟨a, s⟩
  cases a <;> cases s <;> simp [BoundRow, origin, originCode]

def Covered (rows : List Predecessor) (left right : Bool) : Prop :=
  (∀ p ∈ rows, BoundRow p) ∧
  (left = true ∨ ∃ p ∈ rows, p.seed = .Left) ∧
  (right = true ∨ ∃ p ∈ rows, p.seed = .Right)

private theorem slice_index {α : Type} (s : Slice α) (i : Std.Usize) (h : i.val < s.val.length) :
    Slice.index_usize s i = ok s.val[i.val] := by
  obtain ⟨_, hr, rfl⟩ := spec_imp_exists (Slice.index_usize_spec s i h)
  exact hr

theorem check_rows_loop_total (rows : Slice Predecessor) (left right : Bool) (row : Std.Usize)
    (bound : row.val ≤ rows.val.length) :
    ∃ result, check_rows_loop rows left right row = ok result ∧
      (result = .Ok () ↔ Covered (rows.val.drop row.val) left right) := by
  by_cases inside : row.val < rows.val.length
  · have hlt : row < Slice.len rows := inside
    have head := List.drop_eq_getElem_cons inside
    by_cases same : originCode (rows.val[row.val]'inside).origin = originCode (origin (rows.val[row.val]'inside).seed)
    · have hp := (bound_row (rows.val[row.val]'inside)).mp same
      obtain ⟨next, add, next_val⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := row) (y := 1#usize) (by have := rows.length_ineq; scalar_tac))
      have next_eq : next.val = row.val + 1 := by simpa using next_val
      cases seed : (rows.val[row.val]'inside).seed with
      | Left =>
        obtain ⟨result, run, accepted⟩ := check_rows_loop_total rows true right next (by omega)
        refine ⟨result, ?_, ?_⟩
        · rw [check_rows_loop, loop]
          have body : check_rows_loop.body rows left right row = ok (.cont (true, right, next)) := by
            simp only [check_rows_loop.body, hlt, if_pos, slice_index rows row inside,
              origin_eq, origin_ne, bind_tc_ok]
            simp only [same, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
              if_false, seed, add, bind_tc_ok]
            rfl
          simpa only [body, check_rows_loop] using run
        · rw [accepted, next_eq, head]
          simp only [Covered, List.forall_mem_cons, List.exists_mem_cons_iff, hp, seed,
            reduceCtorEq, true_and, or_true, false_or, true_or]
      | Right =>
        obtain ⟨result, run, accepted⟩ := check_rows_loop_total rows left true next (by omega)
        refine ⟨result, ?_, ?_⟩
        · rw [check_rows_loop, loop]
          have body : check_rows_loop.body rows left right row = ok (.cont (left, true, next)) := by
            simp only [check_rows_loop.body, hlt, if_pos, slice_index rows row inside,
              origin_eq, origin_ne, bind_tc_ok]
            simp only [same, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
              if_false, seed, add, bind_tc_ok]
            rfl
          simpa only [body, check_rows_loop] using run
        · rw [accepted, next_eq, head]
          simp only [Covered, List.forall_mem_cons, List.exists_mem_cons_iff, hp, seed,
            reduceCtorEq, true_and, and_true, or_true, false_or, true_or]
    · refine ⟨.Err (.WrongOrigin row), ?_, ?_⟩
      · rw [check_rows_loop, loop]
        have body : check_rows_loop.body rows left right row = ok (.done (.Err (.WrongOrigin row))) := by
          simp only [check_rows_loop.body, hlt, if_pos, slice_index rows row inside,
            origin_eq, origin_ne, bind_tc_ok]
          simp only [same, ne_eq, not_false_eq_true, decide_true, if_true]
        simp only [body]
      · have hp : ¬BoundRow (rows.val[row.val]'inside) := by rwa [← bound_row]
        rw [head]
        simp only [Covered, List.forall_mem_cons, hp, false_and, reduceCtorEq]
  · have hlt : ¬row < Slice.len rows := inside
    have finished : rows.val.drop row.val = [] := List.drop_eq_nil_iff.mpr (by omega)
    refine ⟨if left then if right then .Ok () else .Err (.MissingSeed .Right)
      else .Err (.MissingSeed .Left), ?_, ?_⟩
    · rw [check_rows_loop, loop]
      cases left <;> cases right <;> simp [check_rows_loop.body, hlt]
    · cases left <;> cases right <;> simp [finished, Covered]

termination_by rows.val.length - row.val

def Admitted (rows : Slice Predecessor) (rowBudget : Std.Usize) : Prop :=
  rows.val.length ≤ rowBudget.val ∧ Covered rows.val false false

theorem admit_total (rows : Slice Predecessor) (rowBudget : Std.Usize) :
    ∃ result, Presentation.admit rows rowBudget = ok result ∧
      (result = .Ok ⟨rows⟩ ↔ Admitted rows rowBudget) := by
  simp only [Presentation.admit, check_rows]
  by_cases over : Slice.len rows > rowBudget
  · refine ⟨.Err .RowBudget, ?_, ?_⟩
    · simp [over, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    · have overNat : rowBudget.val < rows.val.length := over
      constructor
      · intro h; cases h
      · intro h; have := h.1; omega
  · obtain ⟨r, run, accepted⟩ := check_rows_loop_total rows false false 0#usize (by simp)
    change r = .Ok () ↔ Covered rows.val false false at accepted
    rw [if_neg over, run]
    cases r with
    | Err e =>
      refine ⟨.Err e, ?_, ?_⟩
      · simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
      · constructor
        · intro h; cases h
        · intro h; have := accepted.mpr h.2; cases this
    | Ok u =>
      cases u
      refine ⟨.Ok ⟨rows⟩, by simp [core.result.Result.Insts.CoreOpsTry.branch], ?_⟩
      simp only [true_iff]
      exact ⟨le_of_not_gt over, accepted.mp rfl⟩

theorem admitted_of_returned (rows : Slice Predecessor) (rowBudget : Std.Usize)
    (accepted : Presentation.admit rows rowBudget = ok (.Ok ⟨rows⟩)) : Admitted rows rowBudget := by
  obtain ⟨result, returned, iff⟩ := admit_total rows rowBudget
  have same := Result.ok.inj (returned.symm.trans accepted)
  exact iff.mp same

def presentation (rows : Slice Predecessor) (covered : Covered rows.val false false) :
    MinervaOrder.FinitePresentation {p // p ∈ rows.val} Seed where
  occurrences := rows.val.attach
  decode p := p.val.seed
  cover seed := by
    have h : ∃ p ∈ rows.val, p.seed = seed := by
      cases seed
      · simpa using covered.2.1
      · simpa using covered.2.2
    obtain ⟨p, hp, hs⟩ := h
    exact ⟨⟨p, hp⟩, List.mem_attach _ _, hs⟩

theorem presentation_bound (rows : Slice Predecessor) (covered : Covered rows.val false false)
    (code : {p // p ∈ rows.val}) : code.val.origin = origin ((presentation rows covered).decode code) :=
  covered.1 code.val code.property

end EvidenceQuery

/-- info: 'EvidenceQuery.origin' does not depend on any axioms -/
#guard_msgs in
#print axioms EvidenceQuery.origin

/-- info: 'EvidenceQuery.originCode' does not depend on any axioms -/
#guard_msgs in
#print axioms EvidenceQuery.originCode

/-- info: 'EvidenceQuery.BoundRow' does not depend on any axioms -/
#guard_msgs in
#print axioms EvidenceQuery.BoundRow

/-- info: 'EvidenceQuery.origin_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms EvidenceQuery.origin_eq

/-- info: 'EvidenceQuery.origin_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.origin_ne

/-- info: 'EvidenceQuery.Covered' does not depend on any axioms -/
#guard_msgs in
#print axioms EvidenceQuery.Covered

/-- info: 'EvidenceQuery.check_rows_loop_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.check_rows_loop_total

/-- info: 'EvidenceQuery.Admitted' depends on axioms: [propext] -/
#guard_msgs in
#print axioms EvidenceQuery.Admitted

/-- info: 'EvidenceQuery.admit_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.admit_total

/-- info: 'EvidenceQuery.admitted_of_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.admitted_of_returned

/-- info: 'EvidenceQuery.presentation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.presentation

/-- info: 'EvidenceQuery.presentation_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.presentation_bound
