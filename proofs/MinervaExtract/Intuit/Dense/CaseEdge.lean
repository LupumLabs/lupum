import Intuit.Dense.ExclusionBasis

/-! Immediate-edge evidence scans the exact recorded row, including disabled and duplicate slots. -/

namespace Intuit.Dense.Cases

open Aeneas Aeneas.Std Result ControlFlow WP intuit

theorem selected_row (R : rows.Rows) (valid : Intuit.Rows.Valid R) (world : Std.Usize)
    (inside : world.val < R.prefixes.val.length) :
    ∃ selected, rows.Rows.row R world = ok (some selected) ∧
      selected.val = R.entries.val.slice (Intuit.Rows.boundary R world.val).val
        (Intuit.Rows.header R world.val).«end».val ∧
      selected.val.length = Intuit.Rows.length R world.val := by
  have bounds := valid.1 world.val inside
  let range : core.ops.range.Range Std.Usize :=
    ⟨Intuit.Rows.boundary R world.val, (Intuit.Rows.header R world.val).«end»⟩
  obtain ⟨selected, sliced, content, length⟩ := spec_imp_exists
    (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec range R.entries bounds.1 bounds.2)
  refine ⟨selected, ?_, content, length⟩
  have fits : ¬world ≥ Slice.len R.prefixes := Nat.not_le_of_gt inside
  simp only [rows.Rows.row, fits, ite_false]
  rw [Intuit.Rows.start R world (by omega)]
  simp only [bind_tc_ok]
  rw [slice_index R.prefixes world ⟨0#usize, false⟩ inside]
  simp only [Slice.index_SliceIndexRangeUsizeSliceInst, bind_tc_ok]
  change (do let value ← core.slice.index.SliceIndexRangeUsizeSlice.index range R.entries; ok (some value)) = _
  rw [sliced]
  rfl

theorem selected_membership (R : rows.Rows) (valid : Intuit.Rows.Valid R)
    (world target : Std.Usize) (inside : world.val < R.prefixes.val.length)
    (targetInside : target.val < R.prefixes.val.length) (selected : Slice (Option Std.Usize))
    (content : selected.val = R.entries.val.slice (Intuit.Rows.boundary R world.val).val
      (Intuit.Rows.header R world.val).«end».val)
    (length : selected.val.length = Intuit.Rows.length R world.val) :
    (∃ i < selected.val.length, selected.val.getD i none = some target) ↔
      some ⟨target.val, targetInside⟩ ∈ (Intuit.Rows.semantic R valid ⟨world.val, inside⟩).slots := by
  obtain ⟨ordered, within⟩ := valid.1 world.val inside
  have numericLength : selected.val.length = (Intuit.Rows.header R world.val).«end».val -
      (Intuit.Rows.boundary R world.val).val := length
  have cell : ∀ i, i < selected.val.length → selected.val.getD i none =
      R.entries.val.getD ((Intuit.Rows.boundary R world.val).val + i) none := by
    intro i before
    rw [content]
    exact congrArg (fun value : Option (Option Std.Usize) => value.getD none)
      (List.getElem?_slice (Intuit.Rows.boundary R world.val).val
        (Intuit.Rows.header R world.val).«end».val i R.entries.val ⟨within, by omega⟩)
  rw [Intuit.Rows.semantic_mem_iff]
  change (∃ i < selected.val.length, selected.val.getD i none = some target) ↔
    ∃ (i : ℕ) (raw : Std.Usize), (Intuit.Rows.boundary R world.val).val ≤ i ∧
      i < (Intuit.Rows.header R world.val).«end».val ∧ R.entries.val.getD i none = some raw ∧
      raw.val = target.val
  constructor
  · rintro ⟨i, before, hit⟩
    rw [cell i before] at hit
    refine ⟨(Intuit.Rows.boundary R world.val).val + i, target, by omega, ?_, hit, rfl⟩
    omega
  · rintro ⟨i, raw, lower, upper, hit, position⟩
    have same : raw = target := UScalar.eq_of_val_eq position
    subst raw
    have before : i - (Intuit.Rows.boundary R world.val).val < selected.val.length := by
      omega
    refine ⟨i - (Intuit.Rows.boundary R world.val).val, before, ?_⟩
    rw [cell _ before]
    simpa only [Nat.add_sub_of_le lower] using hit

def Absent (slots : Slice (Option Std.Usize)) (target : Std.Usize) (stop : ℕ) : Prop :=
  ∀ i, i < stop → slots.val.getD i none ≠ some target

def EdgeOutcome (slots : Slice (Option Std.Usize)) (target : Std.Usize) (work : ℕ) :
    core.result.Result (Bool × error.Budget) error.Refusal → Prop
  | .Err refusal => refusal = workRefusal ∧ work < slots.val.length ∧ Absent slots target work
  | .Ok (false, rest) => rest.remaining.val + slots.val.length = work ∧ Absent slots target slots.val.length
  | .Ok (true, rest) => ∃ i < slots.val.length, Absent slots target i ∧
      slots.val.getD i none = some target ∧ rest.remaining.val + (i + 1) = work

theorem edge_loop_run (slots : Slice (Option Std.Usize)) (target : Std.Usize) (initial : error.Budget) :
    ∃ result, dense.universal.edge_loop target initial slots 0#usize = ok result ∧
      EdgeOutcome slots target initial.remaining.val result := by
  unfold dense.universal.edge_loop
  let inv := fun state : error.Budget × Std.Usize =>
    state.2.val ≤ slots.val.length ∧ state.1.remaining.val + state.2.val = initial.remaining.val ∧
      Absent slots target state.2.val
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun state => slots.val.length - state.2.val)
  · rintro ⟨budget, position⟩ ⟨bound, spent, absent⟩
    dsimp at bound spent absent ⊢
    rw [dense.universal.edge_loop.body]
    by_cases inside : position < Slice.len slots
    · have before : position.val < slots.val.length := inside
      simp only [if_pos inside]
      obtain ⟨result, charged, cost⟩ := spend budget
      rw [charged]
      simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
      cases result with
      | Err refusal =>
        simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, bind_tc_ok, spec_ok, EdgeOutcome]
        have finished : initial.remaining.val = position.val := by omega
        exact ⟨cost.1, by omega, finished ▸ absent⟩
      | Ok rest =>
        rw [slice_index slots position none before]
        simp only [bind_tc_ok]
        have advance (notHit : slots.val.getD position.val none ≠ some target) :
            (do
              let next ← position + 1#usize
              ok (cont (rest, next) : ControlFlow (error.Budget × Std.Usize)
                (core.result.Result (Bool × error.Budget) error.Refusal))) ⦃ r => match r with
                  | done result => EdgeOutcome slots target initial.remaining.val result
                  | cont next => inv next ∧ slots.val.length - next.2.val < slots.val.length - position.val ⦄ := by
          obtain ⟨next, advanced, nextSpec⟩ := spec_imp_exists
            (Std.Usize.add_spec (x := position) (y := 1#usize) (by have := Slice.length_ineq slots; scalar_tac))
          have nextPosition : next.val = position.val + 1 := by simpa using nextSpec
          rw [advanced]
          simp only [bind_tc_ok, spec_ok]
          dsimp only [inv, Prod.fst, Prod.snd]
          refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
          intro i beforeNext
          by_cases earlier : i < position.val
          · exact absent i earlier
          · have same : i = position.val := by omega
            simpa only [same] using notHit
        cases entry : slots.val.getD position.val none with
        | none =>
          simp only [bind_tc_ok, Bool.false_eq_true, ite_false]
          apply spec_mono' (advance (by intro bad; have impossible : (none : Option Std.Usize) = some target := entry.symm.trans bad; cases impossible))
          intro result outcome
          cases result <;> exact outcome
        | some value =>
          by_cases same : value = target
          · simp only [same, ite_true, bind_tc_ok, spec_ok, EdgeOutcome]
            exact ⟨position.val, before, absent, entry.trans (congrArg some same), by omega⟩
          · simp only [same, ite_false, bind_tc_ok, Bool.false_eq_true]
            apply spec_mono' (advance (fun bad => same (Option.some.inj (entry.symm.trans bad))))
            intro result outcome
            cases result <;> exact outcome
    · have finished : position.val = slots.val.length := by
        change ¬position.val < slots.val.length at inside
        omega
      simp only [if_neg inside, spec_ok, EdgeOutcome]
      exact ⟨by omega, finished ▸ absent⟩
  · exact ⟨by simp, by simp, fun _ impossible => by cases impossible⟩

theorem edge_run (R : rows.Rows) (valid : Intuit.Rows.Valid R) (world target : Std.Usize)
    (inside : world.val < R.prefixes.val.length) (targetInside : target.val < R.prefixes.val.length)
    (initial : error.Budget) :
    ∃ result, dense.universal.edge R world target initial = ok result ∧
      match result with
      | .Err refusal => refusal = workRefusal ∧ initial.remaining.val < Intuit.Rows.length R world.val
      | .Ok (flag, rest) => Exclusions.Spent initial rest (Intuit.Rows.length R world.val) ∧
          (flag = true ↔ some ⟨target.val, targetInside⟩ ∈
            (Intuit.Rows.semantic R valid ⟨world.val, inside⟩).slots) := by
  obtain ⟨selected, selectedRun, content, length⟩ := selected_row R valid world inside
  obtain ⟨result, scanned, outcome⟩ := edge_loop_run selected target initial
  refine ⟨result, by simp only [dense.universal.edge, selectedRun, bind_tc_ok, scanned], ?_⟩
  have meaning := selected_membership R valid world target inside targetInside selected content length
  cases result with
  | Err refusal => exact ⟨outcome.1, by simpa only [length] using outcome.2.1⟩
  | Ok pair =>
    rcases pair with ⟨flag, rest⟩
    cases flag with
    | false =>
      obtain ⟨cost, absent⟩ := outcome
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      simp only [Bool.false_eq_true, false_iff]
      intro present
      obtain ⟨i, before, hit⟩ := meaning.mpr present
      exact absent i before hit
    | true =>
      obtain ⟨i, before, _, hit, cost⟩ := outcome
      exact ⟨⟨by omega, by omega⟩, iff_of_true rfl (meaning.mp ⟨i, before, hit⟩)⟩

end Intuit.Dense.Cases

/-- info: 'Intuit.Dense.Cases.selected_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Cases.selected_row

/-- info: 'Intuit.Dense.Cases.selected_membership' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Cases.selected_membership

/-- info: 'Intuit.Dense.Cases.edge_loop_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Cases.edge_loop_run

/-- info: 'Intuit.Dense.Cases.edge_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Cases.edge_run
