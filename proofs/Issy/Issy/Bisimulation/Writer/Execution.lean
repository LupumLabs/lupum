import Issy.Bisimulation.Writer.Budget
import Issy.Bisimulation.Writer.Evaluation

/-! Rechecking a bound query, filling its scratch prefix, and selecting the root row. -/

namespace Issy.Bisimulation.Writer

open Aeneas Aeneas.Std Result WP or.error

/-- The first failing check determines the error before evaluation can write to scratch. -/
def evaluationBudget (q : or.query.Query) (scratch : Slice Bool) (limits : Limits) : Outcome Unit :=
  proceed (modelBudget q.model limits) fun _ =>
  proceed (allowance .Nodes q.formula.nodes.len limits.nodes) fun _ =>
  proceed (allowance .Cells q.cells limits.cells) fun _ =>
  proceed (allowance .Work q.work limits.work) fun _ =>
  if scratch.length < q.cells.val then .Err (.Scratch q.cells scratch.len) else .Ok ()

theorem evaluation_ok (q : or.query.Query) (scratch : Slice Bool) (limits : Limits) :
    evaluationBudget q scratch limits = .Ok () ↔
      modelBudget q.model limits = .Ok () ∧ q.formula.nodes.length ≤ limits.nodes.val ∧
      q.cells.val ≤ limits.cells.val ∧ q.work.val ≤ limits.work.val ∧
      q.cells.val ≤ scratch.length := by
  simp only [evaluationBudget, proceed_ok, allowance_ok, exists_const, Slice.len_val]
  split <;> simp_all
  intros
  exact ⟨fun ⟨(), h⟩ => h, fun h => ⟨(), h⟩⟩

/-- Both public evaluation calls share the same refusal or the same completed table.
The selected bit and all bits in the returned row interpret the final node. -/
def Executes (q : or.query.Query) (scratch : Slice Bool) (limits : Limits)
    (P : ℕ → ℕ → Prop) : Prop :=
  match evaluationBudget q scratch limits with
  | .Err e =>
    q.evaluate_all scratch limits = ok (.Err e, scratch) ∧
    q.evaluate scratch limits = ok (.Err e, scratch)
  | .Ok _ =>
    ∃ (row out : Slice Bool) (b : Bool),
      q.evaluate_all scratch limits = ok (.Ok row, out) ∧
      q.evaluate scratch limits = ok (.Ok b, out) ∧
      row.length = q.model.frame.worlds.val ∧ out.length = scratch.length ∧
      row.val[q.world.val]? = some b ∧
      (b = true ↔ P (q.formula.nodes.length - 1) q.world.val) ∧
      (∀ x, x < q.model.frame.worlds.val → ∃ v : Bool,
        row.val[x]? = some v ∧ (v = true ↔ P (q.formula.nodes.length - 1) x)) ∧
      (∀ i, i < q.formula.nodes.length → ∀ x, x < q.model.frame.worlds.val → ∃ v : Bool,
        out.val[i * q.model.frame.worlds.val + x]? = some v ∧ (v = true ↔ P i x)) ∧
      (∀ k, q.cells.val ≤ k → out.val[k]? = scratch.val[k]?)

private def runTable (q : or.query.Query) (scratch : Slice Bool) :
    Result (Outcome (Slice Bool) × Slice Bool) := do
  let borrowed ← core.slice.index.SliceIndexRangeToUsizeSlice.index_mut ⟨q.cells⟩ scratch
  let result ← or.query.evaluate_nodes q.model.frame q.model.atoms q.model.values
    q.formula.nodes borrowed.1
  let row ← core.slice.index.SliceIndexRangeFromUsizeSlice.index ⟨result.1⟩ result.2
  ok (.Ok row, borrowed.2 result.2)

private theorem evaluate_all_eq (q : or.query.Query) (scratch : Slice Bool) (limits : Limits) :
    q.evaluate_all scratch limits =
      match evaluationBudget q scratch limits with
      | .Err e => ok (.Err e, scratch)
      | .Ok _ => runTable q scratch := by
  simp only [or.query.Query.evaluate_all, model_spec, allowance_spec, evaluationBudget,
    or.formula.Formula.impl.nodes, bind_tc_ok, UScalar.lt_equiv, Slice.len_val]
  cases modelBudget q.model limits <;> try rfl
  cases allowance .Nodes q.formula.nodes.len limits.nodes <;> try rfl
  cases allowance .Cells q.cells limits.cells <;> try rfl
  cases allowance .Work q.work limits.work <;> try rfl
  by_cases room : scratch.length < q.cells.val <;> simp only [room, ↓reduceIte] <;> rfl

/-- Successful packed queries compute every cell and preserve unused scratch.
Rechecking may use tighter limits than the original binding. -/
theorem execute_packed (sys : Slice Native.Rel) (worlds edges atoms : Std.Usize)
    (values : Slice Bool) (w : Buffer) (world cells work : Std.Usize)
    (scratch : Slice Bool) (limits : Limits)
    (built : Constructed sys worlds) (inside : world.val < worlds.val)
    (size : worlds.val * atoms.val = values.length) (nonempty : 0 < w.length)
    (valid : ∀ i (hi : i < w.length), Bound sys.length atoms.val i w.val[i])
    (eq : cells.val = w.length * worlds.val) :
    Executes ⟨⟨packed sys worlds edges, atoms, values⟩, ⟨w⟩, world, cells, work⟩ scratch limits
      (holds (Native.machine sys.val) (valuation atoms values) w) := by
  let q : or.query.Query := ⟨⟨packed sys worlds edges, atoms, values⟩, ⟨w⟩, world, cells, work⟩
  let P := holds (Native.machine sys.val) (valuation atoms values) w
  change Executes q scratch limits P
  have call := evaluate_all_eq q scratch limits
  unfold Executes
  cases budget : evaluationBudget q scratch limits with
  | Err e =>
    rw [budget] at call
    exact ⟨call, by rw [or.query.Query.evaluate, call]; rfl⟩
  | Ok u =>
    rw [budget] at call
    have room : cells.val ≤ scratch.length :=
      ((evaluation_ok q scratch limits).mp budget).2.2.2.2
    obtain ⟨⟨table, back⟩, splitAt, _, len, restore⟩ := spec_imp_exists
      (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec ⟨cells⟩ scratch room)
    change table.length = cells.val at len
    obtain ⟨root, filled, run, offset, full, truth, _⟩ :=
      evaluate_packed sys worlds edges atoms values w table built (by omega) size nonempty valid
        (by rw [len, eq])
    have span : root.val + worlds.val = filled.length := by
      rw [full, len, eq, offset, ← Nat.succ_mul, show (w.length - 1).succ = w.length by omega]
    obtain ⟨row, select, rowEq, rowLen⟩ := spec_imp_exists
      (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨root⟩ filled (by
        change root.val ≤ filled.length
        omega))
    change row.val = filled.val.drop root.val at rowEq
    change row.length = filled.length - root.val at rowLen
    have width : row.length = worlds.val := by omega
    have rowTruth (x : ℕ) (hx : x < worlds.val) : ∃ v : Bool,
        row.val[x]? = some v ∧ (v = true ↔ P (w.length - 1) x) := by
      rw [rowEq, List.getElem?_drop, offset]
      exact truth _ (by omega) x hx
    have success : q.evaluate_all scratch limits = ok (.Ok row, back filled) := by
      rw [call]
      change runTable q scratch = _
      simp only [runTable, q, splitAt, bind_tc_ok, run, select]
    obtain ⟨b, atWorld, correct⟩ := rowTruth world.val inside
    obtain ⟨index, value⟩ := List.getElem?_eq_some_iff.mp atWorld
    obtain ⟨_, get, rfl⟩ := spec_imp_exists (Slice.index_usize_spec row world index)
    rw [value] at get
    have fit : filled.val.length ≤ scratch.val.length := (full.trans len).le.trans room
    have restored : (back filled).val = filled.val ++ scratch.val.drop filled.val.length := by
      rw [restore]
      simp [List.setSlice!, min_eq_left fit]
    refine ⟨row, back filled, b, success, ?_, width, ?_, atWorld, correct, rowTruth, ?_, ?_⟩
    · rw [or.query.Query.evaluate, success]
      change (do
        let bit ← Slice.index_usize row world
        ok ((.Ok bit : Outcome Bool), back filled)) = _
      rw [get, bind_tc_ok]
    · simp only [Slice.length, restore, List.length_setSlice!]
    · intro i hi x hx
      obtain ⟨bit, read, result⟩ := truth i hi x hx
      obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp read
      refine ⟨bit, ?_, result⟩
      change (back filled).val[i * worlds.val + x]? = some bit
      rw [restored, List.getElem?_append_left lt]
      exact read
    · intro k hk
      have after : filled.val.length ≤ k := (full.trans len).le.trans hk
      rw [restored, List.getElem?_append_right after, List.getElem?_drop, Nat.add_sub_of_le after]

end Issy.Bisimulation.Writer

/-- info: 'Issy.Bisimulation.Writer.evaluation_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Writer.evaluation_ok

/-- info: 'Issy.Bisimulation.Writer.execute_packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Writer.execute_packed
