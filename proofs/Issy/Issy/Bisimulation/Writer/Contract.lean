import Issy.Bisimulation.Writer.Binding
import Issy.Bisimulation.Writer.Execution

/-! Composition of query binding with both public evaluation calls. -/

namespace Issy.Bisimulation.Writer

open Aeneas Aeneas.Std Result or.error

/-- The operand invariant supplied by formula construction, before model binding. -/
def Earlier (i : ℕ) : Node → Prop
  | .Not j | .Diamond _ j | .Box _ j => j.val < i
  | .And j k => j.val < i ∧ k.val < i
  | _ => True

theorem bound_iff (labels atoms i : ℕ) (node : Node) :
    Bound labels atoms i node ↔ Earlier i node ∧ Supported labels atoms node := by
  cases node <;> simp [Bound, Earlier, Supported, and_comm]

/-- Binding supplies the missing label, atom and world bounds. Evaluation may
use a fresh budget and any scratch contents or length. -/
theorem query_execution {sys : Slice Native.Rel} {worlds : Std.Usize}
    (built : Constructed sys worlds) (edges atoms : Std.Usize) (values : Slice Bool)
    (w : Buffer) (world : Std.Usize) (bindLimits : Limits) (q : or.query.Query)
    (size : worlds.val * atoms.val = values.length) (nonempty : 0 < w.length)
    (prior : ∀ i (hi : i < w.length), Earlier i w.val[i])
    (bound : or.query.Model.query (packedModel sys worlds edges atoms values) ⟨w⟩ world
      bindLimits = ok (.Ok q)) (scratch : Slice Bool) (limits : Limits) :
    Executes q scratch limits (holds (Native.machine sys.val) (valuation atoms values) w) := by
  obtain ⟨⟨_, inside, _, _, names, _⟩, model, formula, selected, cells, _⟩ :=
    (query_ok built _ _ _ _ _ _ _).mp bound
  have valid (i : ℕ) (hi : i < w.length) : Bound sys.length atoms.val i w.val[i] :=
    (bound_iff _ _ _ _).mpr ⟨prior _ hi, names _ (List.getElem_mem hi)⟩
  have shape : q = ⟨packedModel sys worlds edges atoms values, ⟨w⟩, world, q.cells, q.work⟩ :=
    by rw [← model, ← formula, ← selected]
  rw [shape]
  exact execute_packed sys worlds edges atoms values w world q.cells q.work scratch limits
    built inside size nonempty valid cells

/-- Rechecking a bound query succeeds exactly when rebinding under the new
limits would succeed and the scratch prefix fits. Error payloads can differ:
rebinding stops at the first excessive prefix, rechecking uses the final charge. -/
theorem recheck_iff {sys : Slice Native.Rel} {worlds : Std.Usize}
    (built : Constructed sys worlds) (edges atoms : Std.Usize) (values : Slice Bool)
    (w : Buffer) (world : Std.Usize) (original : Limits) (q : or.query.Query)
    (bound : or.query.Model.query (packedModel sys worlds edges atoms values) ⟨w⟩ world
      original = ok (.Ok q)) (scratch : Slice Bool) (limits : Limits) :
    evaluationBudget q scratch limits = .Ok () ↔
      or.query.Model.query (packedModel sys worlds edges atoms values) ⟨w⟩ world limits =
        ok (.Ok q) ∧ w.length * worlds.val ≤ scratch.length := by
  obtain ⟨⟨_, inside, _, _, names, _⟩, cached⟩ := (query_ok built _ _ _ _ _ _ _).mp bound
  rw [evaluation_ok, query_ok built, and_iff_left cached, Admitted, cached.1,
    cached.2.1, cached.2.2.2.1, cached.2.2.2.2]
  rw [and_iff_right names]
  simp only [inside, true_and, and_assoc]

/-- Work contributed by the reachable challenges, in the order emitted by the writer. -/
def labelWork (sys : Slice Native.Rel) (labels : List ℕ) : ℕ :=
  (labels.map fun l => (sys.val[l]?.map edgeCount).getD 0).sum

theorem work_by_label (sys : Slice Native.Rel) (worlds : Std.Usize) (w : Buffer) :
    requiredWork sys worlds w =
      w.length * worlds.val + labelWork sys (modalLabels w w.length) := by
  unfold requiredWork modalLabels labelWork
  rw [Slice.length, List.take_length]
  apply congrArg (w.val.length * worlds.val + ·)
  induction w.val with
  | nil => rfl
  | cons node rest ih => cases node <;> simp [nodeEdges, ih]

theorem labelWork_le {sys : Slice Native.Rel} {worlds : Std.Usize}
    (built : Constructed sys worlds) (labels : List ℕ) :
    labelWork sys labels ≤ labels.length * 4096 := by
  unfold labelWork
  induction labels with
  | nil => simp
  | cons l tail ih =>
    have bound : (sys.val[l]?.map edgeCount).getD 0 ≤ 4096 := by
      by_cases h : l < sys.val.length
      · simp only [List.getElem?_eq_getElem h, Option.map_some, Option.getD_some]
        exact edgeCount_le _ (built l h).1
      · simp [List.getElem?_eq_none (Nat.le_of_not_gt h)]
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

end Issy.Bisimulation.Writer

/-- info: 'Issy.Bisimulation.Writer.bound_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Writer.bound_iff

/-- info: 'Issy.Bisimulation.Writer.query_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Writer.query_execution

/-- info: 'Issy.Bisimulation.Writer.work_by_label' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Writer.work_by_label

/-- info: 'Issy.Bisimulation.Writer.labelWork_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Writer.labelWork_le

/-- info: 'Issy.Bisimulation.Writer.recheck_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Writer.recheck_iff
