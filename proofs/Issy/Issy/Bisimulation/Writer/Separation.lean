import Issy.Bisimulation.Writer.Contract
import Issy.Bisimulation.Writer.Soundness

/-! From checker acceptance to opposite Boolean results in the packed kernel. -/

namespace Issy.Bisimulation.Writer

open Aeneas Aeneas.Std Result MinervaOrder.Spine

variable {w : Buffer} {i : ℕ} {φ : Term}

/-- The general semantics agrees with the previously verified forward table on
the writer's fragment, regardless of the valuation. -/
theorem Represents.agrees (h : Represents w i φ) (T : LTS ℕ ℕ) (V : ℕ → ℕ → Prop)
    {n : ℕ} (lt : i < n) (x : ℕ) : holds T V w i x ↔ table T w n i x := by
  rw [h.evaluate T lt]
  clear lt
  induction h generalizing x with
  | tt atI => rw [holds, atI]; exact Iff.rfl
  | neg atI prior _ ih =>
    rw [holds]
    simp only [atI, dif_pos prior]
    exact not_congr (ih x)
  | and atI a b _ _ ih jh =>
    rw [holds]
    simp only [atI, dif_pos a, dif_pos b]
    exact and_congr (ih x) (jh x)
  | dia atI prior _ ih =>
    rw [holds]
    simp only [atI, dif_pos prior]
    exact exists_congr fun y => and_congr Iff.rfl (ih y)
  | equiv _ eq ih => exact (ih x).trans (eq.truth T x)

private theorem bound_of_represents (h : Represents w i φ) (hi : i < w.length)
    {labels : ℕ} (legal : ∀ l ∈ modalLabels w w.length, l < labels) :
    Bound labels 0 i w.val[i] := by
  induction h with
  | tt atI => rw [(List.getElem?_eq_some_iff.mp atI).choose_spec]; trivial
  | neg atI prior _ _ => rw [(List.getElem?_eq_some_iff.mp atI).choose_spec]; exact prior
  | and atI a b _ _ _ _ => rw [(List.getElem?_eq_some_iff.mp atI).choose_spec]; exact ⟨a, b⟩
  | @dia i l j φ atI prior _ _ =>
    have eq := (List.getElem?_eq_some_iff.mp atI).choose_spec
    rw [eq]
    refine ⟨legal _ ?_, prior⟩
    rw [modalLabels, Slice.length, List.take_length, List.mem_filterMap]
    exact ⟨.Diamond l j, List.mem_of_getElem? atI, rfl⟩
  | equiv _ _ ih => exact ih hi

/-- An unvalued packed run, including the root offset and all intermediate cells.
The edge counter does not affect evaluation after preflight. -/
def EvaluatesTo (sys : Slice Native.Rel) (worlds : Std.Usize) (w : Buffer)
    (x : ℕ) (answer : Bool) : Prop :=
  x < worlds.val ∧ w.length * worlds.val ≤ Usize.max ∧
  ∀ (edges : Std.Usize) (scratch : Slice Bool), w.length * worlds.val ≤ scratch.length →
    ∃ offset out, or.query.evaluate_nodes (packed sys worlds edges) 0#usize
        ⟨[], by simp⟩ w scratch = ok (offset, out) ∧
      offset.val + worlds.val = w.length * worlds.val ∧
      out.length = scratch.length ∧ out.val[offset.val + x]? = some answer ∧
      (∀ j, j < w.length → ∀ y, y < worlds.val → ∃ b : Bool,
        out.val[j * worlds.val + y]? = some b ∧
        (b = true ↔ table (Native.machine sys.val) w w.length j y)) ∧
      (∀ k, w.length * worlds.val ≤ k → out.val[k]? = scratch.val[k]?)

private theorem run (sys : Slice Native.Rel) (worlds : Std.Usize)
    (built : Constructed sys worlds) (width : worlds.val ≤ 64)
    (nonempty : 0 < w.length) (size : w.length ≤ 528385)
    (all : ∀ j, j < w.length → ∃ ψ, Represents w j ψ)
    (legal : ∀ l ∈ modalLabels w w.length, l < sys.length) (x : ℕ) (hx : x < worlds.val)
    (answer : Bool) (result : answer = true ↔
      table (Native.machine sys.val) w w.length (w.length - 1) x) :
    EvaluatesTo sys worlds w x answer := by
  refine ⟨hx, (Nat.mul_le_mul size width).trans (by scalar_tac), ?_⟩
  intro edges scratch room
  have valid (j : ℕ) (hj : j < w.length) := bound_of_represents (all j hj).choose_spec hj legal
  obtain ⟨offset, out, call, pos, len, cells, kept⟩ := evaluate_packed sys worlds edges 0#usize
    ⟨[], by simp⟩ w scratch built (by omega) (by simp) nonempty valid room
  have correct (j : ℕ) (hj : j < w.length) (y : ℕ) (hy : y < worlds.val) :
      ∃ b : Bool, out.val[j * worlds.val + y]? = some b ∧
        (b = true ↔ table (Native.machine sys.val) w w.length j y) := by
    obtain ⟨b, atY, sat⟩ := cells j hj y hy
    exact ⟨b, atY, sat.trans ((all j hj).choose_spec.agrees _ _ hj y)⟩
  refine ⟨offset, out, call, ?_, len, ?_, correct, kept⟩
  · rw [pos, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel nonempty]
  · obtain ⟨b, atX, truth⟩ := correct (w.length - 1) (by omega) x hx
    rw [pos, atX, Bool.eq_iff_iff.mpr (truth.trans result.symm)]

private theorem plan_bound {s : Graph} (shape : Shape s) {bits : Bits} {size : Std.Usize}
    (plan : or.bisimulation.plan s = ok (some (bits, size))) : size.val ≤ 528385 := by
  obtain ⟨_, _, live, cursor, call, layout⟩ := plan_spec s shape
  rw [plan] at call
  cases call
  have limit (j : ℕ) (hj : j ≤ s.root.val + 1) : cursor j ≤ 1 + j * 129 := by
    induction j with
    | zero => simp [layout.start]
    | succ j ih =>
      have le : j ≤ s.root.val := by omega
      have lt := le.trans_lt shape.root
      have width := shape.width j lt
      have prev := ih (by omega)
      rw [layout.step j lt le]
      unfold cost
      split_ifs <;> omega
  rw [← layout.finish]
  have := limit _ le_rfl
  have := shape.root
  have := shape.size
  omega

def unvalued (sys : Slice Native.Rel) (worlds edges : Std.Usize) :=
  packedModel sys worlds edges 0#usize ⟨[], by simp⟩

/-- One charge per reachable challenge, including repeated labels. Binding
and evaluation can have different limits. A refusal returns no truth value. -/
def Answers (sys : Slice Native.Rel) (worlds : Std.Usize) (w : Buffer) (labels : List ℕ)
    (x : Std.Usize) (answer : Bool) : Prop :=
  requiredWork sys worlds w = w.length * worlds.val + labelWork sys labels ∧
  requiredWork sys worlds w ≤ 528385 * 64 + 4096 * 4096 ∧
  ∀ (edges : Std.Usize) (limits : or.error.Limits),
    let m := unvalued sys worlds edges
    or.query.Model.query m ⟨w⟩ x limits =
      ok (binding sys worlds edges 0#usize ⟨[], by simp⟩ w x limits) ∧
    ((∃ q, or.query.Model.query m ⟨w⟩ x limits = ok (.Ok q)) ↔
      modelBudget m limits = .Ok () ∧ w.length ≤ limits.nodes.val ∧
      w.length * worlds.val ≤ limits.cells.val ∧ requiredWork sys worlds w ≤ limits.work.val) ∧
    ∀ q, or.query.Model.query m ⟨w⟩ x limits = ok (.Ok q) →
      q.cells.val = w.length * worlds.val ∧ q.work.val = requiredWork sys worlds w ∧
      ∀ scratch again, match evaluationBudget q scratch again with
        | .Err e => q.evaluate scratch again = ok (.Err e, scratch)
        | .Ok _ => ∃ out, q.evaluate scratch again = ok (.Ok answer, out) ∧
            out.length = scratch.length ∧
            ∀ k, q.cells.val ≤ k → out.val[k]? = scratch.val[k]?

private theorem answers (sys : Slice Native.Rel) (worlds : Std.Usize)
    (built : Constructed sys worlds) (width : worlds.val ≤ 64)
    (nonempty : 0 < w.length) (size : w.length ≤ 528385)
    (all : ∀ j, j < w.length → ∃ ψ, Represents w j ψ)
    (legal : ∀ l ∈ modalLabels w w.length, l < sys.length)
    (labels : List ℕ) (eq : modalLabels w w.length = labels) (count : labels.length ≤ 4096)
    (x : Std.Usize) (hx : x.val < worlds.val)
    (answer : Bool) (result : answer = true ↔
      table (Native.machine sys.val) w w.length (w.length - 1) x.val) :
    Answers sys worlds w labels x answer := by
  have cost := work_by_label sys worlds w
  rw [eq] at cost
  refine ⟨cost, ?_, ?_⟩
  · rw [cost]
    exact Nat.add_le_add (Nat.mul_le_mul size width)
      ((labelWork_le built labels).trans (Nat.mul_le_mul_right _ count))
  intro edges limits m
  refine ⟨query_spec built _ _ _ _ _ _, ?_⟩
  have valid (j : ℕ) (hj : j < w.length) :=
    (bound_iff _ _ _ _).mp (bound_of_represents (all j hj).choose_spec hj legal)
  constructor
  · have names : ∀ node ∈ w.val, Supported sys.length 0 node := by
      intro node mem
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mem
      exact (valid j hj).2
    unfold m unvalued
    rw [query_exists built]
    simp [Admitted, hx]
    exact fun _ _ _ _ => names
  intro q bound
  obtain ⟨_, _, formula, selected, cells, work⟩ :=
    (query_ok built edges 0#usize ⟨[], by simp⟩ w x limits q).mp bound
  refine ⟨cells, work, ?_⟩
  intro scratch again
  have run := query_execution built edges 0#usize ⟨[], by simp⟩ w x limits q (by simp)
    nonempty (fun j hj => (valid j hj).1) bound scratch again
  unfold Executes at run
  cases budget : evaluationBudget q scratch again with
  | Err e =>
    rw [budget] at run
    exact run.2
  | Ok u =>
    rw [budget] at run
    obtain ⟨row, out, b, _, call, _, length, _, truth, _, _, suffix⟩ := run
    rw [formula, selected] at truth
    have root : w.length - 1 < w.length := by omega
    have same := truth.trans (((all _ root).choose_spec.agrees _ _ root _).trans result.symm)
    exact ⟨out, (Bool.eq_iff_iff.mpr same : b = answer) ▸ call, length, suffix⟩

/-- Both packed queries pay for exactly the reachable records. If admitted,
their selected bits separate the checked pair. -/
theorem accepted_queries (left right : Slice Native.Rel) (s : Graph) (height : Std.Usize)
    (builtLeft : ∀ r ∈ left.val, Native.Built r)
    (builtRight : ∀ r ∈ right.val, Native.Built r)
    (accepted : issy.bisimulation.spoiler_check_extraction_root left right
      (challenges s) s.replies s.root = ok (issy.bisimulation.Verdict.Apart height)) :
    ∃ (hr : s.root.val < s.challenges.length), ∃ ls rs bits size, ∃ live : ℕ → Bool,
      (∀ i, live i = true ↔ Reach s i) ∧
      Constructed left ls ∧ Constructed right rs ∧
      or.bisimulation.plan s = ok (some (bits, size)) ∧ 0 < size.val ∧ size.val ≤ 528385 ∧
      ∀ (v : Buffer) (roots : Slice Std.Usize), v.length = size.val → s.root.val < roots.length →
      ∃ w out, or.bisimulation.write_nodes s bits (v.set 0#usize .True) roots = ok (size, w, out) ∧
        w.length = size.val ∧ Readout.depth (unfoldAt w (size.val - 1)) = height.val ∧
        Answers left ls w (rowLabels s live (s.root.val + 1)) s.challenges.val[s.root.val].left true ∧
        Answers right rs w (rowLabels s live (s.root.val + 1)) s.challenges.val[s.root.val].right false ∧
        EvaluatesTo left ls w s.challenges.val[s.root.val].left.val true ∧
        EvaluatesTo right rs w s.challenges.val[s.root.val].right.val false := by
  obtain ⟨inside, _, ls, rs, wire⟩ := Native.accepted_strongWire left right _ _ _ height accepted
  have lc : Constructed left ls := fun a ha =>
    ⟨builtLeft _ (List.getElem_mem ha), wire.shape.left_states a ha⟩
  have rc : Constructed right rs := fun a ha =>
    ⟨builtRight _ (List.getElem_mem ha), wire.shape.right_states a ha⟩
  obtain ⟨hr, bits, size, live, plan, positive, reached, write⟩ := accepted_writer left right s height accepted
  have bound := plan_bound (shape_of_wire wire) plan
  refine ⟨hr, ls, rs, bits, size, live, reached, lc, rc, plan, positive, bound, ?_⟩
  intro v roots len room
  obtain ⟨w, out, call, length, all, labels, legal, _, depth, yes, no⟩ := write v roots len room
  refine ⟨w, out, call, length, depth, ?_⟩
  rw [← length] at positive bound all labels legal yes no
  have row := wire.record _ inside
  have l := row.left_lt
  have r := row.right_lt
  simp only [challenges, List.getElem_map, nativeRow] at l r
  have count : (rowLabels s live (s.root.val + 1)).length ≤ 4096 := by
    unfold rowLabels
    apply (List.length_filterMap_le ..).trans
    rw [List.length_range]
    exact Nat.le_trans hr (shape_of_wire wire).size
  refine ⟨answers left ls lc wire.shape.ls_le positive bound all (fun a ha => (legal a ha).1)
      _ labels count _ l true (iff_of_true rfl yes),
    answers right rs rc wire.shape.rs_le positive bound all (fun a ha => (legal a ha).2)
      _ labels count _ r false (iff_of_false (by decide) no), ?_⟩
  exact ⟨run left ls lc wire.shape.ls_le positive bound all (fun a ha => (legal a ha).1)
      _ l true (iff_of_true rfl yes),
    run right rs rc wire.shape.rs_le positive bound all (fun a ha => (legal a ha).2)
      _ r false (iff_of_false (by decide) no)⟩

/-- From a raw accepted spoiler on constructed relations to the Boolean results of
the generated evaluator on the generated writer's actual node buffer. -/
theorem accepted_evaluation (left right : Slice Native.Rel) (s : Graph) (height : Std.Usize)
    (builtLeft : ∀ r ∈ left.val, Native.Built r)
    (builtRight : ∀ r ∈ right.val, Native.Built r)
    (accepted : issy.bisimulation.spoiler_check_extraction_root left right
      (challenges s) s.replies s.root = ok (issy.bisimulation.Verdict.Apart height)) :
    ∃ (hr : s.root.val < s.challenges.length), ∃ ls rs bits size,
      Constructed left ls ∧ Constructed right rs ∧
      or.bisimulation.plan s = ok (some (bits, size)) ∧ 0 < size.val ∧ size.val ≤ 528385 ∧
      ∀ (v : Buffer) (roots : Slice Std.Usize), v.length = size.val → s.root.val < roots.length →
      ∃ w out, or.bisimulation.write_nodes s bits (v.set 0#usize .True) roots = ok (size, w, out) ∧
        w.length = size.val ∧ Readout.depth (unfoldAt w (size.val - 1)) = height.val ∧
        EvaluatesTo left ls w s.challenges.val[s.root.val].left.val true ∧
        EvaluatesTo right rs w s.challenges.val[s.root.val].right.val false := by
  obtain ⟨hr, ls, rs, bits, size, _, _, lc, rc, plan, positive, bound, write⟩ :=
    accepted_queries left right s height builtLeft builtRight accepted
  refine ⟨hr, ls, rs, bits, size, lc, rc, plan, positive, bound, ?_⟩
  intro v roots len room
  obtain ⟨w, out, call, length, depth, _, _, eval⟩ := write v roots len room
  exact ⟨w, out, call, length, depth, eval⟩

end Issy.Bisimulation.Writer

/-- info: 'Issy.Bisimulation.Writer.Represents.agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Writer.Represents.agrees

/-- info: 'Issy.Bisimulation.Writer.accepted_evaluation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Writer.accepted_evaluation

/-- info: 'Issy.Bisimulation.Writer.accepted_queries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Writer.accepted_queries
