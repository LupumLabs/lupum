import Issy.Bisimulation.Writer.Bridge
import Issy.Bisimulation.Writer.Plan
import Issy.Bisimulation.Writer.Record
import Issy.Bisimulation.Writer.Traversal

/-! From acceptance of the extracted checker to semantics of the actual
node buffer returned by Or's extracted planner and writer. -/

namespace Issy.Bisimulation.Writer

open Aeneas Aeneas.Std Result MinervaOrder.Spine

/-- One predicate per column of the node table. The atom-free fragment
written by the separator never invokes the default branch. -/
private def column (T : LTS ℕ ℕ) (prior : ℕ → ℕ → Prop) : Option Node → ℕ → Prop
  | some .True, _ => True
  | some (.Not j), x => ¬prior j.val x
  | some (.And j k), x => prior j.val x ∧ prior k.val x
  | some (.Diamond l j), x => ∃ y, T.step x l.val y ∧ prior j.val y
  | _, _ => False

/-- Forward evaluation of a node prefix. Each node sees only prior columns. -/
def table (T : LTS ℕ ℕ) (w : Buffer) : ℕ → ℕ → ℕ → Prop
  | 0 => fun _ _ => False
  | n + 1 =>
    let prior := table T w n
    fun i => if i = n then column T prior w.val[n]? else prior i

private theorem read_table (T : LTS ℕ ℕ) (w : Buffer) {n i : ℕ} (lt : i < n) :
    table T w n i = column T (table T w i) w.val[i]? := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [table]
    by_cases eq : i = n
    · subst i
      exact if_pos rfl
    · exact (if_neg eq).trans (ih (by omega))

theorem Represents.evaluate {w : Buffer} {i : ℕ} {φ : Term}
    (h : Represents w i φ) (T : LTS ℕ ℕ) {n : ℕ} (lt : i < n) (x : ℕ) :
    table T w n i x ↔ Sat T x φ := by
  induction h generalizing n x with
  | tt atI => rw [read_table _ _ lt, atI]; exact Iff.rfl
  | neg atI prior _ ih =>
    rw [read_table _ _ lt, atI]
    exact not_congr (ih prior x)
  | and atI a b _ _ ih jh =>
    rw [read_table _ _ lt, atI]
    exact and_congr (ih a x) (jh b x)
  | dia atI prior _ ih =>
    rw [read_table _ _ lt, atI]
    exact exists_congr fun y => and_congr Iff.rfl (ih prior y)
  | equiv _ eq ih => exact (ih lt x).trans (eq.truth T x)

private def logical (s : Graph) := Readout.formula (graph s) (fun _ _ => true)

private theorem expand {s : Graph} {T U : LTS ℕ ℕ} (shape : Shape s)
    (valid : (graph s).Valid T U) (i : ℕ) (hi : i < s.challenges.length) :
    logical s i = readRow s.challenges.val[i]
      (fun k => logical s (s.replies.val.getD (s.challenges.val[i].replies_start.val + k) 0#usize).val) := by
  obtain ⟨bound, row⟩ := graph_row s i hi
  unfold logical
  rw [Readout.formula_all valid i bound]
  rw [row]
  simp only [Native.toRecord, window_eq s _ (shape.range i hi)]
  cases side : s.challenges.val[i].from_left <;>
    simp [nativeRow, side, readRow, orient, Function.comp_def]

private theorem legal_labels {left right : Slice Native.Rel} {s : Graph} {ls rs : Std.Usize}
    (wire : Native.StrongWire left right (challenges s) s.replies s.root ls rs)
    (live : ℕ → Bool) (l : ℕ) (mem : l ∈ rowLabels s live (s.root.val + 1)) :
    l < left.length ∧ l < right.length := by
  obtain ⟨i, _, eq⟩ := List.mem_filterMap.mp mem
  split at eq
  · obtain ⟨c, atI, rfl⟩ := Option.map_eq_some_iff.mp eq
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp atI
    have inside : i < (challenges s).length := by
      simpa only [challenges, Slice.length, List.length_map] using hi
    have bound := (wire.record i inside).label_lt
    simp only [challenges, List.getElem_map, nativeRow] at bound
    rw [wire.shape.right_len]
    exact ⟨bound, bound⟩
  · contradiction

/-- The wrapper supplies the planned prefix and initializes its shared
truth node. Initial contents of both buffers are otherwise arbitrary. -/
theorem accepted_writer (left right : Slice Native.Rel) (s : Graph) (height : Std.Usize)
    (accepted : issy.bisimulation.spoiler_check_extraction_root left right
      (challenges s) s.replies s.root = ok (issy.bisimulation.Verdict.Apart height)) :
    ∃ (hr : s.root.val < s.challenges.length), ∃ bits size, ∃ live : ℕ → Bool,
      or.bisimulation.plan s = ok (some (bits, size)) ∧ 0 < size.val ∧
      (∀ i, live i = true ↔ Reach s i) ∧
      ∀ (v : Buffer) (roots : Slice Std.Usize), v.length = size.val → s.root.val < roots.length →
      ∃ w out, or.bisimulation.write_nodes s bits (v.set 0#usize .True) roots = ok (size, w, out) ∧
        w.length = size.val ∧ (∀ j, j < size.val → ∃ ψ, Represents w j ψ) ∧
        modalLabels w size.val = rowLabels s live (s.root.val + 1) ∧
        (∀ l ∈ modalLabels w size.val, l < left.length ∧ l < right.length) ∧
        (∀ j, ¬Reach s j → out.val[j]? = roots.val[j]?) ∧
        Readout.depth (unfoldAt w (size.val - 1)) = height.val ∧
        table (Native.machine left.val) w size.val (size.val - 1)
          s.challenges.val[s.root.val].left.val ∧
        ¬table (Native.machine right.val) w size.val (size.val - 1)
          s.challenges.val[s.root.val].right.val := by
  obtain ⟨hr, depth, ls, rs, wire⟩ :=
    Native.accepted_strongWire left right _ _ _ height accepted
  have shape := shape_of_wire wire
  have exactGraph : Quotient.Exact (Native.machine left.val) (Native.machine right.val)
      (graph s) := wire.exact
  obtain ⟨bits, size, live, cursor, plan, layout, reached, _⟩ := plan_exact s shape
  have positive : 0 < size.val := by
    rw [← layout.finish, layout.step _ shape.root le_rfl, layout.root, if_pos rfl]
    unfold cost
    omega
  refine ⟨shape.root, bits, size, live, plan, positive, reached, ?_⟩
  intro v roots len room
  have init : (v.set 0#usize .True).length = size.val := by simpa using len
  have truth : (v.set 0#usize .True).val[0]? = some .True := by
    change (v.val.set 0 .True)[0]? = some .True
    exact List.getElem?_set_self (show 0 < v.length by omega)
  obtain ⟨last, w, out, call, used, length, all, root, labels⟩ :=
    write_nodes_spec write_record_spec s shape bits size.val live cursor layout (logical s)
      (expand shape exactGraph.valid) _ roots init room truth
  obtain ⟨_, kept, _⟩ := write_nodes_scratch write_record_spec s shape bits size.val live cursor
    layout (logical s) (expand shape exactGraph.valid) _ roots init room truth call
  have eq : last = size := (UScalar.eq_equiv _ _).mpr used
  subst last
  refine ⟨w, out, call, length, all, labels, ?_, fun j h => kept j (.inr ?_), ?_, ?_⟩
  · rw [labels]
    exact legal_labels wire live
  · exact Bool.eq_false_iff.mpr fun yes => h ((reached j).mp yes)
  · obtain ⟨h, row⟩ := graph_row s s.root.val shape.root
    rw [root.sound.height, logical, Readout.exact_depth exactGraph _ h, row, depth]
    simp [Native.toRecord, nativeRow, challenges]
  · obtain ⟨h, row⟩ := graph_row s s.root.val shape.root
    have separates := Readout.exact_separates exactGraph _ h
    dsimp only at separates
    rw [row] at separates
    rw [root.evaluate _ (by omega), root.evaluate _ (by omega)]
    exact separates

end Issy.Bisimulation.Writer

/-- info: 'Issy.Bisimulation.Writer.Represents.evaluate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Writer.Represents.evaluate

/-- info: 'Issy.Bisimulation.Writer.accepted_writer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Writer.accepted_writer
