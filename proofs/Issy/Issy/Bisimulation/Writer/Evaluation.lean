import Issy.Bisimulation.Steps
import Issy.Bisimulation.Writer.Code
import Issy.Bisimulation.Writer.Fill
import Issy.Bisimulation.Writer.Scan

/-! Refinement of modal satisfaction by Or's packed evaluation kernel. -/

namespace Issy.Bisimulation.Writer

open Aeneas Aeneas.Std Result WP MinervaOrder.Spine

/-- The same Issy records linked into Or. Edge totals are used only in preflight. -/
def packed (sys : Slice Native.Rel) (worlds edges : Std.Usize) : or.frame.Frame where
  worlds := worlds
  labels := sys.len
  edges := edges
  relations := .Packed ⟨sys.val.map (fun r => ⟨r.states, r.rows⟩), by
    rw [List.length_map]; exact Slice.length_ineq _⟩

/-- Local checks from formula construction and query binding. -/
def Bound (labels atoms i : ℕ) : Node → Prop
  | .True => True
  | .Atom a => a.val < atoms
  | .Not j => j.val < i
  | .And j k => j.val < i ∧ k.val < i
  | .Diamond l j | .Box l j => l.val < labels ∧ j.val < i

/-- Recursive satisfaction for all six nodes. The index guard totalizes malformed DAGs. -/
def holds (T : LTS ℕ ℕ) (V : ℕ → ℕ → Prop) (w : Buffer) (i : ℕ) (x : ℕ) : Prop :=
  let body (j : Std.Usize) (y : ℕ) := if _h : j.val < i then holds T V w j.val y else False
  match w.val[i]? with
  | some .True => True
  | some (.Atom a) => V x a.val
  | some (.Not j) => ¬body j x
  | some (.And j k) => body j x ∧ body k x
  | some (.Diamond l j) => ∃ y, T.step x l.val y ∧ body j y
  | some (.Box l j) => ∀ y, T.step x l.val y → body j y
  | none => False
termination_by i

def valuation (atoms : Std.Usize) (values : Slice Bool) (x a : ℕ) : Prop :=
  values.val[x * atoms.val + a]? = some true

private theorem read_cell (s : Slice Bool) (height : ℕ) (width i x : Std.Usize)
    (room : height * width.val ≤ s.length) (hi : i.val < height) (hx : x.val < width.val) :
    ∃ base pos value, i * width = ok base ∧ base + x = ok pos ∧
      Slice.index_usize s pos = ok value ∧ s.val[i.val * width.val + x.val]? = some value := by
  obtain ⟨base, mul, eq, fit⟩ := row_base i width height s hi (by omega) room
  have lt : base.val + x.val < s.length := by omega
  obtain ⟨pos, add, atPos⟩ := spec_imp_exists
    (Usize.add_spec (x := base) (y := x) (lt.le.trans (Slice.length_ineq s)))
  obtain ⟨value, read, atValue⟩ := spec_imp_exists (Slice.index_usize_spec s pos (by omega))
  refine ⟨base, pos, value, mul, add, read, ?_⟩
  rw [← eq, ← atPos, atValue, List.getElem?_eq_getElem]

variable {sys : Slice Native.Rel} {worlds edges : Std.Usize}

/-- Every table has the common state count and comes from the public Steps API. -/
def Constructed (sys : Slice Native.Rel) (worlds : Std.Usize) : Prop :=
  ∀ a (ha : a < sys.length), Native.Built sys.val[a] ∧ sys.val[a].states = worlds

private theorem hit_spec (built : Constructed sys worlds) (l x : Std.Usize)
    (hl : l.val < sys.length) (hx : x.val < worlds.val) (scratch : Slice Bool)
    (base : Std.Usize) (room : base.val + worlds.val ≤ scratch.length)
    (wanted : Bool) (P : ℕ → Prop)
    (prior : ∀ y, y < worlds.val → ∃ b : Bool, scratch.val[base.val + y]? = some b ∧
      (b = true ↔ P y)) :
    ∃ b, or.frame.Frame.hit (packed sys worlds edges) l x scratch base wanted = ok b ∧
      (b = true ↔ ∃ y, (Native.machine sys.val).step x.val l.val y ∧
        (if wanted then P y else ¬P y)) := by
  let r := sys.val[l.val]
  obtain ⟨history, states⟩ := built _ hl
  change r.states = worlds at states
  obtain ⟨_, width, bounds⟩ := history.bounds
  have inRange (y : ℕ) (hy : (Native.row r x.val).val.testBit y = true) : y < worlds.val :=
    states ▸ (bounds x.val y hy).2
  have step (y : ℕ) : (Native.machine sys.val).step x.val l.val y ↔
      (Native.row r x.val).val.testBit y = true :=
    ⟨fun ⟨_, bit⟩ => bit, fun bit => ⟨hl, bit⟩⟩
  let steps : Slice or.issy.bisimulation.Steps :=
    ⟨sys.val.map (fun t => ⟨t.states, t.rows⟩), by rw [List.length_map]; exact Slice.length_ineq _⟩
  obtain ⟨rel, read, eq⟩ := spec_imp_exists (Slice.index_usize_spec steps l
    (by simpa [steps, Slice.length] using hl))
  have relEq : rel = ⟨r.states, r.rows⟩ := by rw [eq]; simp [steps, r]
  have small : x.val < 64 := hx.trans_le (states ▸ width)
  obtain ⟨_, row, rfl⟩ := FixedBitRows.index_eq_arow r.rows x small
  obtain ⟨b, run, result⟩ := packed_hit_spec (Native.row r x.val) scratch base wanted
    (fun y bit => (Nat.add_lt_add_left (inRange y bit) _).trans_le room)
  refine ⟨b, ?_, result.trans (exists_congr fun y => ?_)⟩
  · change (do
      let t ← Slice.index_usize steps l
      let m ← or.issy.bisimulation.Steps.targets t x
      or.frame.packed_hit m scratch base wanted) = _
    have inside : x < r.states := (UScalar.lt_equiv _ _).mpr (by rwa [states])
    simp only [read, bind_tc_ok, relEq, or.issy.bisimulation.Steps.targets, if_pos inside, row]
    exact run
  · rw [step]
    apply and_congr_right
    intro bit
    obtain ⟨v, atY, truth⟩ := prior y (inRange y bit)
    cases wanted <;> simp [atY, ← truth]

private theorem cell_spec (built : Constructed sys worlds)
    (atoms : Std.Usize) (values : Slice Bool) (size : worlds.val * atoms.val = values.length)
    (w : Buffer) (i : ℕ) (hi : i < w.length)
    (valid : Bound sys.length atoms.val i w.val[i]) (x : Std.Usize) (hx : x.val < worlds.val)
    (s : Slice Bool) (room : w.length * worlds.val ≤ s.length)
    (prior : ∀ j, j < i → ∀ y, y < worlds.val → ∃ b : Bool,
      s.val[j * worlds.val + y]? = some b ∧
        (b = true ↔ holds (Native.machine sys.val) (valuation atoms values) w j y)) :
    ∃ b, or.query.evaluate_cell (packed sys worlds edges) atoms values w.val[i] s x = ok b ∧
      (b = true ↔ holds (Native.machine sys.val) (valuation atoms values) w i x.val) := by
  let P := holds (Native.machine sys.val) (valuation atoms values) w
  have here (j : Std.Usize) (hj : j.val < i) :
      ∃ base pos b, j * worlds = ok base ∧ base + x = ok pos ∧
        Slice.index_usize s pos = ok b ∧ (b = true ↔ P j.val x.val) := by
    obtain ⟨base, pos, b, mul, add, read, eq⟩ := read_cell s w.length worlds j x room (hj.trans hi) hx
    obtain ⟨v, atX, proof⟩ := prior _ hj x.val hx
    rw [eq] at atX
    exact ⟨base, pos, b, mul, add, read, Option.some.inj atX ▸ proof⟩
  have modal (l j : Std.Usize) (hl : l.val < sys.length) (hj : j.val < i) (wanted : Bool) :
      ∃ base b, j * worlds = ok base ∧
        or.frame.Frame.hit (packed sys worlds edges) l x s base wanted = ok b ∧
        (b = true ↔ ∃ y, (Native.machine sys.val).step x.val l.val y ∧
          (if wanted then P j.val y else ¬P j.val y)) := by
    obtain ⟨base, mul, eq, fit⟩ := row_base j worlds w.length s (hj.trans hi) (by omega) room
    obtain ⟨b, run, proof⟩ := hit_spec (edges := edges) built l x hl hx s base fit wanted
      (P j.val) (by rw [eq]; exact prior _ hj)
    exact ⟨base, b, mul, run, proof⟩
  rw [holds, List.getElem?_eq_getElem hi]
  have width : or.frame.Frame.impl.worlds (packed sys worlds edges) = ok worlds := rfl
  cases node : w.val[i] <;> rw [node] at valid <;> simp only [Bound] at valid
  · exact ⟨true, rfl, by simp⟩
  · rename_i a
    obtain ⟨base, pos, b, mul, add, read, eq⟩ :=
      read_cell values worlds.val atoms x a size.le hx valid
    exact ⟨b, by simp only [or.query.evaluate_cell, width, mul, add, read, bind_tc_ok],
      by simp [valuation, eq]⟩
  · rename_i j
    obtain ⟨base, pos, b, mul, add, read, truth⟩ := here j valid
    refine ⟨!b, by simp [or.query.evaluate_cell, width, mul, add, read], ?_⟩
    simp [valid, ← show b = true ↔ holds _ _ _ _ _ from truth]
  · rename_i j k
    obtain ⟨base, pos, b, mul, add, read, truth⟩ := here j valid.1
    obtain ⟨base', pos', c, mul', add', read', truth'⟩ := here k valid.2
    refine ⟨b && c, ?_, ?_⟩
    · cases b <;> simp [or.query.evaluate_cell, width, mul, add, read, mul', add', read']
    · simp only [valid.1, valid.2, ↓reduceDIte, Bool.and_eq_true]
      exact and_congr truth truth'
  · rename_i l j
    obtain ⟨base, b, mul, run, truth⟩ := modal l j valid.1 valid.2 true
    refine ⟨b, by simp only [or.query.evaluate_cell, width, mul, run, bind_tc_ok], ?_⟩
    simpa only [valid.2, ↓reduceDIte, ↓reduceIte, P] using truth
  · rename_i l j
    obtain ⟨base, b, mul, run, truth⟩ := modal l j valid.1 valid.2 false
    refine ⟨!b, by simp [or.query.evaluate_cell, width, mul, run], ?_⟩
    simpa [valid.2, P] using not_congr truth

/-- The packed kernel computes satisfaction at every node and world, for any initial
scratch contents. Its return value points at the last row. -/
theorem evaluate_packed (sys : Slice Native.Rel) (worlds edges atoms : Std.Usize)
    (values : Slice Bool) (w : Buffer) (scratch : Slice Bool)
    (built : Constructed sys worlds) (positive : 0 < worlds.val)
    (size : worlds.val * atoms.val = values.length) (nonempty : 0 < w.length)
    (valid : ∀ i (hi : i < w.length), Bound sys.length atoms.val i w.val[i])
    (room : w.length * worlds.val ≤ scratch.length) :
    ∃ offset out, or.query.evaluate_nodes (packed sys worlds edges) atoms values w scratch =
        ok (offset, out) ∧
      offset.val = (w.length - 1) * worlds.val ∧ out.length = scratch.length ∧
      (∀ i, i < w.length → ∀ x, x < worlds.val → ∃ b : Bool,
        out.val[i * worlds.val + x]? = some b ∧
          (b = true ↔ holds (Native.machine sys.val) (valuation atoms values) w i x)) ∧
      (∀ k, w.length * worlds.val ≤ k → out.val[k]? = scratch.val[k]?) := by
  apply evaluate_nodes_spec (packed sys worlds edges) atoms values w scratch
    (holds (Native.machine sys.val) (valuation atoms values) w) nonempty positive room
  intro i hi x hx s len prior
  exact cell_spec built atoms values size w i hi (valid i hi) x hx s (len.symm ▸ room) prior

end Issy.Bisimulation.Writer

/-- info: 'Issy.Bisimulation.Writer.evaluate_packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Writer.evaluate_packed
