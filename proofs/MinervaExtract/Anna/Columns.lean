import Anna.Expansion
import Anna.Lookup

/-! A column of the const size table is an input interval shifted by
    one path. Remaining capacity must cover the entire unprocessed suffix. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result WP
open anna.paths anna.prefix
open Anna.Paths Anna.Routes Anna.Expansion Anna.Budgets Anna.Nodes

namespace Anna.Columns

def Widths (l : Layout) : Attains := fun p n =>
  ∃ xs, Encodes l true p xs ∧ xs.length = n

/-- A margin of m leaves room for every remaining path of size at most m. -/
def Ready (buf : Sizes) (start stride margin : Nat) : Prop :=
  ∀ j, j < stride → ∃ r, buf.val[start + j]? = some r ∧ Bounded r ∧
    r.max.val + margin ≤ sliceMax.val

def Capped (paths peak : Nat) (a : Attains) : Prop :=
  ∀ p, p < paths → (∃ y, a p y) ∧ ∀ y, a p y → y ≤ peak

theorem capped {S : Type} {ops : Scan S} {s : S} {l : Layout} {total : Size} {n : Std.U32}
    (valid : Certified ops s l total n) : Capped n.val total.max.val (Widths l) := by
  intro p hp
  let i := U32.ofNatCore p (hp.trans n.hBounds)
  have eq : i.val = p := U32.ofNatCore_val_eq _
  obtain ⟨r, _, _, span, _⟩ := valid.path i (by rwa [eq])
  rw [eq] at span
  refine ⟨⟨r.max.val, (span.2 _).mp ⟨span.1, le_rfl⟩⟩, ?_⟩
  rintro _ ⟨xs, value, rfl⟩
  exact Carriers.limit valid value

/-- info: 'Anna.Columns.capped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms capped

variable {buf out : Sizes} {start stride extra peak paths : Nat} {a : Attains}

theorem Ready.less (safe : Ready buf start stride peak) (le : extra ≤ peak) :
    Ready buf start stride extra := by
  intro j hj
  obtain ⟨r, item, good, room⟩ := safe j hj
  exact ⟨r, item, good, by omega⟩

/-- info: 'Anna.Columns.Ready.less' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ready.less

theorem Ready.next (safe : Ready buf start stride (peak + extra))
    (step : Expanded buf out start stride paths a) (width : Capped paths peak a) :
    Ready out start (stride * paths) extra := by
  intro i inside
  have pos : 0 < stride := Nat.pos_of_mul_pos_right (by omega : 0 < stride * paths)
  let j := i % stride
  let p := i / stride
  have hj : j < stride := Nat.mod_lt _ pos
  have hp : p < paths := (Nat.div_lt_iff_lt_mul pos).mpr (by rwa [Nat.mul_comm])
  have at_ : start + i = start + j + stride * p := by
    rw [Nat.add_assoc, Nat.mod_add_div]
  obtain ⟨r, cell, bound, room⟩ := safe j hj
  obtain ⟨⟨y, hit⟩, high⟩ := width p hp
  have shifted := step.2.2 p hp j hj
  obtain ⟨s, new, range⟩ := (shifted _).mpr
    ⟨r.min.val, y, ⟨_, cell, le_rfl, bound.1⟩, hit, rfl⟩
  have good := range.1.trans range.2
  obtain ⟨x, z, ⟨u, old, base⟩, size, total⟩ :=
    (shifted s.max.val).mp ⟨s, new, good, le_rfl⟩
  rw [cell] at old
  cases old
  have small := high z size
  have le := base.2
  rw [at_]
  exact ⟨s, new, ⟨good, by omega⟩, by omega⟩

/-- info: 'Anna.Columns.Ready.next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ready.next

theorem Ready.shift {first stop : Std.Usize} (safe : Ready buf first.val stride peak)
    {common : Size} (valid : Bounded common) (le : common.max.val ≤ peak)
    (last : stop.val = first.val + stride) (space : stop.val ≤ buf.length) :
    ∃ out, add_common buf first stop common = ok out ∧
      Expanded buf out first.val stride 1 (fun p n => p = 0 ∧ Contains common n) := by
  have cells (i : Nat) (lo : first.val ≤ i) (hi : i < stop.val)
      (r : Size) (slot : buf.val[i]? = some r) :
      Bounded r ∧ r.max.val + common.max.val ≤ sliceMax.val := by
    obtain ⟨s, at_, good, room⟩ := safe (i - first.val) (by omega)
    rw [Nat.add_sub_of_le lo, slot] at at_
    cases at_
    exact ⟨good, by omega⟩
  obtain ⟨out, run, window⟩ := add_exact buf first stop common (by omega) space valid cells
  rw [last] at window
  exact ⟨_, run, one_path window⟩

/-- info: 'Anna.Columns.Ready.shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ready.shift

theorem endpoint (first inputs : Std.Usize) (n : Std.U32)
    (fits : first.val + inputs.val * n.val ≤ UScalar.max .Usize) :
    ∃ stop, anna.paths.end first inputs n = ok stop ∧
      stop.val = first.val + inputs.val * n.val := by
  obtain ⟨block, step, len⟩ := block_exact inputs n (by omega)
  obtain ⟨stop, run, val⟩ := spec_imp_exists
    (UScalar.add_spec (x := first) (y := block) (by omega))
  exact ⟨_, by simpa only [anna.paths.end, step, bind_tc_ok] using run, by omega⟩

/-- info: 'Anna.Columns.endpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms endpoint

theorem initial (n : Std.Usize) :
    Product.new n = ok ⟨n, fixed 0#usize⟩ := by
  simp only [Product.new, fixed_eq (n := 0#usize) (by simp), bind_tc_ok]

/-- info: 'Anna.Columns.initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms initial

theorem branch (state : Product) (n : Std.U32) (size : Size)
    (many : n.val ≠ 1) (fits : state.stride.val * n.val ≤ UScalar.max .Usize) :
    ∃ stride, state.include n size = ok (some state.stride, ⟨stride, state.common⟩) ∧
      stride.val = state.stride.val * n.val := by
  have ne : n ≠ 1#u32 := by intro eq; subst n; exact many rfl
  obtain ⟨k, step, val⟩ := block_exact _ _ fits
  exact ⟨_, by simp [Product.include, ne, step], val⟩

/-- info: 'Anna.Columns.branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms branch

theorem shared (state : Product) (n : Std.U32) (size : Size)
    (one : n.val = 1) (prior : Bounded state.common) (good : Bounded size)
    (room : state.common.max.val + size.max.val ≤ sliceMax.val) :
    ∃ sum, state.include n size = ok (none, ⟨state.stride, sum⟩) ∧
      Bounded sum ∧ sum.max.val = state.common.max.val + size.max.val ∧
      ∀ k, Contains sum k ↔ ∃ x y, Contains state.common x ∧ Contains size y ∧ k = x + y := by
  have eq : n = 1#u32 := (UScalar.eq_equiv _ _).mpr one
  obtain ⟨sum, run, valid, _, high, exact_⟩ := plus_exact _ _ prior good room
  exact ⟨sum, by simp [Product.include, eq, run], valid, high, exact_⟩

/-- info: 'Anna.Columns.shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms shared

end Anna.Columns
