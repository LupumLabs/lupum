import Anna.Funs

/-! Constructor counters. The zero-path state belongs only to a
    tagged union before its first case. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result WP
open anna.limits

namespace Anna.Limits

/-- A rejected constructor must fail at a check, never at machine arithmetic. -/
def Checked {α : Type} (call : Result α) (permit : Prop) (post : α → Prop) : Prop :=
  (permit ∧ ∃ x, call = ok x ∧ post x) ∨ (¬permit ∧ call = fail .assertionFailure)

theorem Checked.accepted {α : Type} {call : Result α} {permit : Prop} {post : α → Prop}
    (checked : Checked call permit post) {x : α} (run : call = ok x) : permit ∧ post x := by
  rcases checked with ⟨yes, y, h, good⟩ | ⟨_, h⟩
  · cases ok.inj (h.symm.trans run)
    exact ⟨yes, good⟩
  · cases h.symm.trans run

/-- info: 'Anna.Limits.Checked.accepted' does not depend on any axioms -/
#guard_msgs in
#print axioms Checked.accepted

structure Bounded (a : Limits) : Prop where
  depth : a.depth.val ≤ 16
  wrappers : a.wrappers.val ≤ 32
  paths : a.paths.val ≤ 256
  nodes : 0 < a.nodes.val ∧ a.nodes.val ≤ 1024

structure Valid (a : Limits) : Prop extends Bounded a where
  positive : 0 < a.paths.val

def empty : Limits := ⟨0#u8, 1#u8, 1#u32, 1#u16⟩
def start : Limits := ⟨0#u8, 0#u8, 0#u32, 1#u16⟩

theorem initial :
    Limits.LEAF = ⟨0#u8, 0#u8, 1#u32, 1#u16⟩ ∧ Valid Limits.LEAF ∧
    Limits.record = ok empty ∧ Valid empty ∧ Limits.tagged = ok start ∧ Bounded start := by
  unfold Limits.record Limits.tagged Limits.LEAF empty start
  refine ⟨rfl, ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩, rfl, ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩, rfl, ⟨?_, ?_, ?_, ?_⟩⟩
  all_goals decide

/-- info: 'Anna.Limits.initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms initial

def Room (a b : Limits) (n : Nat) : Prop :=
  a.nodes.val + b.nodes.val ≤ 1024 ∧ b.wrappers.val < 32 ∧ n ≤ 256

structure Joined (a b : Limits) (n : Nat) (c : Limits) : Prop where
  valid : Valid c
  paths : c.paths.val = n
  nodes : c.nodes.val = a.nodes.val + b.nodes.val
  wrappers : c.wrappers.val = max a.wrappers.val (b.wrappers.val + 1)
  depth : c.depth.val = max a.depth.val b.depth.val

variable {a b : Limits}

private theorem higher (x y : Std.U8) :
    ∃ z, (if y > x then ok y else ok x) = ok z ∧ z.val = max x.val y.val := by
  simp only [gt_iff_lt, UScalar.lt_equiv]
  split <;> exact ⟨_, rfl, by omega⟩

private theorem checked (left : Bounded a) (right : Valid b)
    (n : Std.U32) (pos : 0 < n.val) :
    Checked (a.include b n) (Room a b n.val) (Joined a b n.val) := by
  obtain ⟨d, w, _, na⟩ := left
  obtain ⟨⟨e, v, _, nb⟩, _⟩ := right
  obtain ⟨nodes, add, count⟩ := spec_imp_exists
    (UScalar.add_spec (x := a.nodes) (y := b.nodes) (by scalar_tac))
  obtain ⟨height, inc, value⟩ := spec_imp_exists
    (UScalar.add_spec (x := b.wrappers) (y := 1#u8) (by scalar_tac))
  change height.val = b.wrappers.val + 1 at value
  obtain ⟨wrappers, high, tallest⟩ := higher a.wrappers height
  obtain ⟨depth, deep, deepest⟩ := higher a.depth b.depth
  simp only [Limits.include, add, inc, high, deep, bind_tc_ok, massert, MAX_PATHS,
    UScalar.le_equiv, Room, show (1024#u16).val = 1024 by rfl,
    show (32#u8).val = 32 by rfl, show (256#u32).val = 256 by rfl]
  split
  · split
    · split
      · exact .inl ⟨by omega, _, rfl, ⟨⟨⟨by dsimp; omega, by dsimp; omega, by dsimp; omega,
          by dsimp; omega⟩, pos⟩, rfl, count, by simpa only [value] using tallest, deepest⟩⟩
      · exact .inr ⟨by omega, rfl⟩
    · exact .inr ⟨by omega, rfl⟩
  · exact .inr ⟨by omega, rfl⟩

theorem field_exact (left : Valid a) (right : Valid b) :
    let n := a.paths.val * b.paths.val
    Checked (a.field b) (Room a b n) (Joined a b n) := by
  have small := Nat.mul_le_mul left.paths right.paths
  obtain ⟨n, mul, val⟩ := spec_imp_exists
    (UScalar.mul_spec (x := a.paths) (y := b.paths) (by scalar_tac))
  simp only [Limits.field, mul, bind_tc_ok, ← val]
  exact checked left.toBounded right n (val ▸ Nat.mul_pos left.positive right.positive)

/-- info: 'Anna.Limits.field_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms field_exact

theorem case_exact (left : Bounded a) (right : Valid b) :
    let n := a.paths.val + b.paths.val
    Checked (a.case b) (Room a b n) (Joined a b n) := by
  have small := Nat.add_le_add left.paths right.paths
  obtain ⟨n, add, val⟩ := spec_imp_exists
    (UScalar.add_spec (x := a.paths) (y := b.paths) (by scalar_tac))
  simp only [Limits.case, add, bind_tc_ok, ← val]
  exact checked left right n (by have := right.positive; omega)

/-- info: 'Anna.Limits.case_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms case_exact

def FitsFrame (b : Limits) : Prop :=
  b.nodes.val < 1024 ∧ b.wrappers.val < 32 ∧ b.depth.val < 16

structure Framed (b c : Limits) : Prop where
  valid : Valid c
  paths : c.paths = b.paths
  nodes : c.nodes.val = b.nodes.val + 1
  wrappers : c.wrappers.val = b.wrappers.val + 1
  depth : c.depth.val = b.depth.val + 1

/-- Adding either kind of frame uses one node, one wrapper and one
    length level. It preserves every child path. -/
theorem frame_exact (child : Valid b) :
    Checked b.frame (FitsFrame b) (Framed b) := by
  have leaf := initial.2.1
  have check := checked leaf.toBounded child b.paths child.positive
  have fits : Room Limits.LEAF b b.paths.val ↔
      b.nodes.val < 1024 ∧ b.wrappers.val < 32 := by
    have := child.paths
    rw [Room, initial.1]
    change 1 + b.nodes.val ≤ 1024 ∧ _ ∧ _ ↔ _
    omega
  simp only [Limits.frame, FitsFrame]
  rcases check with ⟨room, a, run, good⟩ | ⟨bad, fail⟩
  · obtain ⟨nodes, high⟩ := fits.mp room
    obtain ⟨valid, paths, count, wr, dep⟩ := good
    rw [initial.1] at count wr dep
    change a.nodes.val = 1 + b.nodes.val at count
    change a.wrappers.val = max 0 (b.wrappers.val + 1) at wr
    change a.depth.val = max 0 b.depth.val at dep
    have := valid.depth
    obtain ⟨depth, add, val⟩ := spec_imp_exists
      (UScalar.add_spec (x := a.depth) (y := 1#u8) (by scalar_tac))
    change depth.val = a.depth.val + 1 at val
    simp only [run, add, bind_tc_ok, massert, UScalar.le_equiv, show (16#u8).val = 16 by rfl]
    split
    · exact .inl ⟨by omega, _, rfl, ⟨⟨⟨by dsimp; omega, valid.wrappers, valid.paths, valid.nodes⟩,
        valid.positive⟩, (UScalar.eq_equiv _ _).mpr paths, by dsimp; omega,
        by dsimp; omega, by dsimp; omega⟩⟩
    · exact .inr ⟨by omega, rfl⟩
  · rw [fits] at bad
    rw [fail]
    exact .inr ⟨by omega, rfl⟩

/-- info: 'Anna.Limits.frame_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms frame_exact

end Anna.Limits
