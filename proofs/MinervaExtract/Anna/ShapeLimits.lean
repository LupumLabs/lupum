import Anna.Limits

/-! A record reuses its widest child's budget. Alternatives add theirs.
    A zero budget is possible only before the first alternative. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result WP
open anna.shape_summary
open Anna.Limits (Checked)

namespace Anna.ShapeLimits

abbrev Cost := anna.shape_summary.Limits

structure Bounded (a : Cost) : Prop where
  depth : a.depth.val ≤ 127
  wrappers : a.wrappers.val ≤ 255
  fanout : a.fanout.val ≤ 256

structure Valid (a : Cost) : Prop extends Bounded a where
  positive : 0 < a.fanout.val

def leaf : Cost := ⟨0#u32, 0#u32, 1#u32⟩
def empty : Cost := ⟨0#u32, 0#u32, 0#u32⟩

theorem initial :
    anna.shape_summary.Limits.LEAF = leaf ∧ Valid leaf ∧
    anna.shape_summary.Limits.alternatives = ok empty ∧ Bounded empty := by
  unfold anna.shape_summary.Limits.alternatives anna.shape_summary.Limits.LEAF leaf empty
  exact ⟨rfl, ⟨⟨by decide, by decide, by decide⟩, by decide⟩, rfl, ⟨by decide, by decide, by decide⟩⟩

/-- info: 'Anna.ShapeLimits.initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms initial

variable {a b : Cost}

private theorem maximum (x y : Std.U32) :
    ∃ z, higher x y = ok z ∧ z.val = max x.val y.val := by
  simp only [higher, gt_iff_lt, UScalar.lt_equiv]
  split <;> exact ⟨_, rfl, by omega⟩

structure Joined (a b : Cost) (n : Nat) (out : Cost) : Prop where
  valid : Valid out
  depth : out.depth.val = max a.depth.val b.depth.val
  wrappers : out.wrappers.val = max a.wrappers.val b.wrappers.val
  fanout : out.fanout.val = n

private theorem join (left : Bounded a) (right : Valid b) (n : Std.U32)
    (pos : 0 < n.val) (cap : n.val ≤ 256) :
    ∃ out, a.include b n = ok out ∧ Joined a b n.val out := by
  obtain ⟨d, high, hd⟩ := maximum a.depth b.depth
  obtain ⟨w, wide, hw⟩ := maximum a.wrappers b.wrappers
  simp only [anna.shape_summary.Limits.include, high, wide, bind_tc_ok]
  refine ⟨_, rfl, ⟨⟨⟨?_, ?_, cap⟩, pos⟩, hd, hw, rfl⟩⟩
  · exact hd ▸ max_le left.depth right.depth
  · exact hw ▸ max_le left.wrappers right.wrappers

theorem field_exact (left : Bounded a) (right : Valid b) :
    ∃ out, a.field b = ok out ∧ Joined a b (max a.fanout.val b.fanout.val) out := by
  obtain ⟨n, high, val⟩ := maximum a.fanout b.fanout
  simp only [anna.shape_summary.Limits.field, high, bind_tc_ok, ← val]
  exact join left right n (by have := right.positive; omega)
    (by rw [val]; exact max_le left.fanout right.fanout)

/-- info: 'Anna.ShapeLimits.field_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms field_exact

theorem variant_exact (left : Bounded a) (right : Valid b) :
    let n := a.fanout.val + b.fanout.val
    Checked (a.variant b) (n ≤ 256) (Joined a b n) := by
  have small := Nat.add_le_add left.fanout right.fanout
  obtain ⟨n, add, val⟩ := spec_imp_exists
    (UScalar.add_spec (x := a.fanout) (y := b.fanout) (by scalar_tac))
  simp only [anna.shape_summary.Limits.variant, add, bind_tc_ok, massert, MAX_FANOUT,
    UScalar.le_equiv, show (256#u32).val = 256 by rfl, ← val]
  split
  · rename_i fit
    exact .inl ⟨fit, join left right n (by have := right.positive; omega) fit⟩
  · exact .inr ⟨by assumption, rfl⟩

/-- info: 'Anna.ShapeLimits.variant_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms variant_exact

def Room (a : Cost) := 0 < a.fanout.val ∧ a.wrappers.val < 255

structure Wrapped (a : Cost) (levels : Nat) (out : Cost) : Prop where
  valid : Valid out
  depth : out.depth.val = a.depth.val + levels
  wrappers : out.wrappers.val = a.wrappers.val + 1
  fanout : out.fanout = a.fanout

theorem wrap_exact (h : Bounded a) : Checked a.wrap (Room a) (Wrapped a 0) := by
  obtain ⟨w, inc, step⟩ := spec_imp_exists
    (UScalar.add_spec (x := a.wrappers) (y := 1#u32) (by have := h.wrappers; scalar_tac))
  change w.val = a.wrappers.val + 1 at step
  simp only [anna.shape_summary.Limits.wrap, massert, MAX_WRAPPERS, UScalar.lt_equiv,
    bne_iff_ne, ne_eq, UScalar.eq_equiv, show (255#u32).val = 255 by rfl, show (0#u32).val = 0 by rfl,
    inc, bind_tc_ok, Room]
  split
  · split
    · exact .inl ⟨by omega, _, rfl, ⟨⟨⟨h.depth, by dsimp; omega, h.fanout⟩, by dsimp; omega⟩,
        rfl, step, rfl⟩⟩
    · exact .inr ⟨by omega, rfl⟩
  · exact .inr ⟨by omega, rfl⟩

/-- info: 'Anna.ShapeLimits.wrap_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms wrap_exact

theorem container_exact (h : Bounded a) :
    Checked a.container (a.depth.val < 127 ∧ Room a) (Wrapped a 1) := by
  obtain ⟨d, inc, step⟩ := spec_imp_exists
    (UScalar.add_spec (x := a.depth) (y := 1#u32) (by have := h.depth; scalar_tac))
  change d.val = a.depth.val + 1 at step
  simp only [anna.shape_summary.Limits.container, massert, anna.json.MAX_DEPTH,
    UScalar.lt_equiv, show (127#u32).val = 127 by rfl, inc, bind_tc_ok]
  split
  · rename_i fit
    rcases wrap_exact h with ⟨yes, out, run, good, _, height, cost⟩ | ⟨bad, fail⟩
    · rw [run]
      exact .inl ⟨⟨fit, yes⟩, _, rfl, ⟨⟨⟨by dsimp; omega, good.wrappers, good.fanout⟩,
        good.positive⟩, step, height, cost⟩⟩
    · rw [fail]
      exact .inr ⟨fun h => bad h.2, rfl⟩
  · rename_i full
    exact .inr ⟨fun h => full h.1, rfl⟩

/-- info: 'Anna.ShapeLimits.container_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms container_exact

/-- In declaration order, the record takes maxima and the union adds fanout. -/
def extend (union : Bool) (start : Cost) : List Cost → Result Cost
  | [] => ok start
  | x :: xs => do
    let next ← if union then start.variant x else start.field x
    extend union next xs

def height (read : Cost → Nat) (xs : List Cost) := (xs.map read).foldr max 0

def weight (union : Bool) (xs : List Cost) :=
  if union then (xs.map fun x => x.fanout.val).sum else height (fun x => x.fanout.val) xs

def total (union : Bool) (start : Cost) (xs : List Cost) :=
  if union then start.fanout.val + weight true xs else max start.fanout.val (weight false xs)

structure Folded (union : Bool) (start : Cost) (xs : List Cost) (out : Cost) : Prop where
  bounded : Bounded out
  depth : out.depth.val = max start.depth.val (height (fun x => x.depth.val) xs)
  wrappers : out.wrappers.val = max start.wrappers.val (height (fun x => x.wrappers.val) xs)
  fanout : out.fanout.val = total union start xs

theorem extend_exact (union : Bool) {xs : List Cost} (start : Bounded a)
    (children : ∀ x ∈ xs, Valid x) :
    Checked (extend union a xs) (total union a xs ≤ 256) (Folded union a xs) := by
  induction xs generalizing a with
  | nil =>
    have eq : total union a [] = a.fanout.val := by cases union <;> simp [total, weight, height]
    exact .inl ⟨eq.symm ▸ start.fanout, a, rfl, ⟨start, by simp [height], by simp [height], eq.symm⟩⟩
  | cons x xs ih =>
    obtain ⟨valid, rest⟩ := List.forall_mem_cons.mp children
    have next : Checked (if union then a.variant x else a.field x)
        (total union a [x] ≤ 256) (Joined a x (total union a [x])) := by
      cases union with
      | true => simpa [total, weight] using variant_exact start valid
      | false =>
        simp only [total, weight, height, Bool.false_eq_true, ite_false, List.map_singleton,
          List.foldr_cons, List.foldr_nil, Nat.max_zero]
        exact .inl ⟨max_le start.fanout valid.fanout, field_exact start valid⟩
    rw [extend]
    rcases next with ⟨_, n, run, good, depth, wrappers, fanout⟩ | ⟨bad, fail⟩
    · rw [run]
      have sum : total union a (x :: xs) = total union n xs := by
        cases union <;> simp [total, weight, height, fanout, Nat.add_assoc, max_assoc]
      rw [sum]
      rcases ih good.toBounded rest with ⟨yes, out, ok, h, d, w, count⟩ | ⟨no, failed⟩
      · refine .inl ⟨yes, out, ok, ⟨h, ?_, ?_, count.trans sum.symm⟩⟩
        · simp [d, depth, height, max_assoc]
        · simp [w, wrappers, height, max_assoc]
      · exact .inr ⟨no, failed⟩
    · rw [fail]
      refine .inr ⟨?_, rfl⟩
      cases union <;> simp [total, weight, height] at * <;> omega

/-- info: 'Anna.ShapeLimits.extend_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms extend_exact

theorem height_mem {xs : List Cost} {x : Cost} (read : Cost → Nat) (mem : x ∈ xs) :
    read x ≤ height read xs := by
  induction xs with
  | nil => cases mem
  | cons a xs ih =>
    change read x ≤ max (read a) (height read xs)
    rcases List.mem_cons.mp mem with rfl | later
    · exact le_max_left _ _
    · exact (ih later).trans (le_max_right _ _)

/-- info: 'Anna.ShapeLimits.height_mem' depends on axioms: [propext] -/
#guard_msgs in
#print axioms height_mem

end Anna.ShapeLimits
