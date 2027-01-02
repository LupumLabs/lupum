import Anna.Routes

/-! Keep unbounded lengths in the specification. The implementation
    saturates at usize::MAX internally, then caps at the slice limit. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result WP
open anna.common Anna.Routes

namespace Anna.Overlap

structure Best where
  shared : Nat
  whole : Option Nat

def Best.same (n : Nat) : Best := ⟨n, some n⟩
def Best.different (n : Nat) : Best := ⟨n, none⟩

def Best.union (x y : Best) : Best :=
  ⟨max x.shared y.shared, max x.whole y.whole⟩

def Best.seq (x y : Best) : Best :=
  match x.whole with
  | none => x
  | some n => ⟨max x.shared (n + y.shared), y.whole.map (n + ·)⟩

def Best.shift (x : Best) (n : Nat) : Best :=
  ⟨n + x.shared, x.whole.map (n + ·)⟩

def sat (n : Nat) : Nat := min (UScalar.max .Usize) n

def Stores (c : Common) (x : Best) : Prop :=
  c.«prefix».val = sat x.shared ∧ c.whole.map UScalar.val = x.whole.map sat

theorem sat_val (n : Std.Usize) : sat n.val = n.val :=
  min_eq_right (by scalar_tac)

/-- info: 'Anna.Overlap.sat_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms sat_val

theorem add {a b : Std.Usize} {m n : Nat} (x : a.val = sat m) (y : b.val = sat n) :
    (core.num.Usize.saturating_add a b).val = sat (m + n) := by
  change (BitVec.ofNat UScalarTy.Usize.numBits
    (min (UScalar.max .Usize) (a.val + b.val))).toNat = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  · unfold sat at *
    omega
  · rw [UScalar.max]
    have : 0 < 2 ^ UScalarTy.Usize.numBits := by positivity
    omega

/-- info: 'Anna.Overlap.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms add

private theorem longer_exact {a b : Std.Usize} {m n : Nat} (x : a.val = sat m) (y : b.val = sat n) :
    ∃ k, longer a b = ok k ∧ k.val = sat (max m n) := by
  simp only [longer, UScalar.lt_equiv]
  unfold sat at *
  split <;> exact ⟨_, rfl, by omega⟩

theorem equal_exact {n : Std.Usize} {length : Nat} (size : n.val = sat length) :
    ∃ c, Common.equal n = ok c ∧ Stores c (.same length) :=
  ⟨_, rfl, size, congrArg some size⟩

/-- info: 'Anna.Overlap.equal_exact' depends on axioms: [propext] -/
#guard_msgs in
#print axioms equal_exact

theorem diverge_exact {n : Std.Usize} {length : Nat} (size : n.val = sat length) :
    ∃ c, Common.diverge n = ok c ∧ Stores c (.different length) :=
  ⟨_, rfl, size, rfl⟩

/-- info: 'Anna.Overlap.diverge_exact' depends on axioms: [propext] -/
#guard_msgs in
#print axioms diverge_exact

theorem or_exact {a b : Common} {x y : Best} (first : Stores a x) (second : Stores b y) :
    ∃ c, a.or b = ok c ∧ Stores c (x.union y) := by
  obtain ⟨i, run, size⟩ := longer_exact first.1 second.1
  have one := first.2
  have two := second.2
  simp only [Common.or, Stores, Best.union, run]
  cases ax : x.whole <;> cases av : a.whole <;>
    simp only [ax, av, Option.map, Option.some.injEq, reduceCtorEq] at one ⊢
  all_goals
    cases by_ : y.whole <;> cases bv : b.whole <;>
      simp only [by_, bv, Option.map, Option.some.injEq, reduceCtorEq, bind_tc_ok] at two ⊢
  · exact ⟨_, rfl, size, rfl⟩
  · exact ⟨_, rfl, size, congrArg some two⟩
  · exact ⟨_, rfl, size, congrArg some one⟩
  · obtain ⟨j, longerRun, whole⟩ := longer_exact one two
    simp only [longerRun, bind_tc_ok]
    exact ⟨_, rfl, size, congrArg some whole⟩

/-- info: 'Anna.Overlap.or_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms or_exact

/-- A longer divergent prefix competes with, but cannot be extended
    like, a shorter common whole. -/
theorem then_exact {a b : Common} {x y : Best} (first : Stores a x) (second : Stores b y) :
    ∃ c, a.then b = ok c ∧ Stores c (x.seq y) := by
  have one := first.2
  cases ax : x.whole <;> cases av : a.whole <;>
    simp only [ax, av, Option.map, Option.some.injEq, reduceCtorEq] at one
  · exact ⟨a, by simp [Common.then, av], by simpa [Best.seq, ax] using first⟩
  obtain ⟨i, run, size⟩ := longer_exact first.1 (add one second.1)
  simp only [Common.then, av, lift, bind_tc_ok, run, Best.seq, ax, Stores]
  have two := second.2
  cases by_ : y.whole <;> cases bv : b.whole <;>
    simp only [by_, bv, Option.map, Option.some.injEq, reduceCtorEq] at two ⊢
  · exact ⟨_, rfl, size, rfl⟩
  · exact ⟨_, rfl, size, congrArg some (add one two)⟩

/-- info: 'Anna.Overlap.then_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms then_exact

theorem prepend_exact {a : Common} {x : Best} {n : Std.Usize} {length : Nat}
    (first : Stores a x) (size : n.val = sat length) :
    ∃ c, a.prepend n = ok c ∧ Stores c (x.shift length) := by
  obtain ⟨p, eq, hi⟩ := equal_exact size
  obtain ⟨c, run, good⟩ := then_exact hi first
  refine ⟨_, by simp only [Common.prepend, eq, bind_tc_ok]; exact run, ?_⟩
  simpa [Best.seq, Best.same, Best.shift] using good

/-- info: 'Anna.Overlap.prepend_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prepend_exact

theorem capped_exact {a : Common} {x : Best} (h : Stores a x) :
    ∃ k, a.capped = ok k ∧ k.val = min sliceMax.val x.shared := by
  obtain ⟨k, run, size⟩ := spec_imp_exists
    (core.cmp.Ord.min.trait_default_Usize.spec a.«prefix» sliceMax)
  have limit : sliceMax.val ≤ UScalar.max .Usize := by scalar_tac
  have h' := h.1
  unfold sat at h'
  have len : k.val = min a.«prefix».val sliceMax.val := by simp [size]
  exact ⟨k, by simp only [Common.capped, lift, bind_tc_ok]; exact run, by omega⟩

/-- info: 'Anna.Overlap.capped_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms capped_exact

end Anna.Overlap
