import Anna.Funs

/-! Projection onto the next field and the budget for its suffix. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result WP
open anna.prefix

namespace Anna.Budgets

def Contains (interval : Size) (n : Nat) : Prop :=
  interval.min.val ≤ n ∧ n ≤ interval.max.val

theorem saturated (x y : Std.Usize) :
    (core.num.Usize.saturating_sub x y).val = x.val - y.val := by
  change (BitVec.ofNat UScalarTy.Usize.numBits (max 0 (x.val - y.val))).toNat = x.val - y.val
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  · omega
  · have := x.hBounds
    omega

/-- info: 'Anna.Budgets.saturated' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms saturated

/-- A field fits exactly when some tail completes the required total.
    The budget only needs to intersect the attainable totals. -/
theorem field_exact (budget field tail : Size)
    (hf : field.min.val ≤ field.max.val) (ht : tail.min.val ≤ tail.max.val)
    (hb : budget.min.val ≤ budget.max.val)
    (lo : field.min.val + tail.min.val ≤ budget.max.val)
    (hi : budget.min.val ≤ field.max.val + tail.max.val) :
    ∃ allowed, budget.field field tail = ok allowed ∧
      allowed.min.val ≤ allowed.max.val ∧
      ∀ n : Nat, Contains allowed n ↔
        Contains field n ∧ ∃ k : Nat, Contains tail k ∧ Contains budget (n + k) := by
  obtain ⟨room, hr, rv, _⟩ := spec_imp_exists
    (UScalar.sub_spec (x := budget.max) (y := tail.min) (by omega))
  rw [Size.field]
  simp only [lift, bind_tc_ok, core.cmp.max, core.cmp.min, liftFun2, hr]
  refine ⟨_, rfl, ?_, ?_⟩
  · simp only [core.cmp.impls.OrdUsize.min_val, core.cmp.impls.OrdUsize.max_val, saturated, rv]
    omega
  · intro n
    simp only [Contains, core.cmp.impls.OrdUsize.min_val, core.cmp.impls.OrdUsize.max_val,
      saturated, rv]
    constructor
    · intro h
      exact ⟨by omega, max tail.min.val (budget.min.val - n), by omega, by omega⟩
    · rintro ⟨_, k, _, _⟩
      omega

/-- Consuming an admitted size preserves exactly the feasible suffix sizes. -/
theorem after_exact (budget : Size) (used : Std.Usize)
    (okSize : used.val ≤ budget.max.val) (hb : budget.min.val ≤ budget.max.val) :
    ∃ rest, budget.after used = ok rest ∧ rest.min.val ≤ rest.max.val ∧
      ∀ n : Nat, Contains rest n ↔ Contains budget (used.val + n) := by
  obtain ⟨room, hr, rv, _⟩ := spec_imp_exists
    (UScalar.sub_spec (x := budget.max) (y := used) okSize)
  simp only [Size.after, lift, bind_tc_ok, hr]
  refine ⟨_, rfl, ?_, ?_⟩
  · rw [saturated, rv]
    omega
  · intro n
    simp only [Contains, saturated, rv]
    omega

/-- Projecting and removing the length header gives exactly the payload sizes
    compatible with a complete tail. -/
theorem payload_exact (budget field tail : Size) (header : Std.Usize)
    (hf : field.min.val ≤ field.max.val) (ht : tail.min.val ≤ tail.max.val)
    (hb : budget.min.val ≤ budget.max.val) (hh : header.val ≤ field.min.val)
    (lo : field.min.val + tail.min.val ≤ budget.max.val)
    (hi : budget.min.val ≤ field.max.val + tail.max.val) :
    ∃ allowed payload, budget.field field tail = ok allowed ∧ allowed.after header = ok payload ∧
      payload.min.val ≤ payload.max.val ∧ ∀ n : Nat, Contains payload n ↔
        Contains field (header.val + n) ∧ ∃ k : Nat, Contains tail k ∧
          Contains budget (header.val + n + k) := by
  obtain ⟨allowed, project, order, exactSizes⟩ := field_exact budget field tail hf ht hb lo hi
  have lower := ((exactSizes allowed.min.val).mp ⟨le_rfl, order⟩).1.1
  obtain ⟨payload, run, ordered, rest⟩ := after_exact allowed header (by omega) order
  exact ⟨allowed, payload, project, run, ordered, fun n => (rest n).trans (exactSizes _)⟩

/-- info: 'Anna.Budgets.field_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms field_exact

/-- info: 'Anna.Budgets.after_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms after_exact

/-- info: 'Anna.Budgets.payload_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms payload_exact

end Anna.Budgets
