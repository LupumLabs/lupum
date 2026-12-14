import Intuit.Funs

/-! Bounds for the generated row-major accesses and owned work counter. -/

namespace Intuit

open Aeneas Aeneas.Std Result ControlFlow WP
open intuit

def workRefusal : error.Refusal := .Budget .Work

def workError : error.Error := .Refused workRefusal

theorem slice_index {α : Type} (s : Slice α) (i : Std.Usize) (fallback : α)
    (hi : i.val < s.val.length) :
    Slice.index_usize s i = ok (s.val.getD i.val fallback) := by
  obtain ⟨v, hv, he⟩ := spec_imp_exists (Slice.index_usize_spec s i hi)
  rw [hv, he]
  simp [List.getD, hi]

theorem slice_update {α : Type} (s : Slice α) (i : Std.Usize) (value : α)
    (hi : i.val < s.val.length) :
    Slice.update s i value = ok (s.setAtNat i.val value) := by
  obtain ⟨updated, hu, he⟩ := spec_imp_exists (Slice.update_spec s i value hi)
  simp only [hu, he, Slice.set]

theorem spend (budget : error.Budget) :
    ∃ r, error.Budget.spend budget = ok r ∧
      match r with
      | .Err e => e = workRefusal ∧ budget.remaining.val = 0
      | .Ok rest => rest.remaining.val + 1 = budget.remaining.val := by
  rw [error.Budget.spend]
  by_cases hz : budget.remaining = 0#usize
  · simp only [hz, ite_true]
    exact ⟨_, rfl, rfl, by simp⟩
  · simp only [hz, ite_false]
    obtain ⟨rest, hr, hv⟩ := spec_imp_exists
      (Std.Usize.sub_spec (x := budget.remaining) (y := 1#usize) (by scalar_tac))
    rw [hr]
    simp only [bind_tc_ok]
    refine ⟨_, rfl, ?_⟩
    have hv' : rest.val = budget.remaining.val - 1 := by simpa using hv.1
    have hz' : budget.remaining.val ≠ 0 := by simpa using hz
    dsimp
    omega

theorem product (left right maximum : Std.Usize) :
    ∃ r, error.product left right maximum = ok r ∧
      match r with
      | .Err _ => maximum.val < left.val * right.val
      | .Ok cells => cells.val = left.val * right.val ∧ cells.val ≤ maximum.val := by
  have hm := Std.Usize.checked_mul_bv_spec left right
  rw [error.product]
  cases he : Std.Usize.checked_mul left right with
  | none =>
    simp only [he] at hm
    simp only [lift, bind_tc_ok]
    exact ⟨_, rfl, by scalar_tac⟩
  | some cells =>
    simp only [he] at hm
    simp only [lift, bind_tc_ok, error.bound]
    by_cases hc : cells > maximum
    · simp only [hc, ite_true, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from]
      exact ⟨_, rfl, by scalar_tac⟩
    · simp only [hc, ite_false, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
      exact ⟨_, rfl, hm.2.1, le_of_not_gt hc⟩

theorem matrix_index (s : Slice Bool) (width row col : Std.Usize)
    (h : row.val * width.val + col.val < s.val.length) :
    (do let base ← row * width; let i ← base + col; Slice.index_usize s i) =
      ok (s.val.getD (row.val * width.val + col.val) false) := by
  have hlen := Slice.length_ineq s
  obtain ⟨base, hb, hbv⟩ := spec_imp_exists
    (Std.Usize.mul_spec (x := row) (y := width) (by scalar_tac))
  obtain ⟨i, hi, hiv⟩ := spec_imp_exists
    (Std.Usize.add_spec (x := base) (y := col) (by scalar_tac))
  have hbv' : base.val = row.val * width.val := by simpa using hbv
  have hiv' : i.val = row.val * width.val + col.val := by simpa [hbv'] using hiv
  have hi' : i.val < s.val.length := by omega
  simp only [hb, hi, bind_tc_ok, slice_index s i false hi', hiv']

theorem matrix_index_bind {α : Type} (s : Slice Bool) (width row col : Std.Usize)
    (h : row.val * width.val + col.val < s.val.length) (next : Bool → Result α) :
    (do let base ← row * width; let i ← base + col; let b ← Slice.index_usize s i; next b) =
      next (s.val.getD (row.val * width.val + col.val) false) := by
  have hm := congrArg (fun r => r >>= next) (matrix_index s width row col h)
  simpa only [bind_assoc, bind_tc_ok] using hm

theorem matrix_update (s : Slice Bool) (width row col : Std.Usize) (value : Bool)
    (h : row.val * width.val + col.val < s.val.length) :
    (do let base ← row * width; let i ← base + col; Slice.update s i value) =
      ok (s.setAtNat (row.val * width.val + col.val) value) := by
  have hlen := Slice.length_ineq s
  obtain ⟨base, hb, hbv⟩ := spec_imp_exists
    (Std.Usize.mul_spec (x := row) (y := width) (by scalar_tac))
  obtain ⟨i, hi, hiv⟩ := spec_imp_exists
    (Std.Usize.add_spec (x := base) (y := col) (by scalar_tac))
  have hbv' : base.val = row.val * width.val := by simpa using hbv
  have hiv' : i.val = row.val * width.val + col.val := by simpa [hbv'] using hiv
  have hi' : i.val < s.val.length := by omega
  simp only [hb, hi, bind_tc_ok, slice_update s i value hi', hiv']

theorem matrix_update_bind {α : Type} (s : Slice Bool) (width row col : Std.Usize)
    (value : Bool) (h : row.val * width.val + col.val < s.val.length)
    (next : Slice Bool → Result α) :
    (do let base ← row * width; let i ← base + col; let updated ← Slice.update s i value; next updated) =
      next (s.setAtNat (row.val * width.val + col.val) value) := by
  have hm := congrArg (fun r => r >>= next) (matrix_update s width row col value h)
  simpa only [bind_assoc, bind_tc_ok] using hm

theorem updated_value (s : Slice Bool) (index queried : ℕ) (value : Bool)
    (h : index < s.val.length) :
    (s.setAtNat index value).val.getD queried false =
      if index = queried then value else s.val.getD queried false := by
  simp only [Slice.setAtNat, List.getD, List.getElem?_set, h, ite_true]
  split <;> simp_all

theorem relates (F : frame.Frame) (w v : Std.Usize)
    (hshape : F.access.val.length = F.worlds.val * F.worlds.val)
    (hw : w.val < F.worlds.val) (hv : v.val < F.worlds.val) :
    frame.Frame.relates F w v =
      ok (F.access.val.getD (w.val * F.worlds.val + v.val) false) := by
  apply matrix_index
  rw [hshape]
  nlinarith

theorem atom_value (M : model.Model) (w a : Std.Usize)
    (hshape : M.values.val.length = M.frame.worlds.val * M.atoms.val)
    (hw : w.val < M.frame.worlds.val) (ha : a.val < M.atoms.val) :
    model.Model.value M w a = ok (M.values.val.getD (w.val * M.atoms.val + a.val) false) := by
  apply matrix_index
  rw [hshape]
  nlinarith

def Preserves (before after : Slice Bool) (start stop : ℕ) : Prop :=
  after.val.length = before.val.length ∧ ∀ i, i < start ∨ stop ≤ i →
    after.val.getD i false = before.val.getD i false

theorem preserves_refl (s : Slice Bool) (start stop : ℕ) : Preserves s s start stop :=
  ⟨rfl, fun _ _ => rfl⟩

theorem preserves_trans {before middle after : Slice Bool} {start stop : ℕ}
    (first : Preserves before middle start stop) (second : Preserves middle after start stop) :
    Preserves before after start stop :=
  ⟨second.1.trans first.1, fun i hi => (second.2 i hi).trans (first.2 i hi)⟩

theorem preserves_update {before current : Slice Bool} {start stop index : ℕ}
    (value : Bool) (preserved : Preserves before current start stop)
    (hstart : start ≤ index) (hstop : index < stop) (hbound : index < current.val.length) :
    Preserves before (current.setAtNat index value) start stop := by
  refine ⟨by simpa only [Slice.setAtNat, List.length_set] using preserved.1, ?_⟩
  intro queried hq
  rw [updated_value current index queried value hbound, if_neg (by omega)]
  exact preserved.2 queried hq

end Intuit

/-- info: 'Intuit.spend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.spend

/-- info: 'Intuit.matrix_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.matrix_index

/-- info: 'Intuit.matrix_index_bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.matrix_index_bind

/-- info: 'Intuit.relates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.relates

/-- info: 'Intuit.atom_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.atom_value

/-- info: 'Intuit.product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.product

/-- info: 'Intuit.matrix_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.matrix_update

/-- info: 'Intuit.matrix_update_bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.matrix_update_bind

/-- info: 'Intuit.updated_value' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.updated_value

/-- info: 'Intuit.preserves_update' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.preserves_update

/-- info: 'Intuit.slice_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.slice_index

/-- info: 'Intuit.slice_update' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.slice_update

/-- info: 'Intuit.preserves_refl' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.preserves_refl

/-- info: 'Intuit.preserves_trans' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.preserves_trans
