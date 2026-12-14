import Issy.Bisimulation.Writer.Funs

/-! Per-call limits. An unrepresentable request fails before the inclusive limit test. -/

namespace Issy.Bisimulation.Writer

open Aeneas Aeneas.Std Result or.error

abbrev Outcome (α : Type) := core.result.Result α or.error.Error

def proceed {α β : Type} (result : Outcome α) (next : α → Outcome β) : Outcome β :=
  match result with
  | .Ok value => next value
  | .Err e => .Err e

def allowance (resource : Resource) (required limit : Std.Usize) : Outcome Unit :=
  if required.val > limit.val then .Err (.Limit resource required limit) else .Ok ()

def represent (resource : Resource) (amount : ℕ) : Outcome Std.Usize :=
  if h : amount ≤ Usize.max then .Ok (Usize.ofNatCore amount (by scalar_tac))
  else .Err (.Overflow resource)

def directoryBudget (worlds labels : Std.Usize) (limits : Limits) : Outcome Std.Usize :=
  proceed (allowance .Worlds worlds limits.worlds) fun _ =>
  proceed (allowance .Labels labels limits.labels) fun _ =>
  proceed (represent .Cells (worlds.val * labels.val)) fun rows =>
  proceed (allowance .Cells rows limits.cells) fun _ => .Ok rows

def frameBudget (f : or.frame.Frame) (limits : Limits) : Outcome Unit :=
  proceed (directoryBudget f.worlds f.labels limits) fun _ =>
  allowance .Edges f.edges limits.edges

def modelBudget (m : or.frame.Model) (limits : Limits) : Outcome Unit :=
  proceed (frameBudget m.frame limits) fun _ =>
  proceed (allowance .Atoms m.atoms limits.atoms) fun _ =>
  allowance .Cells m.values.len limits.cells

theorem allowance_spec (r : Resource) (n limit : Std.Usize) :
    r.check n limit = ok (allowance r n limit) := by
  simp only [Resource.check, allowance, gt_iff_lt, UScalar.lt_equiv]
  split <;> rfl

theorem product_spec (x y : Std.Usize) :
    core.option.Option.ok_or (x.checked_mul y) (or.error.Error.Overflow .Cells) =
      ok (represent .Cells (x.val * y.val)) := by
  have spec := Usize.checked_mul_bv_spec x y
  cases h : x.checked_mul y <;> rw [h] at spec
  · rw [represent, dif_neg (Nat.not_le.mpr spec)]; rfl
  · rw [represent, dif_pos spec.1]
    exact congrArg (fun v => ok (core.result.Result.Ok v))
      (UScalar.eq_of_val_eq (spec.2.1.trans (Usize.ofNatCore_val_eq _).symm))

theorem sum_spec (x y : Std.Usize) :
    Resource.Work.add x y = ok (represent .Work (x.val + y.val)) := by
  have spec := Usize.checked_add_bv_spec x y
  simp only [Resource.add, lift, bind_tc_ok]
  cases h : x.checked_add y <;> rw [h] at spec
  · rw [represent, dif_neg (Nat.not_le.mpr spec)]; rfl
  · rw [represent, dif_pos spec.1]
    exact congrArg (fun v => ok (core.result.Result.Ok v))
      (UScalar.eq_of_val_eq (spec.2.1.trans (Usize.ofNatCore_val_eq _).symm))

private theorem directory_spec (x y : Std.Usize) (l : Limits) :
    or.frame.dimensions x y l = ok (directoryBudget x y l) := by
  simp only [or.frame.dimensions, allowance_spec, lift, product_spec, directoryBudget, bind_tc_ok]
  cases allowance .Worlds x l.worlds <;> try rfl
  cases allowance .Labels y l.labels <;> try rfl
  cases represent .Cells (x.val * y.val) with
  | Err => rfl
  | Ok rows =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, proceed]
    cases allowance .Cells rows l.cells <;> rfl

private theorem frame_spec (f : or.frame.Frame) (l : Limits) :
    or.frame.Frame.check f l = ok (frameBudget f l) := by
  simp only [or.frame.Frame.check, directory_spec, allowance_spec, frameBudget, bind_tc_ok]
  cases directoryBudget f.worlds f.labels l <;> rfl

theorem model_spec (m : or.frame.Model) (l : Limits) :
    or.frame.Model.check m l = ok (modelBudget m l) := by
  simp only [or.frame.Model.check, frame_spec, allowance_spec, modelBudget, bind_tc_ok]
  cases frameBudget m.frame l <;> try rfl
  cases allowance .Atoms m.atoms l.atoms <;> rfl

theorem proceed_ok {α β : Type} (result : Outcome α) (next : α → Outcome β) (b : β) :
    proceed result next = .Ok b ↔ ∃ a, result = .Ok a ∧ next a = .Ok b := by
  cases result <;> simp [proceed]

theorem allowance_ok (r : Resource) (n l : Std.Usize) (u : Unit) :
    allowance r n l = .Ok u ↔ n.val ≤ l.val := by
  cases u
  unfold allowance
  split <;> simp_all

theorem represent_ok (r : Resource) (n : ℕ) (v : Std.Usize) :
    represent r n = .Ok v ↔ v.val = n := by
  unfold represent
  split
  · rw [core.result.Result.Ok.injEq]
    exact ⟨fun h => h ▸ Usize.ofNatCore_val_eq _,
      fun h => UScalar.eq_of_val_eq ((Usize.ofNatCore_val_eq _).trans h.symm)⟩
  · have : v.val ≤ Usize.max := by scalar_tac
    exact iff_of_false (by simp) (by omega)

theorem model_ok (m : or.frame.Model) (l : Limits) :
    modelBudget m l = .Ok () ↔
      m.frame.worlds.val ≤ l.worlds.val ∧ m.frame.labels.val ≤ l.labels.val ∧
      m.frame.worlds.val * m.frame.labels.val ≤ l.cells.val ∧ m.frame.edges.val ≤ l.edges.val ∧
      m.atoms.val ≤ l.atoms.val ∧ m.values.length ≤ l.cells.val := by
  simp only [modelBudget, frameBudget, directoryBudget, proceed_ok, allowance_ok,
    represent_ok, Slice.len_val, exists_const, core.result.Result.Ok.injEq]
  constructor
  · rintro ⟨⟨rows, ⟨hw, hl, x, eq, fit, rfl⟩, he⟩, ha, hv⟩
    exact ⟨hw, hl, eq ▸ fit, he, ha, hv⟩
  · rintro ⟨hw, hl, fit, he, ha, hv⟩
    let rows := Usize.ofNatCore (m.frame.worlds.val * m.frame.labels.val) (by scalar_tac)
    exact ⟨⟨rows, ⟨hw, hl, rows, Usize.ofNatCore_val_eq _, by simpa [rows] using fit, rfl⟩, he⟩, ha, hv⟩

end Issy.Bisimulation.Writer

/-- info: 'Issy.Bisimulation.Writer.allowance_spec' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Writer.allowance_spec

/-- info: 'Issy.Bisimulation.Writer.product_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Writer.product_spec

/-- info: 'Issy.Bisimulation.Writer.sum_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Writer.sum_spec

/-- info: 'Issy.Bisimulation.Writer.model_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Writer.model_spec

/-- info: 'Issy.Bisimulation.Writer.proceed_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Writer.proceed_ok

/-- info: 'Issy.Bisimulation.Writer.allowance_ok' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Writer.allowance_ok

/-- info: 'Issy.Bisimulation.Writer.represent_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Writer.represent_ok

/-- info: 'Issy.Bisimulation.Writer.model_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Writer.model_ok
