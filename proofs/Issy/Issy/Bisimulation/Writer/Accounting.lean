import Issy.Bisimulation.Writer.Budget
import Issy.Bisimulation.Writer.Edges

/-! Binding inspects all supplied nodes in order. A modal charge includes every edge,
even when the evaluator would stop at the first successor. -/

namespace Issy.Bisimulation.Writer

open Aeneas Aeneas.Std Result ControlFlow WP

def Supported (labels atoms : ℕ) : Node → Prop
  | .Atom a => a.val < atoms
  | .Diamond l _ | .Box l _ => l.val < labels
  | _ => True

def nodeEdges (sys : Slice Native.Rel) : Node → ℕ
  | .Diamond l _ | .Box l _ => (sys.val[l.val]?.map edgeCount).getD 0
  | _ => 0

def requiredWork (sys : Slice Native.Rel) (worlds : Std.Usize) (w : Buffer) : ℕ :=
  w.length * worlds.val + (w.val.map (nodeEdges sys)).sum

def chargeModal (sys : Slice Native.Rel) (limit work label : Std.Usize) :
    Outcome Std.Usize :=
  if h : label.val < sys.length then
    proceed (represent .Work (work.val + edgeCount sys.val[label.val])) fun total =>
    proceed (allowance .Work total limit) fun _ => .Ok total
  else .Err (.Label label)

def charge (sys : Slice Native.Rel) (atoms limit work : Std.Usize) : Node → Outcome Std.Usize
  | .Atom a => if a.val < atoms.val then .Ok work else .Err (.Atom a)
  | .Diamond l _ | .Box l _ => chargeModal sys limit work l
  | _ => .Ok work

def charges (sys : Slice Native.Rel) (atoms limit work : Std.Usize) :
    List Node → Outcome Std.Usize
  | [] => .Ok work
  | node :: rest => proceed (charge sys atoms limit work node) fun total =>
      charges sys atoms limit total rest

private theorem modal_ok (sys : Slice Native.Rel) (limit work label total : Std.Usize) :
    chargeModal sys limit work label = .Ok total ↔ label.val < sys.length ∧
      total.val = work.val + (sys.val[label.val]?.map edgeCount).getD 0 ∧ total.val ≤ limit.val := by
  unfold chargeModal
  split
  next h =>
    simp [h, proceed_ok, represent_ok, allowance_ok]
  next h => simp [h]

private theorem charge_ok (sys : Slice Native.Rel) (atoms limit work total : Std.Usize)
    (node : Node) (fit : work.val ≤ limit.val) :
    charge sys atoms limit work node = .Ok total ↔ Supported sys.length atoms.val node ∧
      total.val = work.val + nodeEdges sys node ∧ total.val ≤ limit.val := by
  have same : work = total ↔ total.val = work.val ∧ total.val ≤ limit.val :=
    ⟨by rintro rfl; exact ⟨rfl, fit⟩, fun h => UScalar.eq_of_val_eq h.1.symm⟩
  cases node <;> simp only [charge, Supported, nodeEdges, modal_ok, Nat.add_zero,
    core.result.Result.Ok.injEq, same, true_and]
  split <;> simp_all

theorem charges_ok (sys : Slice Native.Rel) (atoms limit work total : Std.Usize)
    (nodes : List Node) (fit : work.val ≤ limit.val) :
    charges sys atoms limit work nodes = .Ok total ↔
      (∀ node ∈ nodes, Supported sys.length atoms.val node) ∧
      total.val = work.val + (nodes.map (nodeEdges sys)).sum ∧ total.val ≤ limit.val := by
  induction nodes generalizing work with
  | nil =>
    simp only [charges, core.result.Result.Ok.injEq, List.not_mem_nil, false_implies,
      implies_true, true_and, List.map_nil, List.sum_nil, Nat.add_zero]
    exact ⟨by rintro rfl; exact ⟨rfl, fit⟩, fun h => UScalar.eq_of_val_eq h.1.symm⟩
  | cons node rest ih =>
    simp only [charges, proceed_ok, charge_ok _ _ _ _ _ _ fit, List.forall_mem_cons,
      List.map_cons, List.sum_cons, ← Nat.add_assoc]
    constructor
    · rintro ⟨next, ⟨ok, eq, le⟩, tail⟩
      obtain ⟨all, sum, room⟩ := (ih next le).mp tail
      exact ⟨⟨ok, all⟩, by rw [sum, eq], room⟩
    · rintro ⟨⟨ok, all⟩, sum, room⟩
      have bound : work.val + nodeEdges sys node ≤ limit.val := by omega
      let next := Usize.ofNatCore (work.val + nodeEdges sys node) (by scalar_tac)
      have eq : next.val = work.val + nodeEdges sys node := Usize.ofNatCore_val_eq _
      have le := eq.trans_le bound
      exact ⟨next, ⟨ok, eq, le⟩, (ih next le).mpr ⟨all, by rw [sum, eq], room⟩⟩

/-- A failing scan has a first bad node. Its incoming work is the exact cost
of the preceding nodes, including occurrences shared by multiple users. -/
theorem charges_refused (sys : Slice Native.Rel) (atoms limit work : Std.Usize)
    (nodes : List Node) (fit : work.val ≤ limit.val) (e : or.error.Error) :
    charges sys atoms limit work nodes = .Err e ↔
      ∃ before node after, ∃ cost : Std.Usize, nodes = before ++ node :: after ∧
        (∀ n ∈ before, Supported sys.length atoms.val n) ∧
        cost.val = work.val + (before.map (nodeEdges sys)).sum ∧ cost.val ≤ limit.val ∧
        charge sys atoms limit cost node = .Err e := by
  have append (xs ys : List Node) (start : Std.Usize) :
      charges sys atoms limit start (xs ++ ys) =
        proceed (charges sys atoms limit start xs) (fun n => charges sys atoms limit n ys) := by
    induction xs generalizing start with
    | nil => rfl
    | cons node rest ih =>
      rw [List.cons_append, charges, charges]
      cases charge sys atoms limit start node with
      | Err => rfl
      | Ok n => exact ih n
  constructor
  · induction nodes generalizing work with
    | nil => simp [charges]
    | cons node rest ih =>
      rw [charges]
      cases h : charge sys atoms limit work node with
      | Err err =>
        intro refused
        have eq : err = e := core.result.Result.Err.inj refused
        exact ⟨[], node, rest, work, rfl, by simp, by simp, fit, eq ▸ h⟩
      | Ok total =>
        obtain ⟨supported, eq, room⟩ := (charge_ok _ _ _ _ _ _ fit).mp h
        intro refused
        obtain ⟨xs, bad, ys, cost, rfl, names, sum, bound, error⟩ := ih total room refused
        exact ⟨node :: xs, bad, ys, cost, rfl, List.forall_mem_cons.mpr ⟨supported, names⟩,
          by rw [sum, eq, List.map_cons, List.sum_cons, Nat.add_assoc], bound, error⟩
  · rintro ⟨xs, bad, ys, cost, rfl, names, sum, bound, error⟩
    have prior := (charges_ok _ _ _ _ _ _ fit).mpr ⟨names, sum, bound⟩
    rw [append, prior]
    simp only [proceed, charges, error]

private def advance (next : Std.Usize) (cost : Outcome Std.Usize) :
    ControlFlow (Std.Usize × Std.Usize) (Outcome Std.Usize) :=
  match cost with
  | .Ok work => .cont (work, next)
  | .Err err => .done (.Err err)

variable {sys : Slice Native.Rel} {worlds : Std.Usize}

private theorem charge_step (built : Constructed sys worlds) (edges atoms : Std.Usize)
    (w : Buffer) (limit work i next : Std.Usize)
    (hi : i.val < w.length) (step : i + 1#usize = ok next) :
    let f := packed sys worlds edges
    or.query.charge_nodes_loop.body f.worlds f.labels f.edges f.relations atoms w limit work i =
      ok (advance next (charge sys atoms limit work w.val[i.val])) := by
  obtain ⟨node, read, rfl⟩ := spec_imp_exists (Slice.index_usize_spec w i hi)
  have inside : i < w.len := (UScalar.lt_equiv _ _).mpr (by rwa [Slice.len_val])
  simp only [or.query.charge_nodes_loop.body, if_pos inside, read, bind_tc_ok, step]
  cases w.val[i.val] with
  | True | Not | And => rfl
  | Atom a =>
    simp only [charge, ge_iff_le, UScalar.le_equiv]
    split_ifs <;> first | rfl | omega
  | Diamond l _ | Box l _ =>
    have labels : or.frame.Frame.impl.labels (packed sys worlds edges) = ok sys.len := rfl
    simp only [charge, chargeModal, labels, bind_tc_ok, ge_iff_le, UScalar.le_equiv, Slice.len_val]
    by_cases hl : l.val < sys.length
    · obtain ⟨n, count, eq⟩ := label_edges_spec built edges l hl
      simp only [if_neg (Nat.not_le.mpr hl), dif_pos hl, count, bind_tc_ok, sum_spec, eq,
        allowance_spec]
      cases represent .Work (work.val + edgeCount sys.val[l.val]) with
      | Err => rfl
      | Ok total =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, proceed]
        cases allowance .Work total limit <;> rfl
    · rw [if_pos (Nat.le_of_not_gt hl), dif_neg hl]; rfl

private theorem charge_loop (built : Constructed sys worlds) (edges atoms : Std.Usize)
    (w : Buffer) (limit work i : Std.Usize) :
    let f := packed sys worlds edges
    or.query.charge_nodes_loop f.worlds f.labels f.edges f.relations atoms w work limit i =
      ok (charges sys atoms limit work (w.val.drop i.val)) := by
  dsimp only
  unfold or.query.charge_nodes_loop
  rw [loop.eq_1]
  dsimp only
  by_cases hi : i.val < w.length
  · have fit : w.length ≤ Usize.max := Slice.length_ineq _
    obtain ⟨next, bump, pos⟩ := spec_imp_exists
      (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
    have nextEq : next.val = i.val + 1 := by simpa using pos
    rw [charge_step built edges atoms w limit work i next hi bump,
      List.drop_eq_getElem_cons hi, charges]
    cases charge sys atoms limit work w.val[i.val] with
    | Err => rfl
    | Ok total =>
      rw [← nextEq]
      exact charge_loop built edges atoms w limit total next
  · have outside : ¬ i < w.len := by rwa [UScalar.lt_equiv, Slice.len_val]
    rw [List.drop_eq_nil_of_le (Nat.le_of_not_gt hi)]
    simp only [or.query.charge_nodes_loop.body, if_neg outside, charges]
termination_by w.length - i.val
decreasing_by omega

theorem charges_spec (built : Constructed sys worlds) (edges atoms : Std.Usize)
    (w : Buffer) (work limit : Std.Usize) :
    or.query.charge_nodes (packed sys worlds edges) atoms w work limit =
      ok (charges sys atoms limit work w.val) := by
  simpa [or.query.charge_nodes] using
    charge_loop built edges atoms w limit work 0#usize

end Issy.Bisimulation.Writer

/-- info: 'Issy.Bisimulation.Writer.charges_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Writer.charges_ok

/-- info: 'Issy.Bisimulation.Writer.charges_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Writer.charges_spec

/-- info: 'Issy.Bisimulation.Writer.charges_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Writer.charges_refused
