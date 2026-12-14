import Intuit.Rows
import Intuit.Frame
import MinervaOrder.IntuitionisticReachability

/-! Generated cone scanning over one row-bound accessibility table. -/

namespace Intuit.Reachability

open Aeneas Aeneas.Std Result ControlFlow WP
open intuit

def Shape (R : reachability.Reachability) : Prop :=
  R.rows.prefixes.val.length = R.frame.worlds.val ∧
    R.frame.access.val.length = R.frame.worlds.val * R.frame.worlds.val

def ClosedAt (R : reachability.Reachability) (world future : ℕ) : Prop :=
  Intuit.Frame.access R.frame world future = true →
    (Intuit.Rows.header R.rows future).exhausted = true

def Closed (R : reachability.Reachability) (world : ℕ) : Prop :=
  ∀ future, future < R.frame.worlds.val → ClosedAt R world future

private theorem forall_succ (P : ℕ → Prop) (n : ℕ) :
    (∀ j, j < n + 1 → P j) ↔ (∀ j, j < n → P j) ∧ P n := by
  constructor
  · exact fun h => ⟨fun j hj => h j (by omega), h n (by omega)⟩
  · rintro ⟨h, last⟩ j hj
    by_cases prior : j < n
    · exact h j prior
    · have same : j = n := by omega
      exact same ▸ last

theorem cone_closed (R : reachability.Reachability) (shape : Shape R)
    (world : Std.Usize) (hw : world.val < R.frame.worlds.val) (budget : error.Budget) :
    ∃ r, reachability.cone_closed R world budget = ok r ∧
      match r with
      | .Err e => e = workRefusal ∧ budget.remaining.val < R.frame.worlds.val
      | .Ok closed => R.frame.worlds.val ≤ budget.remaining.val ∧
          (closed = true ↔ Closed R world.val) := by
  let inv := fun p : error.Budget × Bool × Std.Usize =>
    p.2.2.val ≤ R.frame.worlds.val ∧
      p.1.remaining.val + p.2.2.val = budget.remaining.val ∧
      (p.2.1 = true ↔ ∀ j, j < p.2.2.val → ClosedAt R world.val j)
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun p => R.frame.worlds.val - p.2.2.val)
  · rintro ⟨remaining, closed, future⟩ ⟨hi, hb, ht⟩
    dsimp at hi hb ht ⊢
    rw [reachability.cone_closed_loop.body]
    simp only [rows.Rows.worlds, bind_tc_ok]
    by_cases hlt : future.val < R.frame.worlds.val
    · have hlt' : future < Slice.len R.rows.prefixes := by
        change future.val < R.rows.prefixes.val.length
        rw [shape.1]
        exact hlt
      simp only [hlt', ite_true]
      obtain ⟨result, hr, spent⟩ := spend remaining
      rw [hr]
      simp only [bind_tc_ok]
      cases result with
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, spec_ok]
        exact ⟨spent.1, by omega⟩
      | Ok rest =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
        rw [relates R.frame world future shape.2 hw hlt]
        simp only [bind_tc_ok]
        obtain ⟨next, hn, hnv⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := future) (y := 1#usize) (by scalar_tac))
        have hnv' : next.val = future.val + 1 := by simpa using hnv
        cases access : Intuit.Frame.access R.frame world.val future.val <;>
          simp only [Intuit.Frame.access] at access
        · simp only [access, Bool.false_eq_true, ite_false, bind_tc_ok, hn, spec_ok]
          dsimp only [inv]
          refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
          rw [hnv', forall_succ]
          have atFuture : ClosedAt R world.val future.val := by
            intro reached
            exact False.elim (Bool.false_ne_true (access.symm.trans reached))
          simpa only [atFuture, and_true] using ht
        · simp only [access, ite_true, rows.Rows.impl.prefixes, bind_tc_ok]
          rw [slice_index R.rows.prefixes future ⟨0#usize, false⟩ (by rw [shape.1]; exact hlt)]
          simp only [bind_tc_ok]
          cases exhausted : (Intuit.Rows.header R.rows future.val).exhausted <;>
            simp only [Intuit.Rows.header] at exhausted
          · simp only [Bool.false_eq_true, ite_false, bind_tc_ok, hn, spec_ok]
            dsimp only [inv]
            refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
            rw [hnv', forall_succ]
            have pending : ¬ClosedAt R world.val future.val := by
              intro h
              exact Bool.false_ne_true (exhausted.symm.trans (h access))
            simp only [pending, and_false, Bool.false_eq_true]
          · simp only [ite_true, bind_tc_ok, hn, spec_ok]
            dsimp only [inv]
            refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
            rw [hnv', forall_succ]
            have atFuture : ClosedAt R world.val future.val := fun _ => exhausted
            simpa only [atFuture, and_true] using ht
    · have hlt' : ¬future < Slice.len R.rows.prefixes := by
        change ¬future.val < R.rows.prefixes.val.length
        rwa [shape.1]
      have same : future.val = R.frame.worlds.val := by omega
      simp only [hlt', ite_false, spec_ok]
      exact ⟨by omega, by simpa [Closed, same] using ht⟩
  · exact ⟨by simp, by simp, by simp⟩

def Ready (R : reachability.Reachability) (world : Std.Usize) (limits : error.Limits) : Prop :=
  world.val < R.frame.worlds.val ∧ R.frame.worlds.val ≤ limits.worlds.val ∧
    R.rows.entries.val.length ≤ limits.cells.val ∧
    R.frame.access.val.length ≤ limits.cells.val ∧ R.frame.worlds.val ≤ limits.work.val

def Outcome (R : reachability.Reachability) (world : Std.Usize) (limits : error.Limits) :
    core.result.Result (Option reachability.ClosedCone) error.Error → Prop
  | .Err _ => ¬Ready R world limits
  | .Ok none => Ready R world limits ∧ ¬Closed R world.val
  | .Ok (some cone) => Ready R world limits ∧ cone.reachability = R ∧
      cone.world = world ∧ Closed R world.val

theorem closed_cone (R : reachability.Reachability) (shape : Shape R)
    (world : Std.Usize) (limits : error.Limits) :
    ∃ r, reachability.Reachability.closed_cone R world limits = ok r ∧
      Outcome R world limits r := by
  rw [reachability.Reachability.closed_cone]
  simp only [rows.Rows.worlds, bind_tc_ok]
  by_cases badWorld : world ≥ Slice.len R.rows.prefixes
  · simp only [badWorld, ite_true, core.convert.IntoFrom.into,
      error.Error.Insts.CoreConvertFromRejection.from, bind_tc_ok]
    refine ⟨_, rfl, fun ready => ?_⟩
    have hw := ready.1
    change R.rows.prefixes.val.length ≤ world.val at badWorld
    rw [shape.1] at badWorld
    omega
  · simp only [badWorld, ite_false, error.bound]
    by_cases badWorlds : Slice.len R.rows.prefixes > limits.worlds
    · simp only [badWorlds, ite_true, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        error.Error.Insts.CoreConvertFromRefusal.from]
      refine ⟨_, rfl, fun ready => ?_⟩
      have hw := ready.2.1
      change limits.worlds.val < R.rows.prefixes.val.length at badWorlds
      rw [shape.1] at badWorlds
      omega
    · simp only [badWorlds, ite_false, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
        rows.Rows.impl.entries]
      by_cases badSlots : Slice.len R.rows.entries > limits.cells
      · simp only [badSlots, ite_true, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          error.Error.Insts.CoreConvertFromRefusal.from]
        exact ⟨_, rfl, fun ready => (Nat.not_le_of_gt badSlots) ready.2.2.1⟩
      · simp only [badSlots, ite_false, bind_tc_ok, frame.Frame.accessibility]
        by_cases badCells : Slice.len R.frame.access > limits.cells
        · simp only [badCells, ite_true, bind_tc_ok,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            error.Error.Insts.CoreConvertFromRefusal.from]
          exact ⟨_, rfl, fun ready => (Nat.not_le_of_gt badCells) ready.2.2.2.1⟩
        · simp only [badCells, ite_false, bind_tc_ok]
          have hw : world.val < R.frame.worlds.val := by
            have := Nat.lt_of_not_ge badWorld
            simpa only [Slice.len_val, shape.1] using this
          have capacity : R.frame.worlds.val ≤ limits.worlds.val := by
            have := Nat.le_of_not_gt badWorlds
            simpa only [Slice.len_val, shape.1] using this
          obtain ⟨result, run, checked⟩ := cone_closed R shape world hw ⟨limits.work⟩
          rw [run]
          simp only [bind_tc_ok]
          cases result with
          | Err e =>
            simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              error.Error.Insts.CoreConvertFromRefusal.from]
            exact ⟨_, rfl, fun ready => (Nat.not_le_of_gt checked.2) ready.2.2.2.2⟩
          | Ok closed =>
            have ready : Ready R world limits :=
              ⟨hw, capacity, Nat.le_of_not_gt badSlots, Nat.le_of_not_gt badCells, checked.1⟩
            cases closed with
            | false =>
              exact ⟨_, rfl, ready, fun h => Bool.false_ne_true (checked.2.mpr h)⟩
            | true =>
              exact ⟨_, rfl, ready, rfl, rfl, checked.2.mp rfl⟩

theorem closed_cone_some_iff (R : reachability.Reachability) (shape : Shape R)
    (world : Std.Usize) (limits : error.Limits) (cone : reachability.ClosedCone) :
    reachability.Reachability.closed_cone R world limits = ok (.Ok (some cone)) ↔
      Ready R world limits ∧ cone.reachability = R ∧ cone.world = world ∧ Closed R world.val := by
  obtain ⟨result, run, checked⟩ := closed_cone R shape world limits
  rw [run]
  cases result with
  | Err e =>
    constructor
    · intro impossible; cases impossible
    · intro ready; exact False.elim (checked ready.1)
  | Ok found =>
    cases found with
    | none =>
      constructor
      · intro impossible; cases impossible
      · intro ready; exact False.elim (checked.2 ready.2.2.2)
    | some current =>
      constructor
      · intro same
        cases same
        exact checked
      · rintro ⟨_, subject, worldEq, _⟩
        have equal : current = cone := by
          cases current
          cases cone
          simp_all only [Outcome]
        rw [equal]

end Intuit.Reachability

/-- info: 'Intuit.Reachability.cone_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Reachability.cone_closed

/-- info: 'Intuit.Reachability.closed_cone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Reachability.closed_cone

/-- info: 'Intuit.Reachability.closed_cone_some_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Reachability.closed_cone_some_iff
