import Intuit.Memory
import MinervaOrder.IntuitionisticReachability

/-! Generated mutation loops implement the in-place finite closure sweep. -/

namespace Intuit.Reachability.Closure

open Aeneas Aeneas.Std Result ControlFlow WP
open intuit
open MinervaOrder.Intuitionistic.Finite.Reachability

def Content (table : Slice Bool) (n : ℕ) (access : Fin n → Fin n → Bool) : Prop :=
  ∀ source target, table.val.getD (source.val * n + target.val) false = access source target

def cellValue (table : Slice Bool) (n source via target : ℕ) : Bool :=
  table.val.getD (source * n + target) false ||
    (table.val.getD (source * n + via) false && table.val.getD (via * n + target) false)

def CellOutcome (table : Slice Bool) (budget : error.Budget) (n source via target : ℕ) :
    ControlFlow (Slice Bool × error.Budget × Std.Usize)
      (core.result.Result error.Budget error.Refusal × Slice Bool) → Prop
  | .done (.Err e, updated) => e = workRefusal ∧ budget.remaining.val = 0 ∧ updated = table
  | .done (.Ok _, _) => False
  | .cont (updated, rest, next) => next.val = target + 1 ∧
      rest.remaining.val + 1 = budget.remaining.val ∧
      updated = table.setAtNat (source * n + target) (cellValue table n source via target)

theorem cell (worlds via source target : Std.Usize) (table : Slice Bool) (budget : error.Budget)
    (capacity : worlds.val * worlds.val ≤ table.val.length)
    (hv : via.val < worlds.val) (hs : source.val < worlds.val) (ht : target.val < worlds.val) :
    ∃ result, reachability.close_row_loop.body worlds via source table budget target = ok result ∧
      CellOutcome table budget worlds.val source.val via.val target.val result := by
  rw [reachability.close_row_loop.body]
  have ht' : target < worlds := ht
  simp only [ht', ite_true]
  obtain ⟨result, hr, spent⟩ := spend budget
  rw [hr]
  simp only [bind_tc_ok]
  cases result with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from]
    exact ⟨_, rfl, spent.1, spent.2, rfl⟩
  | Ok rest =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    have lengthBound := Slice.length_ineq table
    have leftBound : source.val * worlds.val + via.val < table.val.length := by nlinarith
    have rightBound : via.val * worlds.val + target.val < table.val.length := by nlinarith
    have cellBound : source.val * worlds.val + target.val < table.val.length := by nlinarith
    obtain ⟨base, hbase, baseValue⟩ := spec_imp_exists
      (Std.Usize.mul_spec (x := source) (y := worlds) (by scalar_tac))
    have baseValue' : base.val = source.val * worlds.val := by simpa using baseValue
    obtain ⟨left, hleft, leftValue⟩ := spec_imp_exists
      (Std.Usize.add_spec (x := base) (y := via) (by scalar_tac))
    have leftValue' : left.val = source.val * worlds.val + via.val := by simpa [baseValue'] using leftValue
    obtain ⟨index, hindex, indexValue⟩ := spec_imp_exists
      (Std.Usize.add_spec (x := base) (y := target) (by scalar_tac))
    have indexValue' : index.val = source.val * worlds.val + target.val := by simpa [baseValue'] using indexValue
    obtain ⟨next, hnext, nextValue⟩ := spec_imp_exists
      (Std.Usize.add_spec (x := target) (y := 1#usize) (by scalar_tac))
    have nextValue' : next.val = target.val + 1 := by simpa using nextValue
    simp only [hbase, hleft, bind_tc_ok, slice_index table left false (by omega), leftValue',
      matrix_index table worlds via target rightBound]
    cases first : table.val.getD (source.val * worlds.val + via.val) false <;>
      cases second : table.val.getD (via.val * worlds.val + target.val) false <;>
      cases current : table.val.getD (source.val * worlds.val + target.val) false <;>
      simp only [Bool.false_eq_true, ite_false, ite_true, bind_tc_ok, hindex,
        slice_index table index false (by omega), indexValue', current,
        slice_update table index _ (by omega), hnext]
    all_goals
      refine ⟨_, rfl, nextValue', spent, ?_⟩
      simp only [cellValue, first, second, current]
      rfl

theorem content_update (table : Slice Bool) (worlds : Std.Usize)
    (access : Fin worlds.val → Fin worlds.val → Bool) (via source target : Fin worlds.val)
    (capacity : worlds.val * worlds.val ≤ table.val.length)
    (content : Content table worlds.val (sweep access via (source.val * worlds.val + target.val))) :
    Content (table.setAtNat (source.val * worlds.val + target.val)
      (cellValue table worlds.val source.val via.val target.val)) worlds.val
        (sweep access via (source.val * worlds.val + target.val + 1)) := by
  have bound : source.val * worlds.val + target.val < table.val.length := by
    have := source.isLt; have := target.isLt; nlinarith
  have value : cellValue table worlds.val source.val via.val target.val =
      pivot (sweep access via (source.val * worlds.val + target.val)) via source target := by
    simp only [cellValue, content source target, content source via, content via target, pivot]
  intro a b
  rw [updated_value table _ _ _ bound, value, content a b]
  have same : source.val * worlds.val + target.val = a.val * worlds.val + b.val ↔
      a = source ∧ b = target := by
    constructor
    · intro equal
      have pair := index_injective source target a b equal
      exact ⟨pair.1.symm, pair.2.symm⟩
    · rintro ⟨rfl, rfl⟩; rfl
  simp only [same]
  exact congrFun (congrFun (sweep_update access via source target) a) b

def Outcome (n : ℕ) (before : Slice Bool) (budget : error.Budget) (cost : ℕ)
    (expected : Fin n → Fin n → Bool)
    (pair : core.result.Result error.Budget error.Refusal × Slice Bool) : Prop :=
  Preserves before pair.2 0 (n * n) ∧
    match pair.1 with
    | .Err e => e = workRefusal ∧ budget.remaining.val < cost
    | .Ok rest => rest.remaining.val + cost = budget.remaining.val ∧ Content pair.2 n expected

theorem row (worlds via source : Std.Usize) (table : Slice Bool) (budget : error.Budget)
    (access : Fin worlds.val → Fin worlds.val → Bool)
    (capacity : worlds.val * worlds.val ≤ table.val.length)
    (hv : via.val < worlds.val) (hs : source.val < worlds.val)
    (content : Content table worlds.val (sweep access ⟨via.val, hv⟩ (source.val * worlds.val))) :
    ∃ pair, reachability.close_row worlds via source table budget = ok pair ∧
      Outcome worlds.val table budget worlds.val
        (sweep access ⟨via.val, hv⟩ ((source.val + 1) * worlds.val)) pair := by
  let inv := fun p : Slice Bool × error.Budget × Std.Usize =>
    p.2.2.val ≤ worlds.val ∧ p.2.1.remaining.val + p.2.2.val = budget.remaining.val ∧
      Preserves table p.1 0 (worlds.val * worlds.val) ∧
      Content p.1 worlds.val (sweep access ⟨via.val, hv⟩ (source.val * worlds.val + p.2.2.val))
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun p => worlds.val - p.2.2.val)
  · rintro ⟨current, remaining, target⟩ ⟨ht, hb, preserved, contents⟩
    dsimp at ht hb preserved contents ⊢
    by_cases within : target.val < worlds.val
    · have space : worlds.val * worlds.val ≤ current.val.length := by rw [preserved.1]; exact capacity
      obtain ⟨result, run, checked⟩ := cell worlds via source target current remaining space hv hs within
      rw [run]
      simp only [spec_ok]
      cases result with
      | done pair =>
        rcases pair with ⟨result, updated⟩
        cases result with
        | Ok rest => exact False.elim checked
        | Err e =>
          rcases checked with ⟨he, empty, rfl⟩
          exact ⟨preserved, he, by omega⟩
      | cont state =>
        rcases state with ⟨updated, rest, next⟩
        rcases checked with ⟨nextValue, spent, rfl⟩
        have bound : source.val * worlds.val + target.val < current.val.length := by nlinarith
        dsimp only [inv]
        refine ⟨⟨by omega, by omega,
          preserves_update _ preserved (by omega) (by nlinarith) bound, ?_⟩, by omega⟩
        have step := content_update current worlds access ⟨via.val, hv⟩ ⟨source.val, hs⟩
          ⟨target.val, within⟩ space contents
        simpa only [nextValue, Nat.add_assoc] using step
    · rw [reachability.close_row_loop.body]
      have outside : ¬target < worlds := within
      have last : target.val = worlds.val := by omega
      simp only [outside, ite_false, spec_ok]
      refine ⟨preserved, by omega, ?_⟩
      simpa only [last, Nat.add_mul, Nat.one_mul] using contents
  · exact ⟨by simp, by simp, preserves_refl _ _ _, by simpa using content⟩

theorem via (worlds pivotWorld : Std.Usize) (table : Slice Bool) (budget : error.Budget)
    (access : Fin worlds.val → Fin worlds.val → Bool)
    (capacity : worlds.val * worlds.val ≤ table.val.length) (hv : pivotWorld.val < worlds.val)
    (content : Content table worlds.val access) :
    ∃ pair, reachability.close_via worlds pivotWorld table budget = ok pair ∧
      Outcome worlds.val table budget (worlds.val * (worlds.val + 1))
        (pivot access ⟨pivotWorld.val, hv⟩) pair := by
  let inv := fun p : Slice Bool × error.Budget × Std.Usize =>
    p.2.2.val ≤ worlds.val ∧
      p.2.1.remaining.val + p.2.2.val * (worlds.val + 1) = budget.remaining.val ∧
      Preserves table p.1 0 (worlds.val * worlds.val) ∧
      Content p.1 worlds.val (sweep access ⟨pivotWorld.val, hv⟩ (p.2.2.val * worlds.val))
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun p => worlds.val - p.2.2.val)
  · rintro ⟨current, remaining, source⟩ ⟨hs, hb, preserved, contents⟩
    dsimp at hs hb preserved contents ⊢
    rw [reachability.close_via_loop.body]
    by_cases within : source.val < worlds.val
    · have within' : source < worlds := within
      simp only [within', ite_true]
      have full := Nat.mul_le_mul_right (worlds.val + 1) (show source.val + 1 ≤ worlds.val by omega)
      simp only [Nat.add_mul, Nat.one_mul] at full
      obtain ⟨result, run, spent⟩ := spend remaining
      rw [run]
      simp only [bind_tc_ok]
      cases result with
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, spec_ok]
        exact ⟨preserved, spent.1, by omega⟩
      | Ok rest =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
        have space : worlds.val * worlds.val ≤ current.val.length := by rw [preserved.1]; exact capacity
        obtain ⟨⟨result, updated⟩, runRow, kept, checked⟩ :=
          row worlds pivotWorld source current rest access space hv within contents
        rw [runRow]
        simp only [bind_tc_ok]
        have keeps := preserves_trans preserved kept
        cases result with
        | Err e =>
          simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            core.convert.FromSame.from]
          exact ⟨keeps, checked.1, by omega⟩
        | Ok after =>
          obtain ⟨next, hn, nextValue⟩ := spec_imp_exists
            (Std.Usize.add_spec (x := source) (y := 1#usize) (by scalar_tac))
          have nextValue' : next.val = source.val + 1 := by simpa using nextValue
          rw [hn]
          simp only [bind_tc_ok]
          change (next.val ≤ worlds.val ∧
            after.remaining.val + next.val * (worlds.val + 1) = budget.remaining.val ∧
            Preserves table updated 0 (worlds.val * worlds.val) ∧
            Content updated worlds.val (sweep access ⟨pivotWorld.val, hv⟩ (next.val * worlds.val))) ∧
            worlds.val - next.val < worlds.val - source.val
          refine ⟨⟨by omega, ?_, keeps, ?_⟩, by omega⟩
          · rw [nextValue', Nat.add_mul, Nat.one_mul]
            have cost := checked.1
            omega
          · simpa only [nextValue'] using checked.2
    · have outside : ¬source < worlds := within
      have last : source.val = worlds.val := by omega
      simp only [outside, ite_false, spec_ok]
      exact ⟨preserved, by simpa only [last] using hb,
        by simpa only [last, sweep_complete] using contents⟩
  · exact ⟨by simp, by simp, preserves_refl _ _ _, by simpa [sweep_zero] using content⟩

def work (worlds : ℕ) : ℕ := worlds * (1 + worlds * (worlds + 1))

theorem close (worlds : Std.Usize) (table : Slice Bool) (budget : error.Budget)
    (edges : Fin worlds.val → Fin worlds.val → Bool)
    (capacity : worlds.val * worlds.val ≤ table.val.length)
    (content : Content table worlds.val (stage edges 0)) :
    ∃ pair, reachability.close worlds table budget = ok pair ∧
      Outcome worlds.val table budget (work worlds.val) (stage edges worlds.val) pair := by
  let inv := fun p : Slice Bool × error.Budget × Std.Usize =>
    p.2.2.val ≤ worlds.val ∧
      p.2.1.remaining.val + p.2.2.val * (1 + worlds.val * (worlds.val + 1)) = budget.remaining.val ∧
      Preserves table p.1 0 (worlds.val * worlds.val) ∧
      Content p.1 worlds.val (stage edges p.2.2.val)
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun p => worlds.val - p.2.2.val)
  · rintro ⟨current, remaining, pivotWorld⟩ ⟨hv, hb, preserved, contents⟩
    dsimp at hv hb preserved contents ⊢
    rw [reachability.close_loop.body]
    by_cases within : pivotWorld.val < worlds.val
    · have within' : pivotWorld < worlds := within
      simp only [within', ite_true]
      have full := Nat.mul_le_mul_right (1 + worlds.val * (worlds.val + 1))
        (show pivotWorld.val + 1 ≤ worlds.val by omega)
      simp only [Nat.add_mul, Nat.one_mul] at full
      obtain ⟨result, run, spent⟩ := spend remaining
      rw [run]
      simp only [bind_tc_ok]
      cases result with
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, spec_ok]
        exact ⟨preserved, spent.1, by dsimp [work]; omega⟩
      | Ok rest =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
        have space : worlds.val * worlds.val ≤ current.val.length := by rw [preserved.1]; exact capacity
        obtain ⟨⟨result, updated⟩, runVia, kept, checked⟩ :=
          via worlds pivotWorld current rest (stage edges pivotWorld.val) space within contents
        rw [runVia]
        simp only [bind_tc_ok]
        have keeps := preserves_trans preserved kept
        cases result with
        | Err e =>
          simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            core.convert.FromSame.from]
          exact ⟨keeps, checked.1, by dsimp [work]; omega⟩
        | Ok after =>
          obtain ⟨next, hn, nextValue⟩ := spec_imp_exists
            (Std.Usize.add_spec (x := pivotWorld) (y := 1#usize) (by scalar_tac))
          have nextValue' : next.val = pivotWorld.val + 1 := by simpa using nextValue
          rw [hn]
          simp only [bind_tc_ok]
          change (next.val ≤ worlds.val ∧
            after.remaining.val + next.val * (1 + worlds.val * (worlds.val + 1)) = budget.remaining.val ∧
            Preserves table updated 0 (worlds.val * worlds.val) ∧
            Content updated worlds.val (stage edges next.val)) ∧
            worlds.val - next.val < worlds.val - pivotWorld.val
          refine ⟨⟨by omega, ?_, keeps, ?_⟩, by omega⟩
          · rw [nextValue', Nat.add_mul, Nat.one_mul]
            have cost := checked.1
            omega
          · simpa only [nextValue', stage, within, _root_.dite_true] using checked.2
    · have outside : ¬pivotWorld < worlds := within
      have last : pivotWorld.val = worlds.val := by omega
      simp only [outside, ite_false, spec_ok]
      exact ⟨preserved, by simpa only [last, work] using hb, by simpa only [last] using contents⟩
  · exact ⟨by simp, by simp, preserves_refl _ _ _, content⟩

end Intuit.Reachability.Closure

/-- info: 'Intuit.Reachability.Closure.cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Reachability.Closure.cell

/-- info: 'Intuit.Reachability.Closure.content_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Reachability.Closure.content_update

/-- info: 'Intuit.Reachability.Closure.row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Reachability.Closure.row

/-- info: 'Intuit.Reachability.Closure.via' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Reachability.Closure.via

/-- info: 'Intuit.Reachability.Closure.close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Reachability.Closure.close
