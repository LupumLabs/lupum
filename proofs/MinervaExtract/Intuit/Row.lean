import Intuit.Formula
import Intuit.Model
import Intuit.Implication

/-! A generated row reads completed operands and writes only its own cells. -/

namespace Intuit.Row

open Aeneas Aeneas.Std Result ControlFlow WP
open intuit
open MinervaOrder.Intuitionistic.Finite

abbrev cellWork (worlds : ℕ) : formula.Node → ℕ
  | .Imp _ _ => worlds + 1
  | _ => 1

abbrev meaning (M : model.Model) (valid : Intuit.Model.Valid M) (position : ℕ)
    (node : formula.Node) (hn : Intuit.Formula.NodeValid M.atoms.val position node)
    (prior : Fin position → Fin M.frame.worlds.val → Bool) : Fin M.frame.worlds.val → Bool :=
  (Intuit.Formula.instruction node hn).evaluate (Intuit.Model.semantic M valid) prior

def Prior (table : Slice Bool) (worlds position : ℕ)
    (values : Fin position → Fin worlds → Bool) : Prop :=
  ∀ i w, table.val.getD (i.val * worlds + w.val) false = values i w

def Step (node : formula.Node) (table : Slice Bool) (budget : error.Budget)
    (position worlds world : ℕ) (value : Bool) :
    ControlFlow (formula.Node × Slice Bool × error.Budget × Std.Usize)
      (core.result.Result error.Budget error.Refusal × Slice Bool) → Prop
  | .done (.Err e, updated) =>
      e = workRefusal ∧ budget.remaining.val < cellWork worlds node ∧ updated = table
  | .done (.Ok _, _) => False
  | .cont (nextNode, updated, remaining, nextWorld) =>
      nextNode = node ∧ nextWorld.val = world + 1 ∧
        remaining.remaining.val + cellWork worlds node = budget.remaining.val ∧
        updated = table.setAtNat (position * worlds + world) value

theorem cell (M : model.Model) (valid : Intuit.Model.Valid M) (node : formula.Node)
    (position world : Std.Usize) (hn : Intuit.Formula.NodeValid M.atoms.val position.val node)
    (prior : Fin position.val → Fin M.frame.worlds.val → Bool)
    (table : Slice Bool) (budget : error.Budget)
    (ht : (position.val + 1) * M.frame.worlds.val ≤ table.val.length)
    (hw : world.val < M.frame.worlds.val) (hp : Prior table M.frame.worlds.val position.val prior) :
    ∃ r, evaluate.row_loop.body M.frame.worlds M.frame.access M.atoms M.values position node
      table budget world = ok r ∧ Step node table budget position.val M.frame.worlds.val world.val
        (meaning M valid position.val node hn prior ⟨world.val, hw⟩) r := by
  rw [evaluate.row_loop.body]
  have hw' : world < M.frame.worlds := hw
  simp only [hw', ite_true]
  obtain ⟨result, hr, hb⟩ := spend budget
  rw [hr]
  simp only [bind_tc_ok]
  cases result with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from]
    refine ⟨_, rfl, hb.1, ?_, rfl⟩
    cases node <;> simp only [cellWork] <;> omega
  | Ok rest =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    obtain ⟨next, hnext, hnval⟩ := spec_imp_exists
      (Std.Usize.add_spec (x := world) (y := 1#usize) (by scalar_tac))
    have hnval' : next.val = world.val + 1 := by simpa using hnval
    have hwrite : position.val * M.frame.worlds.val + world.val < table.val.length := by nlinarith
    cases node with
    | Atom atom =>
      simp only [atom_value M world atom valid.2.1 hw hn]
      simp only [bind_tc_ok, matrix_update_bind table M.frame.worlds position world _ hwrite,
        hnext, bind_tc_ok]
      exact ⟨_, rfl, rfl, hnval', hb, rfl⟩
    | Bottom =>
      simp only [matrix_update_bind table M.frame.worlds position world _ hwrite,
        hnext, bind_tc_ok]
      exact ⟨_, rfl, rfl, hnval', hb, rfl⟩
    | Top =>
      simp only [matrix_update_bind table M.frame.worlds position world _ hwrite,
        hnext, bind_tc_ok]
      exact ⟨_, rfl, rfl, hnval', hb, rfl⟩
    | And left right =>
      have hl : left.val * M.frame.worlds.val + world.val < table.val.length := by
        have := hn.1; nlinarith
      have hr : right.val * M.frame.worlds.val + world.val < table.val.length := by
        have := hn.2; nlinarith
      simp only [matrix_index_bind table M.frame.worlds left world hl,
        matrix_index table M.frame.worlds right world hr]
      have hlv := hp ⟨left.val, hn.1⟩ ⟨world.val, hw⟩
      have hrv := hp ⟨right.val, hn.2⟩ ⟨world.val, hw⟩
      cases hv : table.val.getD (left.val * M.frame.worlds.val + world.val) false <;>
        simp only [Bool.false_eq_true, ite_false, ite_true, bind_tc_ok,
          matrix_update_bind table M.frame.worlds position world _ hwrite, hnext, bind_tc_ok]
      all_goals
        refine ⟨_, rfl, rfl, hnval', hb, ?_⟩
        simp only [meaning, Intuit.Formula.instruction, Instruction.evaluate]
        simp only [← hlv, ← hrv, hv, Bool.false_and, Bool.true_and]
    | Or left right =>
      have hl : left.val * M.frame.worlds.val + world.val < table.val.length := by
        have := hn.1; nlinarith
      have hr : right.val * M.frame.worlds.val + world.val < table.val.length := by
        have := hn.2; nlinarith
      simp only [matrix_index_bind table M.frame.worlds left world hl,
        matrix_index table M.frame.worlds right world hr]
      have hlv := hp ⟨left.val, hn.1⟩ ⟨world.val, hw⟩
      have hrv := hp ⟨right.val, hn.2⟩ ⟨world.val, hw⟩
      cases hv : table.val.getD (left.val * M.frame.worlds.val + world.val) false <;>
        simp only [Bool.false_eq_true, ite_false, ite_true, bind_tc_ok,
          matrix_update_bind table M.frame.worlds position world _ hwrite, hnext, bind_tc_ok]
      all_goals
        refine ⟨_, rfl, rfl, hnval', hb, ?_⟩
        simp only [meaning, Intuit.Formula.instruction, Instruction.evaluate]
        simp only [← hlv, ← hrv, hv, Bool.false_or, Bool.true_or]
    | Imp left right =>
      have hl : (left.val + 1) * M.frame.worlds.val ≤ table.val.length := by
        have := hn.1; nlinarith
      have hr : (right.val + 1) * M.frame.worlds.val ≤ table.val.length := by
        have := hn.2; nlinarith
      obtain ⟨result, hrun, hi⟩ := implication M table world left right rest valid.1.1 hw hl hr
      simp only [hrun, bind_tc_ok]
      cases result with
      | Err e =>
        simp only [bind_tc_ok,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from]
        exact ⟨_, rfl, hi.1, by dsimp [cellWork]; omega, rfl⟩
      | Ok pair =>
        rcases pair with ⟨forced, remaining⟩
        simp only [bind_tc_ok,
          matrix_update_bind table M.frame.worlds position world _ hwrite, hnext, bind_tc_ok]
        refine ⟨_, rfl, rfl, hnval', ?_, ?_⟩
        · dsimp only [cellWork]
          omega
        · congr 1
          apply Bool.eq_iff_iff.mpr
          rw [hi.2]
          simp only [meaning, Intuit.Formula.instruction, Instruction.evaluate, futureImp_iff]
          constructor
          · intro h v
            have hv := h v.val v.isLt
            simpa only [implicationAt, Intuit.Frame.semantic,
              hp ⟨left.val, hn.1⟩ v, hp ⟨right.val, hn.2⟩ v] using hv
          · intro h v hv
            simpa only [implicationAt, Intuit.Frame.semantic,
              hp ⟨left.val, hn.1⟩ ⟨v, hv⟩, hp ⟨right.val, hn.2⟩ ⟨v, hv⟩] using h ⟨v, hv⟩

theorem row (M : model.Model) (valid : Intuit.Model.Valid M) (node : formula.Node)
    (position : Std.Usize) (hn : Intuit.Formula.NodeValid M.atoms.val position.val node)
    (prior : Fin position.val → Fin M.frame.worlds.val → Bool)
    (table : Slice Bool) (budget : error.Budget)
    (ht : (position.val + 1) * M.frame.worlds.val ≤ table.val.length)
    (hp : Prior table M.frame.worlds.val position.val prior) :
    ∃ result updated, evaluate.row M node position table budget = ok (result, updated) ∧
      Preserves table updated (position.val * M.frame.worlds.val) ((position.val + 1) * M.frame.worlds.val) ∧
      match result with
      | .Err e => e = workRefusal ∧ budget.remaining.val < M.frame.worlds.val * cellWork M.frame.worlds.val node
      | .Ok remaining =>
        remaining.remaining.val + M.frame.worlds.val * cellWork M.frame.worlds.val node = budget.remaining.val ∧
        ∀ w : Fin M.frame.worlds.val, updated.val.getD (position.val * M.frame.worlds.val + w.val) false =
          meaning M valid position.val node hn prior w := by
  let inv := fun p : formula.Node × Slice Bool × error.Budget × Std.Usize =>
    p.1 = node ∧ p.2.2.2.val ≤ M.frame.worlds.val ∧
      p.2.2.1.remaining.val + p.2.2.2.val * cellWork M.frame.worlds.val node = budget.remaining.val ∧
      Preserves table p.2.1 (position.val * M.frame.worlds.val) ((position.val + 1) * M.frame.worlds.val) ∧
      ∀ w : Fin M.frame.worlds.val, w.val < p.2.2.2.val →
        p.2.1.val.getD (position.val * M.frame.worlds.val + w.val) false =
          meaning M valid position.val node hn prior w
  suffices h : ∃ pair, evaluate.row M node position table budget = ok pair ∧
      Preserves table pair.2 (position.val * M.frame.worlds.val) ((position.val + 1) * M.frame.worlds.val) ∧
      (match pair.1 with
      | .Err e => e = workRefusal ∧ budget.remaining.val < M.frame.worlds.val * cellWork M.frame.worlds.val node
      | .Ok remaining =>
        remaining.remaining.val + M.frame.worlds.val * cellWork M.frame.worlds.val node = budget.remaining.val ∧
        ∀ w : Fin M.frame.worlds.val, pair.2.val.getD (position.val * M.frame.worlds.val + w.val) false =
          meaning M valid position.val node hn prior w) by
    obtain ⟨⟨result, updated⟩, hr, hp⟩ := h
    exact ⟨result, updated, hr, hp⟩
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun p => M.frame.worlds.val - p.2.2.2.val)
  · rintro ⟨nextNode, current, remaining, world⟩ ⟨same, hw, hb, hs, hrow⟩
    dsimp only at same
    subst nextNode
    dsimp at hw hb hs hrow ⊢
    by_cases hlt : world.val < M.frame.worlds.val
    · have hcapacity : (position.val + 1) * M.frame.worlds.val ≤ current.val.length := by
        rw [hs.1]; exact ht
      have hprior : Prior current M.frame.worlds.val position.val prior := by
        intro i w
        have hindex : i.val * M.frame.worlds.val + w.val < position.val * M.frame.worlds.val := by
          have := i.isLt; have := w.isLt; nlinarith
        exact (hs.2 _ (Or.inl hindex)).trans (hp i w)
      obtain ⟨result, hr, hstep⟩ := cell M valid node position world hn prior current remaining
        hcapacity hlt hprior
      rw [hr]
      simp only [spec_ok]
      cases result with
      | done pair =>
        rcases pair with ⟨result, updated⟩
        cases result with
        | Ok rest => exact False.elim hstep
        | Err e =>
          rcases hstep with ⟨he, hcost, rfl⟩
          refine ⟨hs, he, ?_⟩
          have hm := Nat.mul_le_mul_right (cellWork M.frame.worlds.val node)
            (show world.val + 1 ≤ M.frame.worlds.val by omega)
          simp only [Nat.add_mul, Nat.one_mul] at hm
          omega
      | cont state =>
        rcases state with ⟨nextNode, updated, rest, nextWorld⟩
        rcases hstep with ⟨same, hnext, hcost, rfl⟩
        subst nextNode
        dsimp only [inv]
        have hwrite : position.val * M.frame.worlds.val + world.val < current.val.length := by nlinarith
        refine ⟨⟨rfl, by omega, ?_, preserves_update _ hs (by omega) (by nlinarith) hwrite, ?_⟩, by omega⟩
        · rw [hnext, Nat.add_mul, Nat.one_mul]
          omega
        · intro w hw
          rw [updated_value _ _ _ _ hwrite]
          by_cases he : world.val = w.val
          · simp only [he, ite_true]
          · rw [if_neg (by omega)]
            exact hrow w (by omega)
    · rw [evaluate.row_loop.body]
      have hlt' : ¬world < M.frame.worlds := hlt
      have he : world.val = M.frame.worlds.val := by omega
      simp only [hlt', ite_false, spec_ok]
      exact ⟨hs, by simpa only [he] using hb, fun w => hrow w (by omega)⟩
  · exact ⟨rfl, by simp, by simp, ⟨rfl, fun _ _ => rfl⟩, by simp⟩

end Intuit.Row

/-- info: 'Intuit.Row.cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Row.cell

/-- info: 'Intuit.Row.row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Row.row
