import Intuit.Row

/-! Completed table prefixes implement the typed formula program. -/

namespace Intuit.Table

open Aeneas Aeneas.Std Result ControlFlow WP
open intuit
open MinervaOrder.Intuitionistic.Finite

abbrev values (M : model.Model) (valid : Intuit.Model.Valid M) (nodes : Slice formula.Node)
    (hn : Intuit.Formula.Valid M.atoms.val nodes) : Fin nodes.val.length → Fin M.frame.worlds.val → Bool :=
  (Intuit.Formula.program nodes hn nodes.val.length le_rfl).evaluate (Intuit.Model.semantic M valid)

theorem meaning_node (M : model.Model) (valid : Intuit.Model.Valid M) (nodes : Slice formula.Node)
    (hn : Intuit.Formula.Valid M.atoms.val nodes) (i : Fin nodes.val.length)
    (w : Fin M.frame.worlds.val) :
    Row.meaning M valid i.val nodes.val[i.val] (hn i)
      (fun j => values M valid nodes hn ⟨j.val, lt_trans j.isLt i.isLt⟩) w = values M valid nodes hn i w := by
  let P := Intuit.Formula.program nodes hn nodes.val.length le_rfl
  calc
    _ = (Intuit.Model.semantic M valid).evaluate
        ((Intuit.Formula.instruction nodes.val[i.val] (hn i)).formula
          (fun j => P.formulas ⟨j.val, lt_trans j.isLt i.isLt⟩)) w := by
      apply Instruction.evaluate_eq
      intro j v
      exact Program.evaluate_eq _ P _ v
    _ = _ := by
      rw [values, Program.evaluate_eq, Intuit.Formula.program_node nodes hn i]

def work (worlds : ℕ) (nodes : Slice formula.Node) (count : ℕ) : ℕ :=
  ((nodes.val.take count).map (fun node => 1 + worlds * Row.cellWork worlds node)).sum

theorem work_succ (worlds : ℕ) (nodes : Slice formula.Node) {i : ℕ} (hi : i < nodes.val.length) :
    work worlds nodes (i + 1) = work worlds nodes i + 1 + worlds * Row.cellWork worlds nodes.val[i] := by
  simp only [work, List.take_succ_eq_append_getElem hi, List.map_append, List.sum_append,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.add_assoc]

theorem work_mono (worlds : ℕ) (nodes : Slice formula.Node) {i j : ℕ} (h : i ≤ j) :
    work worlds nodes i ≤ work worlds nodes j := by
  induction h with
  | refl => exact le_refl _
  | @step j h ih =>
    apply le_trans ih
    simp only [work, List.take_add_one, List.map_append, List.sum_append]
    exact Nat.le_add_right _ _

def Outcome (M : model.Model) (valid : Intuit.Model.Valid M) (nodes : Slice formula.Node)
    (hn : Intuit.Formula.Valid M.atoms.val nodes) (scratch : Slice Bool) (budget : error.Budget)
    (pair : core.result.Result error.Budget error.Refusal × Slice Bool) : Prop :=
  Preserves scratch pair.2 0 (nodes.val.length * M.frame.worlds.val) ∧
    match pair.1 with
    | .Err e => e = workRefusal ∧ budget.remaining.val < work M.frame.worlds.val nodes nodes.val.length
    | .Ok remaining =>
      remaining.remaining.val + work M.frame.worlds.val nodes nodes.val.length = budget.remaining.val ∧
      ∀ i w, pair.2.val.getD (i.val * M.frame.worlds.val + w.val) false = values M valid nodes hn i w

theorem table (M : model.Model) (valid : Intuit.Model.Valid M) (F : formula.Formula)
    (hn : Intuit.Formula.Valid M.atoms.val F.nodes) (scratch : Slice Bool) (budget : error.Budget)
    (ht : F.nodes.val.length * M.frame.worlds.val ≤ scratch.val.length) :
    ∃ pair, evaluate.table M F scratch budget = ok pair ∧ Outcome M valid F.nodes hn scratch budget pair := by
  let inv := fun p : Slice Bool × error.Budget × Std.Usize =>
    p.2.2.val ≤ F.nodes.val.length ∧
      p.2.1.remaining.val + work M.frame.worlds.val F.nodes p.2.2.val = budget.remaining.val ∧
      Preserves scratch p.1 0 (F.nodes.val.length * M.frame.worlds.val) ∧
      ∀ i : Fin F.nodes.val.length, i.val < p.2.2.val → ∀ w : Fin M.frame.worlds.val,
        p.1.val.getD (i.val * M.frame.worlds.val + w.val) false = values M valid F.nodes hn i w
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun p => F.nodes.val.length - p.2.2.val)
  · rintro ⟨current, remaining, position⟩ ⟨hk, hb, hs, hrows⟩
    dsimp at hk hb hs hrows ⊢
    rw [evaluate.table_loop.body]
    by_cases hlt : position.val < F.nodes.val.length
    · have hlt' : position < Slice.len F.nodes := hlt
      simp only [hlt', ite_true]
      have hfull := work_mono M.frame.worlds.val F.nodes
        (show position.val + 1 ≤ F.nodes.val.length by omega)
      rw [work_succ _ _ hlt] at hfull
      obtain ⟨result, hr, hbudget⟩ := spend remaining
      rw [hr]
      simp only [bind_tc_ok]
      cases result with
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, spec_ok]
        exact ⟨hs, hbudget.1, by omega⟩
      | Ok rest =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
        obtain ⟨node, hread, hnode⟩ := spec_imp_exists (Slice.index_usize_spec F.nodes position hlt)
        rw [hread]
        simp only [bind_tc_ok, hnode]
        have hcapacity : (position.val + 1) * M.frame.worlds.val ≤ current.val.length := by
          rw [hs.1]
          have := Nat.mul_le_mul_right M.frame.worlds.val (show position.val + 1 ≤ F.nodes.val.length by omega)
          omega
        have hprior : Row.Prior current M.frame.worlds.val position.val
            (fun j => values M valid F.nodes hn ⟨j.val, lt_trans j.isLt hlt⟩) := by
          intro i w
          exact hrows ⟨i.val, lt_trans i.isLt hlt⟩ i.isLt w
        obtain ⟨result, updated, hrun, preserved, hrow⟩ := Row.row M valid F.nodes.val[position.val]
          position (hn ⟨position.val, hlt⟩) _ current rest hcapacity hprior
        erw [hrun]
        simp only [bind_tc_ok]
        have hpreserved : Preserves scratch updated 0 (F.nodes.val.length * M.frame.worlds.val) := by
          refine ⟨preserved.1.trans hs.1, ?_⟩
          intro queried hq
          have hle := Nat.mul_le_mul_right M.frame.worlds.val (show position.val + 1 ≤ F.nodes.val.length by omega)
          exact (preserved.2 queried (Or.inr (by omega))).trans (hs.2 queried hq)
        cases result with
        | Err e =>
          simp only [bind_tc_ok,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            core.convert.FromSame.from]
          exact ⟨hpreserved, hrow.1, by omega⟩
        | Ok after =>
          obtain ⟨next, hnext, hnval⟩ := spec_imp_exists
            (Std.Usize.add_spec (x := position) (y := 1#usize) (by scalar_tac))
          have hnval' : next.val = position.val + 1 := by simpa using hnval
          rw [hnext]
          simp only [bind_tc_ok]
          change (next.val ≤ F.nodes.val.length ∧
            after.remaining.val + work M.frame.worlds.val F.nodes next.val = budget.remaining.val ∧
            Preserves scratch updated 0 (F.nodes.val.length * M.frame.worlds.val) ∧
            ∀ i : Fin F.nodes.val.length, i.val < next.val → ∀ w : Fin M.frame.worlds.val,
              updated.val.getD (i.val * M.frame.worlds.val + w.val) false = values M valid F.nodes hn i w) ∧
            F.nodes.val.length - next.val < F.nodes.val.length - position.val
          refine ⟨⟨by omega, ?_, hpreserved, ?_⟩, by omega⟩
          · rw [hnval', work_succ _ _ hlt]
            have := hrow.1
            omega
          · intro i hi w
            by_cases earlier : i.val < position.val
            · have hindex : i.val * M.frame.worlds.val + w.val < position.val * M.frame.worlds.val := by
                have := w.isLt; nlinarith
              exact (preserved.2 _ (Or.inl hindex)).trans (hrows i earlier w)
            · have he : i = ⟨position.val, hlt⟩ := by
                apply Fin.ext
                change i.val = position.val
                omega
              subst i
              exact (hrow.2 w).trans (meaning_node M valid F.nodes hn ⟨position.val, hlt⟩ w)
    · have hlt' : ¬position < Slice.len F.nodes := hlt
      have he : position.val = F.nodes.val.length := by omega
      simp only [hlt', ite_false, spec_ok]
      exact ⟨hs, by simpa only [he] using hb, fun i w => hrows i (by omega) w⟩
  · exact ⟨by simp, by simp [work], ⟨rfl, fun _ _ => rfl⟩, by simp⟩

end Intuit.Table

/-- info: 'Intuit.Table.meaning_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Table.meaning_node

/-- info: 'Intuit.Table.work_succ' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Table.work_succ

/-- info: 'Intuit.Table.work_mono' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Table.work_mono

/-- info: 'Intuit.Table.table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Table.table
