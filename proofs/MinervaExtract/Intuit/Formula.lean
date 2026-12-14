import Intuit.Memory
import MinervaOrder.IntuitionisticProgram

/-! Successful raw formula validation supplies typed earlier-operand instructions. -/

namespace Intuit.Formula

open Aeneas Aeneas.Std Result ControlFlow WP
open intuit
open MinervaOrder.Intuitionistic.Finite

def NodeValid (atoms position : ℕ) : formula.Node → Prop
  | .Atom a => a.val < atoms
  | .Bottom | .Top => True
  | .And a b | .Or a b | .Imp a b => a.val < position ∧ b.val < position

def Valid (atoms : ℕ) (nodes : Slice formula.Node) : Prop :=
  ∀ i : Fin nodes.val.length, NodeValid atoms i.val nodes.val[i.val]

def instruction {atoms position : ℕ} (node : formula.Node) (valid : NodeValid atoms position node) :
    MinervaOrder.Intuitionistic.Finite.Instruction (Fin atoms) position :=
  match node with
  | .Atom a => .atom ⟨a.val, valid⟩
  | .Bottom => .bot
  | .Top => .top
  | .And a b => .and ⟨a.val, valid.1⟩ ⟨b.val, valid.2⟩
  | .Or a b => .or ⟨a.val, valid.1⟩ ⟨b.val, valid.2⟩
  | .Imp a b => .imp ⟨a.val, valid.1⟩ ⟨b.val, valid.2⟩

def program {atoms : ℕ} (nodes : Slice formula.Node) (valid : Valid atoms nodes) :
    (k : ℕ) → k ≤ nodes.val.length → MinervaOrder.Intuitionistic.Finite.Program (Fin atoms) k
  | 0, _ => .nil
  | k + 1, h => .snoc (program nodes valid k (by omega))
      (instruction nodes.val[k] (valid ⟨k, by omega⟩))

theorem check_node (atoms position : Std.Usize) (node : formula.Node) :
    ∃ r, formula.Formula.check_node atoms node position = ok r ∧
      (r = .Ok () ↔ NodeValid atoms.val position.val node) ∧
      (∀ e, r = .Err e → ∃ d, e = .Rejected d) := by
  cases node with
  | Atom a =>
    by_cases h : a ≥ atoms <;>
      simp only [formula.Formula.check_node, h, ite_true, ite_false]
    all_goals
      refine ⟨_, rfl, ?_, ?_⟩
      · simp_all [NodeValid]
      · intro e he; cases he <;> exact ⟨_, rfl⟩
  | Bottom | Top => simp [formula.Formula.check_node, NodeValid]
  | And a b | Or a b | Imp a b =>
    by_cases ha : a ≥ position <;> by_cases hb : b ≥ position <;>
      simp only [formula.Formula.check_node, formula.Formula.operand, ha, hb,
        ite_true, ite_false, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from]
    all_goals
      refine ⟨_, rfl, ?_, ?_⟩
      · simp_all [NodeValid]
      · intro e he; cases he <;> exact ⟨_, rfl⟩

theorem check (atoms : Std.Usize) (nodes : Slice formula.Node) (budget : error.Budget) :
    ∃ r, formula.Formula.check atoms nodes budget = ok r ∧
      (r = .Ok () ↔ Valid atoms.val nodes ∧ nodes.val.length ≤ budget.remaining.val) ∧
      (∀ e, r = .Err e → e = workError ∨ ∃ d, e = .Rejected d) := by
  let inv := fun p : error.Budget × Std.Usize =>
    p.2.val ≤ nodes.val.length ∧ p.1.remaining.val + p.2.val = budget.remaining.val ∧
      ∀ i : Fin nodes.val.length, i.val < p.2.val → NodeValid atoms.val i.val nodes.val[i.val]
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun p => nodes.val.length - p.2.val)
  · rintro ⟨remaining, position⟩ ⟨hi, hb, prior⟩
    dsimp at hi hb prior ⊢
    rw [formula.Formula.check_loop.body]
    by_cases hlt : position.val < nodes.val.length
    · have hlt' : position < Slice.len nodes := by simpa using hlt
      simp only [hlt', ite_true]
      obtain ⟨spent, hs, hp⟩ := spend remaining
      rw [hs]
      simp only [bind_tc_ok]
      cases spent with
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, error.Error.Insts.CoreConvertFromRefusal.from,
          spec_ok]
        refine ⟨?_, ?_⟩
        · constructor
          · intro h; cases h
          · rintro ⟨_, hbudget⟩
            have := hp.2
            omega
        · intro e' he
          cases he
          exact Or.inl (congrArg error.Error.Refused hp.1)
      | Ok rest =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
        obtain ⟨entry, he, hev⟩ := spec_imp_exists (Slice.index_usize_spec nodes position hlt)
        rw [he]
        simp only [bind_tc_ok]
        obtain ⟨checked, hc, hvalid, herror⟩ := check_node atoms position entry
        rw [hc]
        simp only [bind_tc_ok]
        cases checked with
        | Err e =>
          simp only [ bind_tc_ok,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            core.convert.FromSame.from, spec_ok]
          refine ⟨?_, ?_⟩
          · constructor
            · intro h; cases h
            · rintro ⟨valid, _⟩
              have h := hvalid.mpr (by simpa only [hev] using valid ⟨position.val, hlt⟩)
              cases h
          · intro e' he'; cases he'; exact Or.inr (herror e rfl)
        | Ok u =>
          cases u
          simp only [ bind_tc_ok]
          obtain ⟨next, hn, hnv⟩ := spec_imp_exists
            (Std.Usize.add_spec (x := position) (y := 1#usize)
              (by have := Slice.length_ineq nodes; scalar_tac))
          have hnv' : next.val = position.val + 1 := by simpa using hnv
          rw [hn]
          simp only [bind_tc_ok, spec_ok]
          dsimp only [inv]
          refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
          intro i hi'
          by_cases hprior : i.val < position.val
          · exact prior i hprior
          · have heq : i.val = position.val := by omega
            simpa only [hev, ← heq] using hvalid.mp (by trivial)
    · have hlt' : ¬position < Slice.len nodes := by simpa using hlt
      have hend : position.val = nodes.val.length := by omega
      simp only [hlt', ite_false, spec_ok]
      refine ⟨⟨fun _ => ⟨?_, by omega⟩, fun _ => by trivial⟩, ?_⟩
      · intro i; exact prior i (by omega)
      · intro e h; cases h
  · exact ⟨by simp, by simp, by simp⟩

def Ready (atoms : Std.Usize) (nodes : Slice formula.Node) (limits : error.Limits) : Prop :=
  atoms.val ≤ limits.atoms.val ∧ nodes.val.length ≤ limits.nodes.val ∧
    nodes.val.length ≠ 0 ∧ Valid atoms.val nodes ∧ nodes.val.length ≤ limits.work.val

theorem construct (atoms : Std.Usize) (nodes : Slice formula.Node) (limits : error.Limits) :
    ∃ r, formula.Formula.new atoms nodes limits = ok r ∧
      match r with
      | .Err _ => ¬Ready atoms nodes limits
      | .Ok f => f = ⟨atoms, nodes⟩ ∧ Ready atoms nodes limits := by
  rw [formula.Formula.new, error.bound]
  by_cases ha : atoms > limits.atoms
  · simp only [ha, ite_true, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, error.Error.Insts.CoreConvertFromRefusal.from]
    exact ⟨_, rfl, fun h => (by scalar_tac : ¬atoms.val ≤ limits.atoms.val) h.1⟩
  · simp only [ha, ite_false, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
    rw [error.bound]
    by_cases hn : Slice.len nodes > limits.nodes
    · simp only [hn, ite_true, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from, error.Error.Insts.CoreConvertFromRefusal.from]
      refine ⟨_, rfl, ?_⟩
      intro h
      have : nodes.val.length > limits.nodes.val := by simpa using hn
      exact (by omega : ¬nodes.val.length ≤ limits.nodes.val) h.2.1
    · simp only [hn, ite_false, bind_tc_ok,
        core.slice.Slice.is_empty, Slice.length]
      by_cases hz : nodes.val.length = 0
      · simp only [hz, decide_true, ite_true]
        exact ⟨_, rfl, fun h => h.2.2.1 hz⟩
      · simp only [hz, decide_false]
        obtain ⟨checked, hc, hv, _⟩ := check atoms nodes ⟨limits.work⟩
        rw [hc]
        simp only [bind_tc_ok]
        cases checked with
        | Err e =>
          simp only [ bind_tc_ok,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            core.convert.FromSame.from]
          refine ⟨_, rfl, ?_⟩
          intro h
          have : core.result.Result.Err e = core.result.Result.Ok () := hv.mpr ⟨h.2.2.2.1, h.2.2.2.2⟩
          cases this
        | Ok u =>
          cases u
          simp only [ bind_tc_ok]
          refine ⟨_, rfl, rfl, ?_, ?_, hz, ?_⟩
          · scalar_tac
          · simpa using (le_of_not_gt hn)
          · exact hv.mp (by trivial)

theorem program_prefix {atoms : ℕ} (nodes : Slice formula.Node) (valid : Valid atoms nodes)
    (k l : ℕ) (hk : k ≤ nodes.val.length) (hl : l ≤ nodes.val.length) (hkl : k ≤ l)
    (i : Fin k) :
    (program nodes valid l hl).formulas ⟨i.val, lt_of_lt_of_le i.isLt hkl⟩ =
      (program nodes valid k hk).formulas i := by
  induction l generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst k
    exact Fin.elim0 i
  | succ l ih =>
    by_cases he : k = l + 1
    · subst k; rfl
    · have hkl' : k ≤ l := by omega
      have hl' : l ≤ nodes.val.length := by omega
      let j : Fin l := ⟨i.val, lt_of_lt_of_le i.isLt hkl'⟩
      change (program nodes valid (l + 1) hl).formulas j.castSucc = _
      simpa only [program, Program.formulas, Fin.lastCases_castSucc] using ih k hk hl' hkl' i

theorem program_node {atoms : ℕ} (nodes : Slice formula.Node) (valid : Valid atoms nodes)
    (i : Fin nodes.val.length) :
    (program nodes valid nodes.val.length le_rfl).formulas i =
      (instruction nodes.val[i.val] (valid i)).formula (fun j : Fin i.val =>
        (program nodes valid nodes.val.length le_rfl).formulas ⟨j.val, lt_trans j.isLt i.isLt⟩) := by
  have hp := program_prefix nodes valid (i.val + 1) nodes.val.length
    (by omega) le_rfl (by omega) (Fin.last i.val)
  change (program nodes valid nodes.val.length le_rfl).formulas i = _ at hp
  rw [hp]
  simp only [program, Program.formulas, Fin.lastCases_last]
  congr 1
  funext j
  exact (program_prefix nodes valid i.val nodes.val.length (by omega) le_rfl (by omega) j).symm

theorem new_eq_ok_iff (atoms : Std.Usize) (nodes : Slice formula.Node) (limits : error.Limits)
    (f : formula.Formula) :
    formula.Formula.new atoms nodes limits = ok (.Ok f) ↔
      f = ⟨atoms, nodes⟩ ∧ Ready atoms nodes limits := by
  obtain ⟨r, hr, hp⟩ := construct atoms nodes limits
  rw [hr]
  cases r with
  | Err e =>
    constructor
    · intro h; cases h
    · intro h; exact False.elim (hp h.2)
  | Ok current =>
    constructor
    · intro h
      have he : current = f := core.result.Result.Ok.inj (Result.ok.inj h)
      exact he ▸ hp
    · rintro ⟨rfl, _⟩
      rw [hp.1]

end Intuit.Formula

/-- info: 'Intuit.Formula.check_node' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Formula.check_node

/-- info: 'Intuit.Formula.check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Formula.check

/-- info: 'Intuit.Formula.construct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Formula.construct

/-- info: 'Intuit.Formula.program_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Formula.program_prefix

/-- info: 'Intuit.Formula.program_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Formula.program_node

/-- info: 'Intuit.Formula.new_eq_ok_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Formula.new_eq_ok_iff
