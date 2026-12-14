import Intuit.Formula

/-! Generated query construction binds the subject and its checked scratch size. -/

namespace Intuit.Query

open Aeneas Aeneas.Std Result
open intuit

structure Subject (M : model.Model) (F : formula.Formula) (w : Std.Usize) : Prop where
  vocabulary : F.atoms = M.atoms
  nodes : Intuit.Formula.Valid M.atoms.val F.nodes
  nonempty : F.nodes.val.length ≠ 0
  world : w.val < M.frame.worlds.val

structure Valid (Q : query.Query) : Prop where
  subject : Subject Q.model Q.formula Q.world
  cells : Q.cells.val = Q.formula.nodes.val.length * Q.model.frame.worlds.val

def Ready (M : model.Model) (F : formula.Formula) (w : Std.Usize) : Prop :=
  F.atoms = M.atoms ∧ w.val < M.frame.worlds.val ∧
    F.nodes.val.length * M.frame.worlds.val ≤ core.num.Usize.MAX.val

def Matches (M : model.Model) (F : formula.Formula) (w : Std.Usize) (Q : query.Query) : Prop :=
  Q.model = M ∧ Q.formula = F ∧ Q.world = w ∧
    Q.cells.val = F.nodes.val.length * M.frame.worlds.val

theorem construct (M : model.Model) (F : formula.Formula) (w : Std.Usize) :
    ∃ r, query.Model.query M F w = ok r ∧
      match r with
      | .Err _ => ¬Ready M F w
      | .Ok Q => Matches M F w Q ∧ Ready M F w := by
  rw [query.Model.query]
  by_cases vocabulary : F.atoms = M.atoms
  case neg =>
    have hne : (F.atoms != M.atoms) = true := by simpa using vocabulary
    simp only [hne, ite_true]
    exact ⟨_, rfl, fun ready => vocabulary ready.1⟩
  simp only [vocabulary, bne_self_eq_false, Bool.false_eq_true, ite_false]
  by_cases world : w.val < M.frame.worlds.val
  case neg =>
    have outside : w ≥ M.frame.worlds := le_of_not_gt world
    simp only [outside, ite_true]
    exact ⟨_, rfl, fun ready => world ready.2.1⟩
  have inside : ¬w ≥ M.frame.worlds := by scalar_tac
  simp only [inside, ite_false]
  obtain ⟨r, hr, size⟩ := product (Slice.len F.nodes) M.frame.worlds core.num.Usize.MAX
  rw [hr]
  simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      error.Error.Insts.CoreConvertFromRefusal.from,
      bind_tc_ok]
    refine ⟨_, rfl, ?_⟩
    intro ready
    have exceeds : core.num.Usize.MAX.val < F.nodes.val.length * M.frame.worlds.val := by
      simpa using size
    exact Nat.not_le_of_gt exceeds ready.2.2
  | Ok cells =>
    refine ⟨_, rfl, ⟨rfl, rfl, rfl, ?_⟩, vocabulary, world, ?_⟩
    · simpa using size.1
    · have hsize : cells.val = F.nodes.val.length * M.frame.worlds.val := by simpa using size.1
      simpa only [hsize] using size.2

theorem new_eq_ok_iff (M : model.Model) (F : formula.Formula) (w : Std.Usize) (Q : query.Query) :
    query.Model.query M F w = ok (.Ok Q) ↔ Matches M F w Q ∧ Ready M F w := by
  obtain ⟨r, hr, outcome⟩ := construct M F w
  rw [hr]
  cases r with
  | Err e =>
    constructor
    · intro h; cases h
    · intro h; exact False.elim (outcome h.2)
  | Ok current =>
    constructor
    · intro h
      have equal : current = Q := core.result.Result.Ok.inj (Result.ok.inj h)
      exact equal ▸ outcome
    · intro h
      have equal : current = Q := by
        rcases current with ⟨m, f, v, cells⟩
        rcases Q with ⟨m', f', v', cells'⟩
        rcases outcome.1 with ⟨hm, hf, hv, hc⟩
        rcases h.1 with ⟨hm', hf', hv', hc'⟩
        dsimp at hm hf hv hc hm' hf' hv' hc'
        have sameCells : cells = cells' := by scalar_tac
        simp only [hm, hf, hv, hm', hf', hv', sameCells]
      rw [equal]

theorem valid_of_query (M : model.Model) (F : formula.Formula) (w : Std.Usize)
    (nodes : Intuit.Formula.Valid F.atoms.val F.nodes) (nonempty : F.nodes.val.length ≠ 0)
    (Q : query.Query) (constructed : query.Model.query M F w = ok (.Ok Q)) : Valid Q := by
  obtain ⟨⟨model, formula, world, cells⟩, vocabulary, point, _⟩ :=
    (new_eq_ok_iff M F w Q).mp constructed
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simpa only [model, formula] using vocabulary
  · simpa only [model, formula, ← vocabulary] using nodes
  · simpa only [formula] using nonempty
  · simpa only [model, world] using point
  · simpa only [model, formula] using cells

end Intuit.Query

/-- info: 'Intuit.Query.construct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Query.construct
/-- info: 'Intuit.Query.new_eq_ok_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Query.new_eq_ok_iff
/-- info: 'Intuit.Query.valid_of_query' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Query.valid_of_query
