import Intuit.Frame

/-! Generated model validation establishes persistent atomic valuations. -/

namespace Intuit.Model

open Aeneas Aeneas.Std Result ControlFlow WP
open intuit
open Validation

abbrev value (M : model.Model) (world atom : ℕ) : Bool :=
  M.values.val.getD (world * M.atoms.val + atom) false

def PersistentAt (M : model.Model) (source target atom : ℕ) : Prop :=
  Frame.access M.frame source target = true → value M source atom = true → value M target atom = true

private def persistence (M : model.Model) (source target atom : Std.Usize)
    (budget : error.Budget) : Result (core.result.Result error.Budget error.Error) := do
  let accessible ← frame.Frame.relates M.frame source target
  if accessible then
    let before ← model.Model.value M source atom
    if before then
      let after ← model.Model.value M target atom
      if after then ok (.Ok budget)
      else ok (.Err (.Rejected (.Persistence atom source target)))
    else ok (.Ok budget)
  else ok (.Ok budget)

private theorem persistence_checked (M : model.Model) (source target atom : Std.Usize)
    (hf : M.frame.access.val.length = M.frame.worlds.val * M.frame.worlds.val)
    (hm : M.values.val.length = M.frame.worlds.val * M.atoms.val)
    (hs : source.val < M.frame.worlds.val) (ht : target.val < M.frame.worlds.val)
    (ha : atom.val < M.atoms.val) (budget : error.Budget) :
    ∃ r, persistence M source target atom budget = ok r ∧
      Outcome (PersistentAt M source.val target.val atom.val) budget.remaining.val 0 id r := by
  rw [persistence, relates M.frame source target hf hs ht]
  simp only [bind_tc_ok]
  cases hfirst : Frame.access M.frame source.val target.val
  · simp only [Frame.access] at hfirst
    simp only [hfirst, Bool.false_eq_true, ite_false]
    exact ⟨_, rfl, budget, rfl, by simp, by simp only [PersistentAt, Frame.access,
      hfirst, Bool.false_eq_true, false_implies]⟩
  · simp only [Frame.access] at hfirst
    simp only [hfirst, ite_true]
    rw [atom_value M source atom hm hs ha]
    simp only [bind_tc_ok]
    cases hsecond : value M source.val atom.val
    · simp only [value] at hsecond
      simp only [hsecond, Bool.false_eq_true, ite_false]
      exact ⟨_, rfl, budget, rfl, by simp, by simp only [PersistentAt, value,
        hsecond, Bool.false_eq_true, false_implies, implies_true]⟩
    · simp only [value] at hsecond
      simp only [hsecond, ite_true]
      rw [atom_value M target atom hm ht ha]
      simp only [bind_tc_ok]
      cases hdirect : value M target.val atom.val
      · simp only [value] at hdirect
        simp only [hdirect, Bool.false_eq_true, ite_false]
        exact ⟨_, rfl, Or.inr ⟨⟨_, rfl⟩, by simp only [PersistentAt, Frame.access, value,
          hfirst, hsecond, hdirect, Bool.false_eq_true, true_implies, not_false_eq_true]⟩⟩
      · simp only [value] at hdirect
        simp only [hdirect, ite_true]
        exact ⟨_, rfl, budget, rfl, by simp, by simp only [PersistentAt, value,
          hdirect, implies_true]⟩

theorem check_atoms (M : model.Model) (source target : Std.Usize)
    (hf : M.frame.access.val.length = M.frame.worlds.val * M.frame.worlds.val)
    (hm : M.values.val.length = M.frame.worlds.val * M.atoms.val)
    (hs : source.val < M.frame.worlds.val) (ht : target.val < M.frame.worlds.val)
    (budget : error.Budget) :
    ∃ r, model.Model.check_atoms M source target budget = ok r ∧
      Outcome (∀ atom, atom < M.atoms.val → PersistentAt M source.val target.val atom)
        budget.remaining.val M.atoms.val id r := by
  unfold model.Model.check_atoms model.Model.check_atoms_loop
  simpa only [Nat.mul_one] using scan M.atoms 1
    (PersistentAt M source.val target.val)
    (fun atom => charge (persistence M source target atom)) id _
    (by
      intro remaining atom
      simp only [model.Model.check_atoms_loop.body, charge, persistence]
      split
      · cases hr : error.Budget.spend remaining with
        | fail e => simp
        | div => simp
        | ok result =>
          cases result with
          | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              error.Error.Insts.CoreConvertFromRefusal.from]
          | Ok rest =>
            simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, bind_assoc]
            congr 1
            funext first
            cases first <;> simp only [Bool.false_eq_true, ite_false, ite_true, bind_tc_ok, bind_assoc]
            congr 1
            funext second
            cases second <;> simp only [Bool.false_eq_true, ite_false, ite_true, bind_tc_ok, bind_assoc]
            congr 1
            funext direct
            cases direct <;> simp [bind_tc_ok]
      · rfl)
    (fun atom ha remaining => charged _ 0 _
      (persistence_checked M source target atom hf hm hs ht ha) remaining) budget

theorem check_source (M : model.Model) (source : Std.Usize)
    (hf : M.frame.access.val.length = M.frame.worlds.val * M.frame.worlds.val)
    (hm : M.values.val.length = M.frame.worlds.val * M.atoms.val)
    (hs : source.val < M.frame.worlds.val) (budget : error.Budget) :
    ∃ r, model.Model.check_source M source budget = ok r ∧
      Outcome (∀ target, target < M.frame.worlds.val → ∀ atom, atom < M.atoms.val →
        PersistentAt M source.val target atom)
        budget.remaining.val (M.frame.worlds.val * (M.atoms.val + 1)) id r := by
  unfold model.Model.check_source model.Model.check_source_loop
  apply scan M.frame.worlds (M.atoms.val + 1)
    (fun target => ∀ atom, atom < M.atoms.val → PersistentAt M source.val target atom)
    (fun target => charge (model.Model.check_atoms M source target)) id
  · intro remaining target
    simp only [model.Model.check_source_loop.body, charge]
    split
    · cases hr : error.Budget.spend remaining with
      | fail e => simp
      | div => simp
      | ok result =>
        cases result with
        | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            core.convert.FromSame.from, error.Error.Insts.CoreConvertFromRefusal.from]
        | Ok rest =>
          simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
          congr 1
          funext result
          cases result <;> simp [
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            core.convert.FromSame.from]
    · rfl
  · intro target ht remaining
    exact charged _ _ _ (check_atoms M source target hf hm hs ht) remaining

def Valid (M : model.Model) : Prop :=
  Frame.Valid M.frame ∧ M.values.val.length = M.frame.worlds.val * M.atoms.val ∧
    ∀ source, source < M.frame.worlds.val → ∀ target, target < M.frame.worlds.val →
      ∀ atom, atom < M.atoms.val → PersistentAt M source target atom

abbrev work (M : model.Model) : ℕ :=
  M.frame.worlds.val * (M.frame.worlds.val * (M.atoms.val + 1) + 1)

theorem check (M : model.Model) (hf : Frame.Valid M.frame)
    (hm : M.values.val.length = M.frame.worlds.val * M.atoms.val) (budget : error.Budget) :
    ∃ r, model.Model.check M budget = ok r ∧
      Outcome (Valid M) budget.remaining.val (work M) (fun _ => ()) r := by
  unfold model.Model.check model.Model.check_loop
  have hs := scan M.frame.worlds (M.frame.worlds.val * (M.atoms.val + 1) + 1)
    (fun source => ∀ target, target < M.frame.worlds.val → ∀ atom, atom < M.atoms.val →
      PersistentAt M source target atom)
    (fun source => charge (model.Model.check_source M source)) (fun _ => ())
    (fun (b, source) => model.Model.check_loop.body M.frame.worlds M.frame.access
      M.atoms M.values b source)
    (by
      intro remaining source
      simp only [model.Model.check_loop.body, charge]
      split
      · cases hr : error.Budget.spend remaining with
        | fail e => simp
        | div => simp
        | ok result =>
          cases result with
          | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              core.convert.FromSame.from, error.Error.Insts.CoreConvertFromRefusal.from]
          | Ok rest =>
            simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
            congr 1
            funext result
            cases result <;> simp [
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              core.convert.FromSame.from]
      · rfl)
    (fun source hs remaining => charged _ _ _ (check_source M source hf.1 hm hs) remaining)
    budget
  simpa only [Valid, hf, hm, true_and] using hs

def semantic (M : model.Model) (valid : Valid M) :
    MinervaOrder.Intuitionistic.Finite.Model (Frame.semantic M.frame valid.1) (Fin M.atoms.val) where
  value atom world := value M world.val atom.val
  persistent atom {w v} hw ha := valid.2.2 w.val w.isLt v.val v.isLt atom.val atom.isLt hw ha

def Ready (F : frame.Frame) (atoms : Std.Usize) (values : Slice Bool) (limits : error.Limits) : Prop :=
  F.worlds.val ≤ limits.worlds.val ∧ F.access.val.length ≤ limits.cells.val ∧
    atoms.val ≤ limits.atoms.val ∧ F.worlds.val * atoms.val ≤ limits.cells.val ∧
      Valid ⟨F, atoms, values⟩ ∧ work ⟨F, atoms, values⟩ ≤ limits.work.val

theorem construct (F : frame.Frame) (hf : Frame.Valid F) (atoms : Std.Usize)
    (values : Slice Bool) (limits : error.Limits) :
    ∃ r, model.Model.new F atoms values limits = ok r ∧
      match r with
      | .Err _ => ¬Ready F atoms values limits
      | .Ok M => M = ⟨F, atoms, values⟩ ∧ Ready F atoms values limits := by
  rw [model.Model.new, error.bound]
  by_cases hw : F.worlds > limits.worlds
  · simp only [hw, ite_true, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, error.Error.Insts.CoreConvertFromRefusal.from,
      error.Error.Insts.CoreConvertFromRejection.from]
    exact ⟨_, rfl, fun h => (by scalar_tac : ¬F.worlds.val ≤ limits.worlds.val) h.1⟩
  · simp only [hw, ite_false, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
    rw [error.bound]
    by_cases hfsize : Slice.len F.access > limits.cells
    · simp only [hfsize, ite_true, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from, error.Error.Insts.CoreConvertFromRefusal.from,
        error.Error.Insts.CoreConvertFromRejection.from]
      refine ⟨_, rfl, ?_⟩
      intro h
      have : F.access.val.length > limits.cells.val := by simpa using hfsize
      exact (by omega : ¬F.access.val.length ≤ limits.cells.val) h.2.1
    · simp only [hfsize, ite_false, bind_tc_ok]
      rw [error.bound]
      by_cases ha : atoms > limits.atoms
      · simp only [ha, ite_true, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, error.Error.Insts.CoreConvertFromRefusal.from,
          error.Error.Insts.CoreConvertFromRejection.from]
        exact ⟨_, rfl, fun h => (by scalar_tac : ¬atoms.val ≤ limits.atoms.val) h.2.2.1⟩
      · simp only [ha, ite_false, bind_tc_ok]
        obtain ⟨result, hr, hp⟩ := product F.worlds atoms limits.cells
        rw [hr]
        simp only [bind_tc_ok]
        cases result with
        | Err e =>
          simp only [bind_tc_ok,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            core.convert.FromSame.from, error.Error.Insts.CoreConvertFromRefusal.from,
            error.Error.Insts.CoreConvertFromRejection.from]
          exact ⟨_, rfl, fun h =>
            (by omega : ¬F.worlds.val * atoms.val ≤ limits.cells.val) h.2.2.2.1⟩
        | Ok cells =>
          simp only [bind_tc_ok, error.shape]
          by_cases hshape : Slice.len values = cells
          · simp only [hshape, bne_self_eq_false, Bool.false_eq_true, ite_false, bind_tc_ok]
            have hlen : values.val.length = F.worlds.val * atoms.val := by
              have he := congrArg UScalar.val hshape
              simpa only [Slice.len_val, hp.1] using he
            obtain ⟨result, hr, hc⟩ := check ⟨F, atoms, values⟩ hf hlen ⟨limits.work⟩
            rw [hr]
            simp only [bind_tc_ok]
            have accepted := unit_accepted hc
            cases result with
            | Err e =>
              simp only [bind_tc_ok,
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                core.convert.FromSame.from]
              refine ⟨_, rfl, ?_⟩
              intro h
              have he := accepted.mpr h.2.2.2.2
              cases he
            | Ok u =>
              cases u
              simp only [bind_tc_ok]
              refine ⟨_, rfl, rfl, ?_, ?_, ?_, ?_, accepted.mp rfl⟩
              · scalar_tac
              · simpa using (le_of_not_gt hfsize)
              · scalar_tac
              · omega
          · have hne : (Slice.len values != cells) = true := by rw [bne_iff_ne]; exact hshape
            simp only [hne, ite_true, bind_tc_ok,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              core.convert.FromSame.from,
              error.Error.Insts.CoreConvertFromRejection.from]
            refine ⟨_, rfl, ?_⟩
            intro h
            apply hshape
            have he := h.2.2.2.2.1.2.1
            scalar_tac

theorem new_eq_ok_iff (F : frame.Frame) (hf : Frame.Valid F) (atoms : Std.Usize)
    (values : Slice Bool) (limits : error.Limits) (M : model.Model) :
    model.Model.new F atoms values limits = ok (.Ok M) ↔
      M = ⟨F, atoms, values⟩ ∧ Ready F atoms values limits := by
  obtain ⟨r, hr, hp⟩ := construct F hf atoms values limits
  rw [hr]
  cases r with
  | Err e =>
    constructor
    · intro h; cases h
    · intro h; exact False.elim (hp h.2)
  | Ok current =>
    constructor
    · intro h
      have he : current = M := core.result.Result.Ok.inj (Result.ok.inj h)
      exact he ▸ hp
    · rintro ⟨rfl, _⟩
      rw [hp.1]

end Intuit.Model

/-- info: 'Intuit.Model.check_atoms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Model.check_atoms

/-- info: 'Intuit.Model.check_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Model.check_source

/-- info: 'Intuit.Model.check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Model.check

/-- info: 'Intuit.Model.construct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Model.construct

/-- info: 'Intuit.Model.new_eq_ok_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Model.new_eq_ok_iff
