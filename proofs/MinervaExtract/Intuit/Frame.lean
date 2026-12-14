import Intuit.Validation
import MinervaOrder.IntuitionisticFinite

/-! Generated frame validation establishes the finite information preorder. -/

namespace Intuit.Frame

open Aeneas Aeneas.Std Result ControlFlow WP
open intuit
open Validation

abbrev access (F : frame.Frame) (source target : ℕ) : Bool :=
  F.access.val.getD (source * F.worlds.val + target) false

def TransitiveAt (F : frame.Frame) (source via target : ℕ) : Prop :=
  access F source via = true → access F via target = true → access F source target = true

private def transitivity (F : frame.Frame) (source via target : Std.Usize)
    (budget : error.Budget) : Result (core.result.Result error.Budget error.Error) := do
  let first ← frame.Frame.relates F source via
  if first then
    let second ← frame.Frame.relates F via target
    if second then
      let direct ← frame.Frame.relates F source target
      if direct then ok (.Ok budget)
      else ok (.Err (.Rejected (.Transitivity source via target)))
    else ok (.Ok budget)
  else ok (.Ok budget)

private theorem transitivity_checked (F : frame.Frame) (source via target : Std.Usize)
    (hshape : F.access.val.length = F.worlds.val * F.worlds.val)
    (hs : source.val < F.worlds.val) (hv : via.val < F.worlds.val)
    (ht : target.val < F.worlds.val) (budget : error.Budget) :
    ∃ r, transitivity F source via target budget = ok r ∧
      Outcome (TransitiveAt F source.val via.val target.val) budget.remaining.val 0 id r := by
  rw [transitivity, relates F source via hshape hs hv]
  simp only [bind_tc_ok]
  cases hfirst : access F source.val via.val
  · simp only [access] at hfirst
    simp only [hfirst, Bool.false_eq_true, ite_false]
    exact ⟨_, rfl, budget, rfl, by simp, by simp only [TransitiveAt, access, hfirst, Bool.false_eq_true, false_implies]⟩
  · simp only [access] at hfirst
    simp only [hfirst, ite_true]
    rw [relates F via target hshape hv ht]
    simp only [bind_tc_ok]
    cases hsecond : access F via.val target.val
    · simp only [access] at hsecond
      simp only [hsecond, Bool.false_eq_true, ite_false]
      exact ⟨_, rfl, budget, rfl, by simp, by simp only [TransitiveAt, access, hsecond, Bool.false_eq_true, false_implies, implies_true]⟩
    · simp only [access] at hsecond
      simp only [hsecond, ite_true]
      rw [relates F source target hshape hs ht]
      simp only [bind_tc_ok]
      cases hdirect : access F source.val target.val
      · simp only [access] at hdirect
        simp only [hdirect, Bool.false_eq_true, ite_false]
        exact ⟨_, rfl, Or.inr ⟨⟨_, rfl⟩, by simp only [TransitiveAt, access, hfirst, hsecond, hdirect, Bool.false_eq_true, true_implies, not_false_eq_true]⟩⟩
      · simp only [access] at hdirect
        simp only [hdirect, ite_true]
        exact ⟨_, rfl, budget, rfl, by simp, by simp only [TransitiveAt, access, hdirect, implies_true]⟩

theorem check_targets (F : frame.Frame) (source via : Std.Usize)
    (hshape : F.access.val.length = F.worlds.val * F.worlds.val)
    (hs : source.val < F.worlds.val) (hv : via.val < F.worlds.val) (budget : error.Budget) :
    ∃ r, frame.Frame.check_targets F source via budget = ok r ∧
      Outcome (∀ target, target < F.worlds.val → TransitiveAt F source.val via.val target)
        budget.remaining.val F.worlds.val id r := by
  unfold frame.Frame.check_targets frame.Frame.check_targets_loop
  simpa only [Nat.mul_one] using scan F.worlds 1
    (TransitiveAt F source.val via.val)
    (fun target => charge (transitivity F source via target)) id _
    (by
      intro remaining target
      simp only [frame.Frame.check_targets_loop.body, charge, transitivity]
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
    (fun target ht remaining => charged _ 0 _
      (transitivity_checked F source via target hshape hs hv ht) remaining) budget

theorem check_source (F : frame.Frame) (source : Std.Usize)
    (hshape : F.access.val.length = F.worlds.val * F.worlds.val)
    (hs : source.val < F.worlds.val) (budget : error.Budget) :
    ∃ r, frame.Frame.check_source F source budget = ok r ∧
      Outcome (∀ via, via < F.worlds.val → ∀ target, target < F.worlds.val →
        TransitiveAt F source.val via target)
        budget.remaining.val (F.worlds.val * (F.worlds.val + 1)) id r := by
  unfold frame.Frame.check_source frame.Frame.check_source_loop
  apply scan F.worlds (F.worlds.val + 1)
    (fun via => ∀ target, target < F.worlds.val → TransitiveAt F source.val via target)
    (fun via => charge (frame.Frame.check_targets F source via)) id
  · intro remaining via
    simp only [frame.Frame.check_source_loop.body, charge]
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
  · intro via hv remaining
    exact charged _ _ _ (check_targets F source via hshape hs hv) remaining

private def reflexivity (F : frame.Frame) (source : Std.Usize) (budget : error.Budget) :
    Result (core.result.Result error.Budget error.Error) := do
  let diagonal ← frame.Frame.relates F source source
  if diagonal then frame.Frame.check_source F source budget
  else ok (.Err (.Rejected (.Reflexivity source)))

private theorem reflexivity_checked (F : frame.Frame) (source : Std.Usize)
    (hshape : F.access.val.length = F.worlds.val * F.worlds.val)
    (hs : source.val < F.worlds.val) (budget : error.Budget) :
    ∃ r, reflexivity F source budget = ok r ∧
      Outcome (access F source.val source.val = true ∧
        ∀ via, via < F.worlds.val → ∀ target, target < F.worlds.val →
          TransitiveAt F source.val via target)
        budget.remaining.val (F.worlds.val * (F.worlds.val + 1)) id r := by
  rw [reflexivity, relates F source source hshape hs hs]
  simp only [bind_tc_ok]
  cases hd : access F source.val source.val
  · simp only [access] at hd
    simp only [hd, Bool.false_eq_true, ite_false]
    exact ⟨_, rfl, Or.inr ⟨⟨_, rfl⟩, by simp only [false_and, not_false_eq_true]⟩⟩
  · simp only [access] at hd
    simp only [hd, ite_true]
    obtain ⟨result, hr, hp⟩ := check_source F source hshape hs budget
    refine ⟨result, hr, ?_⟩
    simpa only [access, hd, true_and] using hp

def Valid (F : frame.Frame) : Prop :=
  F.access.val.length = F.worlds.val * F.worlds.val ∧
    ∀ source, source < F.worlds.val → access F source source = true ∧
      ∀ via, via < F.worlds.val → ∀ target, target < F.worlds.val →
        TransitiveAt F source via target

abbrev work (F : frame.Frame) : ℕ :=
  F.worlds.val * (F.worlds.val * (F.worlds.val + 1) + 1)

theorem check (F : frame.Frame)
    (hshape : F.access.val.length = F.worlds.val * F.worlds.val) (budget : error.Budget) :
    ∃ r, frame.Frame.check F budget = ok r ∧
      Outcome (Valid F) budget.remaining.val (work F) (fun _ => ()) r := by
  unfold frame.Frame.check frame.Frame.check_loop
  have hs := scan F.worlds (F.worlds.val * (F.worlds.val + 1) + 1)
    (fun source => access F source source = true ∧
      ∀ via, via < F.worlds.val → ∀ target, target < F.worlds.val →
        TransitiveAt F source via target)
    (fun source => charge (reflexivity F source)) (fun _ => ())
    (fun (b, source) => frame.Frame.check_loop.body F.worlds F.access b source)
    (by
      intro remaining source
      simp only [frame.Frame.check_loop.body, charge, reflexivity]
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
            simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, bind_assoc]
            congr 1
            funext diagonal
            cases diagonal <;> simp only [Bool.false_eq_true, ite_false, ite_true,
              bind_tc_ok]
            congr 1
            funext result
            cases result <;> simp [
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              core.convert.FromSame.from]
      · rfl)
    (fun source hs remaining => charged _ _ _ (reflexivity_checked F source hshape hs) remaining)
    budget
  simpa only [Valid, hshape, true_and] using hs

def semantic (F : frame.Frame) (valid : Valid F) :
    MinervaOrder.Intuitionistic.Finite.Frame F.worlds.val where
  access source target := access F source.val target.val
  refl source := (valid.2 source.val source.isLt).1
  trans {w v z} hs ht := (valid.2 w.val w.isLt).2 v.val v.isLt z.val z.isLt hs ht

def Ready (worlds : Std.Usize) (access : Slice Bool) (limits : error.Limits) : Prop :=
  worlds.val ≤ limits.worlds.val ∧ worlds.val * worlds.val ≤ limits.cells.val ∧
    Valid ⟨worlds, access⟩ ∧ work ⟨worlds, access⟩ ≤ limits.work.val

theorem construct (worlds : Std.Usize) (access : Slice Bool) (limits : error.Limits) :
    ∃ r, frame.Frame.new worlds access limits = ok r ∧
      match r with
      | .Err _ => ¬Ready worlds access limits
      | .Ok F => F = ⟨worlds, access⟩ ∧ Ready worlds access limits := by
  rw [frame.Frame.new, error.bound]
  by_cases hw : worlds > limits.worlds
  · simp only [hw, ite_true, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, error.Error.Insts.CoreConvertFromRefusal.from,
      error.Error.Insts.CoreConvertFromRejection.from]
    exact ⟨_, rfl, fun h => (by scalar_tac : ¬worlds.val ≤ limits.worlds.val) h.1⟩
  · simp only [hw, ite_false, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
    obtain ⟨result, hr, hp⟩ := product worlds worlds limits.cells
    rw [hr]
    simp only [bind_tc_ok]
    cases result with
    | Err e =>
      simp only [bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from, error.Error.Insts.CoreConvertFromRefusal.from,
        error.Error.Insts.CoreConvertFromRejection.from]
      exact ⟨_, rfl, fun h => (by omega : ¬worlds.val * worlds.val ≤ limits.cells.val) h.2.1⟩
    | Ok cells =>
      simp only [bind_tc_ok, error.shape]
      by_cases hshape : Slice.len access = cells
      · simp only [hshape, bne_self_eq_false, Bool.false_eq_true, ite_false, bind_tc_ok]
        have hlen : access.val.length = worlds.val * worlds.val := by
          have he := congrArg UScalar.val hshape
          simpa only [Slice.len_val, hp.1] using he
        obtain ⟨result, hr, hc⟩ := check ⟨worlds, access⟩ hlen ⟨limits.work⟩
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
          have he := accepted.mpr h.2.2
          cases he
        | Ok u =>
          cases u
          simp only [bind_tc_ok]
          refine ⟨_, rfl, rfl, ?_, ?_, accepted.mp rfl⟩
          · scalar_tac
          · omega
      · have hne : (Slice.len access != cells) = true := by rw [bne_iff_ne]; exact hshape
        simp only [hne, ite_true, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from,
          error.Error.Insts.CoreConvertFromRejection.from]
        refine ⟨_, rfl, ?_⟩
        intro h
        apply hshape
        have he := h.2.2.1.1
        scalar_tac

theorem new_eq_ok_iff (worlds : Std.Usize) (access : Slice Bool) (limits : error.Limits)
    (F : frame.Frame) :
    frame.Frame.new worlds access limits = ok (.Ok F) ↔
      F = ⟨worlds, access⟩ ∧ Ready worlds access limits := by
  obtain ⟨r, hr, hp⟩ := construct worlds access limits
  rw [hr]
  cases r with
  | Err e =>
    constructor
    · intro h; cases h
    · intro h; exact False.elim (hp h.2)
  | Ok current =>
    constructor
    · intro h
      have he : current = F := core.result.Result.Ok.inj (Result.ok.inj h)
      exact he ▸ hp
    · rintro ⟨rfl, _⟩
      rw [hp.1]

end Intuit.Frame

/-- info: 'Intuit.Frame.check_targets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frame.check_targets

/-- info: 'Intuit.Frame.check_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frame.check_source

/-- info: 'Intuit.Frame.check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frame.check

/-- info: 'Intuit.Frame.construct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frame.construct

/-- info: 'Intuit.Frame.new_eq_ok_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frame.new_eq_ok_iff
