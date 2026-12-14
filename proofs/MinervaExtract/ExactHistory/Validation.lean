import ExactHistory.Funs
import Mathlib.Data.Finset.Basic

/-! Total validation binds borrowed records to one finite identity space. -/

namespace ExactHistory

open Aeneas Aeneas.Std Result ControlFlow WP
open exact_history

deriving instance DecidableEq for Opportunity, OfferOrigin, exact_history.Fact, FactError, CheckError, CompareError

def erase {α β E : Type} (f : α → β) : core.result.Result α E → Except E β
  | .Ok a => .ok (f a)
  | .Err e => .error e

def lower {α E : Type} : Except E α → core.result.Result α E
  | .ok a => .Ok a
  | .error e => .Err e

theorem opportunity_eq (a b : Opportunity) :
    Opportunity.Insts.CoreCmpPartialEqOpportunity.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;>
    simp [Opportunity.Insts.CoreCmpPartialEqOpportunity.eq, Opportunity.read_discriminant,
      core.cmp.impls.PartialEqUsize.eq, lift, bind_tc_ok]
  all_goals split <;> simp_all

theorem origin_eq (a b : OfferOrigin) :
    OfferOrigin.Insts.CoreCmpPartialEqOfferOrigin.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;>
    simp [OfferOrigin.Insts.CoreCmpPartialEqOfferOrigin.eq, OfferOrigin.read_discriminant,
      core.cmp.impls.PartialEqUsize.eq, lift]

theorem fact_eq (a b : Fact) :
    Fact.Insts.CoreCmpPartialEqFact.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;>
    simp [Fact.Insts.CoreCmpPartialEqFact.eq, Fact.read_discriminant,
      opportunity_eq, origin_eq, core.cmp.impls.PartialEqUsize.eq, lift]
  all_goals split <;> simp_all

theorem slice_index {α : Type} (s : Slice α) (i : Std.Usize) (h : i.val < s.val.length) :
    Slice.index_usize s i = ok s.val[i.val] := by
  obtain ⟨_, hr, rfl⟩ := spec_imp_exists (Slice.index_usize_spec s i h)
  exact hr

def opportunityModel (space : IdentitySpace) : Opportunity → Except FactError Unit
  | .Pair o i => if space.outputs.val ≤ o.val then .error (.Output o)
      else if space.inputs.val ≤ i.val then .error (.Input i) else .ok ()
  | .OutputSite o => if space.outputs.val ≤ o.val then .error (.Output o) else .ok ()
  | .InputSite i => if space.inputs.val ≤ i.val then .error (.Input i) else .ok ()

def eventModel (space : IdentitySpace) (b : Std.Usize) : Except FactError Unit :=
  if space.events.val ≤ b.val then .error (.Event b) else .ok ()

def factModel (space : IdentitySpace) : Fact → Except FactError Unit
  | .Offer u .Seed => opportunityModel space u
  | .Offer u (.Event b) | .Lost u b =>
      match opportunityModel space u with
      | .error e => .error e
      | .ok _ => eventModel space b

theorem opportunity (space : IdentitySpace) (u : Opportunity) :
    IdentitySpace.opportunity space u = ok (lower (opportunityModel space u)) := by
  cases u <;> simp [IdentitySpace.opportunity, opportunityModel, UScalar.le_equiv]
  all_goals split <;> simp_all [lower]
  all_goals split <;> simp_all

theorem fact (space : IdentitySpace) (f : Fact) :
    IdentitySpace.fact space f = ok (lower (factModel space f)) := by
  cases f with
  | Offer u b =>
      cases b <;> cases u <;>
      simp_all! [exact_history.IdentitySpace.fact, exact_history.IdentitySpace.opportunity,
        opportunityModel, factModel, eventModel, lower, bind_tc_ok, UScalar.le_equiv,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from] <;> split_ifs <;> simp_all!
  | Lost u b =>
      cases u <;>
      simp_all! [exact_history.IdentitySpace.fact, exact_history.IdentitySpace.opportunity,
        opportunityModel, factModel, eventModel, lower, bind_tc_ok, UScalar.le_equiv,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from] <;> split_ifs <;> simp_all!

inductive Refusal
  | work
  | fact (position : ℕ) (error : FactError)
  deriving DecidableEq

def refusal : CheckError → Refusal
  | .WorkBudget => .work
  | .Fact i e => .fact i.val e

def eraseCheck : core.result.Result Std.Usize CheckError → Except Refusal ℕ
  | .Ok n => .ok n.val
  | .Err e => .error (refusal e)

def validationModel (space : IdentitySpace) : List Fact → ℕ → ℕ → Except Refusal ℕ
  | [], _, remaining => .ok remaining
  | f :: rest, position, remaining =>
      if remaining = 0 then .error .work
      else match factModel space f with
        | .error e => .error (.fact position e)
        | .ok _ => validationModel space rest (position + 1) (remaining - 1)

theorem validate (space : IdentitySpace) (facts : Slice Fact) (remaining : Std.Usize) :
    ∃ r, IdentitySpace.validate space facts remaining = ok r ∧
      eraseCheck r = validationModel space facts.val 0 remaining.val := by
  let target := validationModel space facts.val 0 remaining.val
  let inv := fun p : Std.Usize × Std.Usize => p.2.val ≤ facts.val.length ∧
    validationModel space (facts.val.drop p.2.val) p.2.val p.1.val = target
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun p => facts.val.length - p.2.val)
  · rintro ⟨remaining, i⟩ ⟨hi, hm⟩
    dsimp at hi hm ⊢
    rw [IdentitySpace.validate_loop.body]
    by_cases hlt : i.val < facts.val.length
    · have hi' : i < Slice.len facts := by simpa using hlt
      simp only [hi', ite_true]
      rw [List.drop_eq_getElem_cons hlt, validationModel] at hm
      by_cases hz : remaining = 0#usize
      · simp only [hz, ite_true, spec_ok]
        simpa [hz, eraseCheck, refusal] using hm
      · have hz' : remaining.val ≠ 0 := by simpa using hz
        simp only [hz, ite_false]
        simp only [hz', ite_false] at hm
        obtain ⟨rem, hrem, hv⟩ := spec_imp_exists
          (Std.Usize.sub_spec (x := remaining) (y := 1#usize) (by scalar_tac))
        have hv' : rem.val = remaining.val - 1 := by simpa using hv.1
        rw [hrem]
        simp only [bind_tc_ok, slice_index facts i hlt, fact]
        cases he : factModel space facts.val[i.val] with
        | error e =>
            simp only [lower, spec_ok]
            erw [he] at hm
            simpa only [eraseCheck, refusal] using hm
        | ok u =>
            cases u
            simp only [lower]
            erw [he] at hm
            obtain ⟨next, hnext, hn⟩ := spec_imp_exists
              (Std.Usize.add_spec (x := i) (y := 1#usize)
                (by have := Slice.length_ineq facts; scalar_tac))
            have hn' : next.val = i.val + 1 := by simpa using hn
            rw [hnext]
            simp only [bind_tc_ok, spec_ok]
            dsimp! only [inv]
            exact ⟨⟨by omega, by simpa only [hn', hv'] using hm⟩, by omega⟩
    · have hi' : ¬i < Slice.len facts := by simpa using hlt
      simp only [hi', ite_false, spec_ok]
      have he : i.val = facts.val.length := by omega
      simpa only [he, List.drop_length, validationModel, eraseCheck] using hm
  · exact ⟨by simp, by simp [target]⟩

theorem validation_accepts (space : IdentitySpace) (facts : List Fact)
    (position remaining rest : ℕ) :
    validationModel space facts position remaining = .ok rest ↔
      (∀ f ∈ facts, factModel space f = .ok ()) ∧ facts.length + rest = remaining := by
  induction facts generalizing position remaining with
  | nil => simp [validationModel, eq_comm]
  | cons f facts ih =>
      by_cases hz : remaining = 0
      · simp [validationModel, hz]
      · simp only [validationModel, hz, ite_false]
        cases hf : factModel space f with
        | error e => simp [hf]
        | ok u =>
            cases u
            rw [ih]
            simp only [List.mem_cons, forall_eq_or_imp, hf, true_and, List.length_cons]
            constructor <;> rintro ⟨valid, enough⟩ <;> exact ⟨valid, by omega⟩

theorem check_facts (space : IdentitySpace) (facts : Slice Fact) (remaining : Std.Usize) :
    ∃ r, IdentitySpace.check_facts space facts remaining = ok r ∧
      match r with
      | .Err e => validationModel space facts.val 0 remaining.val = .error (refusal e)
      | .Ok (checked, rest) => checked.facts = facts ∧
          (∀ f ∈ facts.val, factModel space f = .ok ()) ∧
          facts.val.length + rest.val = remaining.val := by
  obtain ⟨r, hr, hp⟩ := validate space facts remaining
  simp only [IdentitySpace.check_facts, hr, bind_tc_ok]
  cases r with
  | Err e =>
      refine ⟨.Err e, rfl, ?_⟩
      exact hp.symm
  | Ok rest =>
      refine ⟨.Ok (⟨facts⟩, rest), rfl, rfl, ?_⟩
      exact (validation_accepts space facts.val 0 remaining.val rest.val).mp hp.symm

theorem check_accepts_iff (space : IdentitySpace) (facts : Slice Fact) (budget : Std.Usize)
    (raw : Checked) (remaining : Std.Usize) :
    IdentitySpace.check_facts space facts budget = ok (.Ok (raw, remaining)) ↔
      raw.facts = facts ∧ (∀ f ∈ facts.val, factModel space f = .ok ()) ∧
      facts.val.length + remaining.val = budget.val := by
  obtain ⟨r, hr, hp⟩ := check_facts space facts budget
  constructor
  · intro accepted
    have equal := Result.ok.inj (hr.symm.trans accepted)
    subst r
    exact hp
  · intro valid
    cases r with
    | Err e =>
        have accepted := (validation_accepts space facts.val 0 budget.val remaining.val).mpr valid.2
        rw [accepted] at hp
        cases hp
    | Ok pair =>
        rcases pair with ⟨candidate, rest⟩
        have same_raw : candidate = raw := by
          cases candidate with
          | mk a => cases raw with
              | mk b => exact congrArg Checked.mk (hp.1.trans valid.1.symm)
        have same_rest : rest = remaining := by
          apply UScalar.eq_of_val_eq
          have := hp.2.2
          have := valid.2.2
          omega
        simpa only [same_raw, same_rest] using hr

end ExactHistory

/-- info: 'ExactHistory.opportunity_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.opportunity_eq

/-- info: 'ExactHistory.origin_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.origin_eq

/-- info: 'ExactHistory.fact_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.fact_eq

/-- info: 'ExactHistory.slice_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.slice_index

/-- info: 'ExactHistory.opportunity' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ExactHistory.opportunity

/-- info: 'ExactHistory.fact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.fact

/-- info: 'ExactHistory.validate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.validate

/-- info: 'ExactHistory.validation_accepts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.validation_accepts

/-- info: 'ExactHistory.check_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.check_facts

/-- info: 'ExactHistory.check_accepts_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.check_accepts_iff
