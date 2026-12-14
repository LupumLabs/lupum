import Intuit.Frontier.Query

/-! The existing evaluator interprets a profile through a singleton model. -/

namespace Intuit.Frontier.Classical

open Aeneas Aeneas.Std Result intuit
open MinervaOrder.Intuitionistic

abbrev point (F : formula.Formula) (values : Slice Bool) : model.Model :=
  ⟨⟨1#usize, ⟨[true], by scalar_tac⟩⟩, F.atoms, values⟩

abbrev query (F : formula.Formula) (values : Slice Bool) : query.Query :=
  ⟨point F values, F, 0#usize, Slice.len F.nodes⟩

structure Input (F : formula.Formula) (values : Slice Bool) : Prop where
  nodes : Intuit.Formula.Valid F.atoms.val F.nodes
  nonempty : F.nodes.val.length ≠ 0
  length : values.val.length = F.atoms.val

theorem model_valid (F : formula.Formula) (values : Slice Bool) (input : Input F values) :
    Intuit.Model.Valid (point F values) := by
  refine ⟨⟨rfl, ?_⟩, ?_, ?_⟩
  · intro source hs
    have hs0 : source = 0 := by change source < 1 at hs; omega
    subst source
    refine ⟨rfl, ?_⟩
    intro via hv target ht
    have hv0 : via = 0 := by change via < 1 at hv; omega
    have ht0 : target = 0 := by change target < 1 at ht; omega
    subst via; subst target
    simp [Intuit.Frame.TransitiveAt, Intuit.Frame.access]
  · simpa using input.length
  · intro source hs target ht atom _
    have hs0 : source = 0 := by change source < 1 at hs; omega
    have ht0 : target = 0 := by change target < 1 at ht; omega
    subst source; subst target
    simp [Intuit.Model.PersistentAt]

theorem query_valid (F : formula.Formula) (values : Slice Bool) (input : Input F values) :
    Intuit.Query.Valid (query F values) :=
  ⟨⟨rfl, input.nodes, input.nonempty, by simp⟩, by simp⟩

abbrev formula (F : formula.Formula) (values : Slice Bool) (input : Input F values) :
    Formula (Fin F.atoms.val) := Evaluation.rootFormula (query_valid F values input).subject

abbrev value (F : formula.Formula) (values : Slice Bool) (input : Input F values) : Bool :=
  (formula F values input).classicalValue (fun atom => values.val.getD atom.val false)

theorem forces_iff (F : formula.Formula) (values : Slice Bool) (input : Input F values) :
    (Intuit.Model.semantic (point F values) (model_valid F values input)).semantic.Forces
      ⟨⟨0, by simp⟩⟩ (formula F values input) ↔ value F values input = true := by
  apply Model.forces_iff_classical
  · intro ⟨future⟩ _
    have same : future = ⟨0, by simp⟩ := Fin.ext (by have bound := future.isLt; change future.val < 1 at bound; change future.val = 0; omega)
    subst future
    exact le_rfl
  · intro atom
    change values.val.getD (0 * F.atoms.val + atom.val) false = true ↔ _
    simp

abbrev work (F : formula.Formula) (values : Slice Bool) (input : Input F values) : ℕ :=
  Evaluation.work (query F values) (model_valid F values input) (query_valid F values input)

abbrev Ready (F : formula.Formula) (values : Slice Bool) (input : Input F values)
    (scratch : Slice Bool) (limits : error.Limits) : Prop :=
  Evaluation.Ready (query F values) (model_valid F values input) (query_valid F values input) scratch limits

def Outcome (F : formula.Formula) (values : Slice Bool) (input : Input F values)
    (scratch : Slice Bool) (limits : error.Limits)
    (pair : core.result.Result (Option Std.Usize) error.Refusal × Slice Bool) : Prop :=
  Preserves scratch pair.2 0 F.nodes.val.length ∧
    match pair.1 with
    | .Err _ => ¬Ready F values input scratch limits
    | .Ok none => Ready F values input scratch limits ∧ value F values input = false
    | .Ok (some used) => Ready F values input scratch limits ∧
        value F values input = true ∧ used.val = work F values input

def ValueOutcome (F : formula.Formula) (values : Slice Bool) (input : Input F values)
    (scratch : Slice Bool) (limits : error.Limits)
    (pair : core.result.Result (Bool × Std.Usize) error.Refusal × Slice Bool) : Prop :=
  Preserves scratch pair.2 0 F.nodes.val.length ∧
    match pair.1 with
    | .Err _ => ¬Ready F values input scratch limits
    | .Ok (forced, used) => Ready F values input scratch limits ∧
        forced = value F values input ∧ used.val = work F values input

theorem value_run (F : formula.Formula) (values : Slice Bool) (input : Input F values)
    (scratch : Slice Bool) (limits : error.Limits) :
    ∃ pair, frontier.classical_value F values scratch limits = ok pair ∧
      ValueOutcome F values input scratch limits pair := by
  obtain ⟨⟨result, updated⟩, run, preserved, checked⟩ :=
    Evaluation.evaluate (query F values) (model_valid F values input) (query_valid F values input)
      scratch limits
  have forced := forces_iff F values input
  simp only [frontier.classical_value, Array.to_slice, lift, bind_tc_ok]
  change ∃ pair, frontier.classified_work (query F values) scratch limits = ok pair ∧ _
  rw [frontier.classified_work, run]
  simp only [bind_tc_ok]
  cases result with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from]
    exact ⟨_, rfl, preserved, checked⟩
  | Ok judgement =>
    rcases judgement with ⟨actual, classification, used⟩
    obtain ⟨ready, _, matched, cost, _, truth⟩ := checked
    cases classification with
    | Forced =>
      exact ⟨(.Ok (true, used), updated), rfl, preserved, ready,
        (forced.mp truth).symm, cost⟩
    | Neither =>
      refine ⟨(.Ok (false, used), updated), rfl, preserved, ready, ?_, cost⟩
      apply Eq.symm
      apply Bool.eq_false_iff.mpr
      have absent := truth
      change _ ∧ _ at absent
      exact fun present => absent.1 (forced.mpr present)
    | NegationForced =>
      refine ⟨(.Ok (false, used), updated), rfl, preserved, ready, ?_, cost⟩
      apply Eq.symm
      apply Bool.eq_false_iff.mpr
      have negation := truth
      change (Intuit.Model.semantic (point F values) (model_valid F values input)).semantic.Forces
        ⟨⟨0, by simp⟩⟩ (formula F values input).neg at negation
      exact fun present => negation _ le_rfl (forced.mpr present)

theorem run (F : formula.Formula) (values : Slice Bool) (input : Input F values)
    (scratch : Slice Bool) (limits : error.Limits) :
    ∃ pair, frontier.classical F values scratch limits = ok pair ∧
      Outcome F values input scratch limits pair := by
  obtain ⟨⟨result, updated⟩, run, preserved, checked⟩ := value_run F values input scratch limits
  rw [frontier.classical, run]
  simp only [bind_tc_ok]
  cases result with
  | Err e =>
    exact ⟨(.Err e, updated), rfl, preserved, checked⟩
  | Ok result =>
    rcases result with ⟨forced, used⟩
    obtain ⟨ready, matched, cost⟩ := checked
    cases forced with
    | false => exact ⟨(.Ok none, updated), rfl, preserved, ready, matched.symm⟩
    | true => exact ⟨(.Ok (some used), updated), rfl, preserved, ready, matched.symm, cost⟩

end Intuit.Frontier.Classical

/-- info: 'Intuit.Frontier.Classical.point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Classical.point

/-- info: 'Intuit.Frontier.Classical.query' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Classical.query

/-- info: 'Intuit.Frontier.Classical.Input' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Classical.Input

/-- info: 'Intuit.Frontier.Classical.model_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Classical.model_valid

/-- info: 'Intuit.Frontier.Classical.query_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Classical.query_valid

/-- info: 'Intuit.Frontier.Classical.formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Classical.formula

/-- info: 'Intuit.Frontier.Classical.value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Classical.value

/-- info: 'Intuit.Frontier.Classical.forces_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Classical.forces_iff

/-- info: 'Intuit.Frontier.Classical.work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Classical.work

/-- info: 'Intuit.Frontier.Classical.Ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Classical.Ready

/-- info: 'Intuit.Frontier.Classical.Outcome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Classical.Outcome

/-- info: 'Intuit.Frontier.Classical.ValueOutcome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Classical.ValueOutcome

/-- info: 'Intuit.Frontier.Classical.value_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Classical.value_run

/-- info: 'Intuit.Frontier.Classical.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Classical.run
