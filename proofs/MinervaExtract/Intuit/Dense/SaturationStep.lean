import Intuit.Dense.SaturationSelect
import MinervaOrder.IntuitionisticSerialRanks

/-! A source visit preserves the table or performs one justified serial insertion. -/

namespace Intuit.Dense.Saturation

open Aeneas Aeneas.Std Result ControlFlow WP intuit
open MinervaOrder.Intuitionistic.Finite
open Exclusions

def sourceWork {layout : dense.DenseLayout} (basis : Basis layout) : ℕ :=
  2 + 3 * layout.subject.query.formula.nodes.val.length + basis.code.impCount *
    (layout.signatures.val * (1 + 2 * layout.subject.query.formula.nodes.val.length))

def Transition {layout : dense.DenseLayout} (basis : Basis layout) (before : Admission.Exclusions)
    (state : Signature.Serial.State basis.code) (source : Fin layout.signatures.val)
    (after : Admission.Exclusions) (removed : Std.Usize) : Prop :=
  ∃ final steps, Represents basis after final ∧ Signature.Serial.Run basis.code state steps final ∧
    final.count = removed.val ∧ (steps = 0 → after = before ∧ StableSlot basis before source)

abbrev sweepBody (layout : dense.DenseLayout) (position : Std.Usize) (storage : Admission.Exclusions)
    (scratch : Slice Bool) (removed : Std.Usize) (budget : error.Budget) :=
  dense.saturation.sweep_loop.body
    layout.subject.observation.reachability.rows.prefixes layout.subject.observation.reachability.rows.entries
    layout.subject.observation.reachability.frame.worlds layout.subject.observation.reachability.frame.access
    layout.subject.observation.atoms layout.subject.observation.values layout.subject.query.model.frame.worlds
    layout.subject.query.model.frame.access layout.subject.query.model.atoms layout.subject.query.model.values
    layout.subject.query.formula.atoms layout.subject.query.formula.nodes layout.subject.query.world layout.subject.query.cells
    layout.implications layout.pending_worlds layout.signature_bits layout.assignment_bits layout.signatures layout.cases
    layout.sizing_work position storage scratch removed budget

def SourceStep {layout : dense.DenseLayout} (basis : Basis layout) (before : Admission.Exclusions)
    (state : Signature.Serial.State basis.code) (position : Std.Usize) (inside : position.val < layout.signatures.val)
    (scratch : Slice Bool) (initial : error.Budget) :
    ControlFlow (Std.Usize × Admission.Exclusions × Slice Bool × Std.Usize × error.Budget)
      (core.result.Result (Std.Usize × error.Budget) error.Refusal × Admission.Exclusions × Slice Bool) → Prop
  | .cont (next, after, values, removed, rest) => next.val = position.val + 1 ∧
      TableFrame before after layout.signatures.val ∧ Preserves scratch values 0 layout.subject.query.formula.nodes.val.length ∧
      Spent initial rest (sourceWork basis) ∧ Transition basis before state ⟨position.val, inside⟩ after removed
  | .done (result, after, values) => after = before ∧ Preserves scratch values 0 layout.subject.query.formula.nodes.val.length ∧
      match result with
      | .Err refusal => Refused layout.subject.query.formula.nodes.val.length scratch.val.length initial (sourceWork basis) refusal
      | .Ok _ => False

theorem checked_rank {layout : dense.DenseLayout} (basis : Basis layout) (state : Signature.Serial.State basis.code)
    (source : Signature.LocalType basis.code) (reason : basis.code.Implications)
    (removable : Signature.Serial.Removable basis.code state.records source reason)
    (removed : Std.Usize) (counted : removed.val = state.count) :
    ∃ rank, Std.Usize.checked_add removed 1#usize = some rank ∧ rank.val = state.count + 1 := by
  have bounded := Serial.next_rank_fits basis state source reason removable
  have maximum := layout.signatures.hBounds
  have addition := Std.Usize.checked_add_bv_spec removed 1#usize
  cases found : Std.Usize.checked_add removed 1#usize with
  | none => simp only [found] at addition; scalar_tac
  | some rank =>
    simp only [found] at addition
    exact ⟨rank, rfl, by simpa [counted] using addition.2.1⟩

theorem source_step {layout : dense.DenseLayout} (basis : Basis layout) (storage : Admission.Exclusions)
    (state : Signature.Serial.State basis.code) (represented : Represents basis storage state)
    (position removed : Std.Usize) (inside : position.val < layout.signatures.val) (counted : removed.val = state.count)
    (scratch : Slice Bool) (initial : error.Budget) :
    ∃ step, sweepBody layout position storage scratch removed initial = ok step ∧
      SourceStep basis storage state position inside scratch initial step := by
  have advance (after : Admission.Exclusions) (values : Slice Bool) (count : Std.Usize) (rest : error.Budget)
      (table : TableFrame storage after layout.signatures.val)
      (safe : Preserves scratch values 0 layout.subject.query.formula.nodes.val.length)
      (spent : Spent initial rest (sourceWork basis))
      (transition : Transition basis storage state ⟨position.val, inside⟩ after count) :
      ∃ step : ControlFlow (Std.Usize × Admission.Exclusions × Slice Bool × Std.Usize × error.Budget)
          (core.result.Result (Std.Usize × error.Budget) error.Refusal × Admission.Exclusions × Slice Bool),
        (do let next ← position + 1#usize; ok (cont (next, after, values, count, rest))) = ok step ∧
        SourceStep basis storage state position inside scratch initial step := by
    obtain ⟨next, actual, value⟩ := spec_imp_exists
      (Std.Usize.add_spec (x := position) (y := 1#usize) (by have := layout.signatures.hBounds; scalar_tac))
    rw [actual]
    exact ⟨_, rfl, by simpa using value, table, safe, spent, transition⟩
  have unchanged (stable : StableSlot basis storage ⟨position.val, inside⟩) :
      Transition basis storage state ⟨position.val, inside⟩ storage removed :=
    ⟨state, 0, represented, .nil state, counted.symm, fun _ => ⟨rfl, stable⟩⟩
  simp only [sweepBody, dense.saturation.sweep_loop.body, Access.signature_selection, inside, ite_true, bind_tc_ok]
  obtain ⟨result, charged, cost⟩ := spend initial
  rw [charged]
  simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
  cases result with
  | Err refusal =>
    simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
    exact ⟨_, rfl, rfl, preserves_refl _ _ _, Or.inl ⟨cost.1, by have := cost.2; unfold sourceWork; omega⟩⟩
  | Ok chargedBudget =>
    have chargedCost : Spent initial chargedBudget 1 := ⟨by omega, by omega⟩
    have rawInside := lt_of_lt_of_le inside represented.capacity
    rw [slice_index storage position none rawInside]
    simp only [bind_tc_ok]
    cases entry : storage.val.getD position.val none with
    | some previous =>
      simp only [core.option.Option.is_none, Option.isNone]
      apply advance storage scratch removed chargedBudget (table_frame_refl _ _) (preserves_refl _ _ _)
        (spent_mono chargedCost (by unfold sourceWork; omega))
      apply unchanged
      intro pending
      rw [entry] at pending
      cases pending
    | none =>
      simp only [core.option.Option.is_none, Option.isNone, ite_true]
      obtain ⟨⟨result, after⟩, selected, safe, outcome⟩ :=
        selection_run basis storage represented.capacity position inside scratch chargedBudget
      rw [selected]
      simp only [bind_tc_ok, uncurry_apply_pair]
      cases result with
      | Err refusal =>
        simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, bind_tc_ok]
        exact ⟨_, rfl, rfl, safe, refused_mono (refused_after chargedCost outcome) (by unfold sourceWork; omega)⟩
      | Ok pair =>
        rcases pair with ⟨selectedReason, rest⟩
        simp only [bind_tc_ok, uncurry_apply_pair]
        obtain ⟨consumed, law⟩ := outcome
        have spentSelection := spent_trans chargedCost consumed
        cases selectedReason with
        | none =>
          apply advance storage after removed rest (table_frame_refl _ _) safe
            (spent_mono spentSelection (by unfold sourceWork; omega)) (unchanged (fun _ => law))
        | some implication =>
          obtain ⟨lawful, reason, located, removable⟩ := selected_removable represented ⟨position.val, inside⟩ implication entry law
          obtain ⟨rank, addition, rankValue⟩ := checked_rank basis state _ reason removable removed counted
          simp only [addition, lift, bind_tc_ok]
          obtain ⟨result, charged, cost⟩ := spend rest
          rw [charged]
          simp only [bind_tc_ok]
          cases result with
          | Err refusal =>
            simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              core.convert.FromSame.from, bind_tc_ok]
            have refused : Refused layout.subject.query.formula.nodes.val.length scratch.val.length rest 1 refusal :=
              Or.inl ⟨cost.1, by have := cost.2; omega⟩
            exact ⟨_, rfl, rfl, safe, refused_mono (refused_after spentSelection refused) (by unfold sourceWork; omega)⟩
          | Ok finalBudget =>
            have insertionCost : Spent rest finalBudget 1 := ⟨by omega, by omega⟩
            let inserted : dense.certificate.DenseExclusion := ⟨implication, rank⟩
            rw [slice_update storage position (some inserted) rawInside]
            simp only [bind_tc_ok]
            apply advance (storage.setAtNat position.val (some inserted)) after rank finalBudget
              (table_frame_update _ (table_frame_refl _ _) inside rawInside) safe
              (spent_mono (spent_trans spentSelection insertionCost) (by unfold sourceWork; omega))
            refine ⟨Signature.Serial.remove basis.code state _ reason removable, 1,
              inserted_represents basis storage state represented ⟨position.val, inside⟩ lawful reason removable
                inserted rankValue located, ?_, rankValue.symm, ?_⟩
            · exact .step state _ reason removable (.nil _)
            · intro impossible
              cases impossible

end Intuit.Dense.Saturation

/-- info: 'Intuit.Dense.Saturation.checked_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Saturation.checked_rank

/-- info: 'Intuit.Dense.Saturation.source_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Saturation.source_step
