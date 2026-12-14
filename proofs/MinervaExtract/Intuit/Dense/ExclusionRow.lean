import Intuit.Dense.ExclusionSource
import Intuit.Dense.ExclusionTargets

/-! A row verdict covers its false reason bit and every local witness at a strictly lower rank. -/

namespace Intuit.Dense.Exclusions

open Aeneas Aeneas.Std Result intuit
open MinervaOrder.Intuitionistic.Finite

def rowCost (layout : dense.DenseLayout) : ℕ :=
  2 * layout.subject.query.formula.nodes.val.length +
    layout.signatures.val * (1 + 2 * layout.subject.query.formula.nodes.val.length)

theorem row_run {layout : dense.DenseLayout} (basis : Basis layout) {raw : Admission.Exclusions}
    (meaning : TableMeaning basis raw) (position : Std.Usize) (inside : position.val < layout.signatures.val)
    (scratch : Slice Bool) (initial : error.Budget) :
    ∃ pair, dense.exclusions.row layout position (raw.val.getD position.val none) raw scratch initial = ok pair ∧
      Outcome layout.subject.query.formula.nodes.val.length scratch initial (rowCost layout)
        (meaning.Slot ⟨position.val, inside⟩) pair := by
  have represents := meaning.represents ⟨position.val, inside⟩
  cases slot : meaning.table[(basis.index ⟨position.val, inside⟩).val] with
  | none =>
    rw [slot] at represents
    have empty : raw.val.getD position.val none = none := represents
    simp only [dense.exclusions.row, empty]
    refine ⟨_, rfl, preserves_refl _ _ _, ⟨le_rfl, by omega⟩, iff_of_true rfl ?_⟩
    simp only [TableMeaning.Slot, SlotLaw, slot]
  | some semantic =>
    rw [slot] at represents
    obtain ⟨entry, rawSlot, rank, coordinate⟩ := represents
    simp only [dense.exclusions.row, rawSlot, Access.signature_selection, inside, ite_true, bind_tc_ok]
    obtain ⟨⟨result, after⟩, classified, preserved, outcome⟩ := classify_run basis position inside entry semantic
      ⟨entry, rfl, rank, coordinate⟩ scratch initial
    rw [classified]
    simp only [bind_tc_ok, uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch]
    cases result with
    | Err refusal =>
      simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from, bind_tc_ok]
      exact ⟨_, rfl, preserved, refused_mono outcome (by unfold rowCost; omega)⟩
    | Ok pair =>
      rcases pair with ⟨state, middle⟩
      simp only [bind_tc_ok, uncurry_apply_pair]
      obtain ⟨classifiedCost, classifiedLaw⟩ := outcome
      cases state with
      | Ignored =>
        refine ⟨_, rfl, preserved, spent_mono classifiedCost (by unfold rowCost; omega), iff_of_true rfl ?_⟩
        simp only [TableMeaning.Slot, SlotLaw, slot]
        exact fun lawful => False.elim (classifiedLaw lawful)
      | Invalid =>
        refine ⟨_, rfl, preserved, spent_mono classifiedCost (by unfold rowCost; omega), iff_of_false Bool.false_ne_true ?_⟩
        intro checked
        simp only [TableMeaning.Slot, SlotLaw, slot] at checked
        have failed : (basis.key ⟨position.val, inside⟩).2 semantic.reason = false := (checked classifiedLaw.1).1
        simp only [classifiedLaw.2, Bool.true_eq_false] at failed
      | Witnesses left right =>
        obtain ⟨lawful, falseReason, antecedent, consequent⟩ := classifiedLaw
        obtain ⟨⟨result, final⟩, actual, safe, outcome⟩ := targets_run basis meaning position inside entry semantic rank
          left right antecedent consequent after middle
        refine ⟨_, actual, preserves_trans preserved safe, ?_⟩
        cases result with
        | Err refusal =>
          have refused : Refused layout.subject.query.formula.nodes.val.length scratch.val.length middle
              (layout.signatures.val * (1 + 2 * layout.subject.query.formula.nodes.val.length)) refusal := by
            simpa only [preserved.1] using outcome
          exact refused_after classifiedCost refused
        | Ok pair =>
          rcases pair with ⟨flag, rest⟩
          refine ⟨spent_trans classifiedCost outcome.1, outcome.2.trans ?_⟩
          simp only [TableMeaning.Slot, SlotLaw, slot]
          constructor
          · intro checked _
            refine ⟨falseReason, ?_⟩
            intro target
            obtain ⟨i, rfl⟩ := basis.key_surjective target
            exact checked i
          · intro checked i
            exact (checked lawful).2 (basis.key i)

end Intuit.Dense.Exclusions

/-- info: 'Intuit.Dense.Exclusions.row_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Exclusions.row_run
