import Intuit.Dense.ExclusionDecode

/-! One target visit either advances its witness law or returns a concrete failure. -/

namespace Intuit.Dense.Exclusions

open Aeneas Aeneas.Std Result ControlFlow WP intuit
open MinervaOrder.Intuitionistic.Finite

abbrev targetBody (layout : dense.DenseLayout) (entry : dense.certificate.DenseExclusion)
    (left right : Std.Usize) (raw : Admission.Exclusions) (source position : Std.Usize)
    (scratch : Slice Bool) (budget : error.Budget) :=
  dense.exclusions.targets_loop.body entry left right raw
    layout.subject.observation.reachability.rows.prefixes layout.subject.observation.reachability.rows.entries
    layout.subject.observation.reachability.frame.worlds layout.subject.observation.reachability.frame.access
    layout.subject.observation.atoms layout.subject.observation.values layout.subject.query.model.frame.worlds
    layout.subject.query.model.frame.access layout.subject.query.model.atoms layout.subject.query.model.values
    layout.subject.query.formula.atoms layout.subject.query.formula.nodes layout.subject.query.world layout.subject.query.cells
    layout.implications layout.pending_worlds layout.signature_bits layout.assignment_bits layout.signatures layout.cases
    layout.sizing_work source position scratch budget

def TargetStep (nodes : ℕ) (position : Std.Usize) (scratch : Slice Bool) (initial : error.Budget) (law : Prop) :
    ControlFlow (Std.Usize × Slice Bool × error.Budget)
      (core.result.Result (Bool × error.Budget) error.Refusal × Slice Bool) → Prop
  | .cont (next, after, rest) => next.val = position.val + 1 ∧ Preserves scratch after 0 nodes ∧
      Spent initial rest (1 + 2 * nodes) ∧ law
  | .done (result, after) => Preserves scratch after 0 nodes ∧
      match result with
      | .Err refusal => Refused nodes scratch.val.length initial (1 + 2 * nodes) refusal
      | .Ok (flag, rest) => flag = false ∧ Spent initial rest (1 + 2 * nodes) ∧ ¬law

theorem target_step {layout : dense.DenseLayout} (basis : Basis layout) {raw : Admission.Exclusions}
    (meaning : TableMeaning basis raw) (source position : Std.Usize)
    (sourceInside : source.val < layout.signatures.val) (inside : position.val < layout.signatures.val)
    (entry : dense.certificate.DenseExclusion) (semantic : Signature.Exclusion basis.code)
    (rank : semantic.rank.val = entry.rank.val) (left right : Std.Usize)
    (antecedent : left.val = (basis.code.implicationAt semantic.reason).antecedent.val)
    (consequent : right.val = (basis.code.implicationAt semantic.reason).consequent.val)
    (scratch : Slice Bool) (initial : error.Budget) :
    ∃ step, targetBody layout entry left right raw source position scratch initial = ok step ∧
      TargetStep layout.subject.query.formula.nodes.val.length position scratch initial
        (TargetLaw basis.code meaning.table (basis.key ⟨source.val, sourceInside⟩) semantic
          (basis.key ⟨position.val, inside⟩)) step := by
  let law := TargetLaw basis.code meaning.table (basis.key ⟨source.val, sourceInside⟩) semantic
    (basis.key ⟨position.val, inside⟩)
  have advance (after : Slice Bool) (rest : error.Budget)
      (preserved : Preserves scratch after 0 layout.subject.query.formula.nodes.val.length)
      (spent : Spent initial rest (1 + 2 * layout.subject.query.formula.nodes.val.length)) (checked : law) :
      ∃ step : ControlFlow (Std.Usize × Slice Bool × error.Budget)
          (core.result.Result (Bool × error.Budget) error.Refusal × Slice Bool),
        (do let next ← position + 1#usize; ok (cont (next, after, rest))) = ok step ∧
        TargetStep layout.subject.query.formula.nodes.val.length position scratch initial law step := by
    obtain ⟨next, actual, value⟩ := spec_imp_exists
      (Std.Usize.add_spec (x := position) (y := 1#usize) (by have := layout.signatures.hBounds; scalar_tac))
    rw [actual]
    exact ⟨_, rfl, by simpa using value, preserved, spent, checked⟩
  simp only [targetBody, dense.exclusions.targets_loop.body, Access.signature_selection, inside, ite_true, bind_tc_ok]
  obtain ⟨result, charged, cost⟩ := spend initial
  rw [charged]
  simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
  cases result with
  | Err refusal =>
    simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
    exact ⟨_, rfl, preserves_refl _ _ _, Or.inl ⟨cost.1, by have := cost.2; omega⟩⟩
  | Ok chargedBudget =>
    have chargedCost : Spent initial chargedBudget 1 := ⟨by omega, by omega⟩
    simp only [bind_tc_ok, lift]
    by_cases contained : source &&& position = source
    · simp only [if_pos contained]
      obtain ⟨⟨result, after⟩, decoding, preserved, outcome⟩ := decode_run basis position inside scratch chargedBudget
      rw [decoding]
      simp only [bind_tc_ok, uncurry_apply_pair]
      cases result with
      | Err refusal =>
        simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, bind_tc_ok]
        exact ⟨_, rfl, preserved, refused_mono (refused_after chargedCost outcome) (by omega)⟩
      | Ok pair =>
        rcases pair with ⟨decoded, middle⟩
        simp only [bind_tc_ok, uncurry_apply_pair]
        obtain ⟨decodeSpent, retained, values⟩ := outcome
        have spentDecode := spent_trans chargedCost decodeSpent
        obtain ⟨result, scanned, outcome⟩ := locality_run basis position inside decoded retained values middle
        rw [scanned]
        simp only [bind_tc_ok]
        cases result with
        | Err refusal =>
          simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            core.convert.FromSame.from, bind_tc_ok]
          exact ⟨_, rfl, preserved, refused_mono (refused_after spentDecode (Or.inl outcome)) (by omega)⟩
        | Ok pair =>
          rcases pair with ⟨flag, rest⟩
          simp only [bind_tc_ok, uncurry_apply_pair, dense.decode.DenseValues.impl.values]
          obtain ⟨scanSpent, lawful⟩ := outcome
          have spent : Spent initial rest (1 + 2 * layout.subject.query.formula.nodes.val.length) :=
            spent_mono (spent_trans spentDecode scanSpent) (by omega)
          have leftInside : left.val < decoded.values.val.length := by
            rw [values.1, antecedent]; exact (basis.code.implicationAt semantic.reason).antecedent.isLt
          have rightInside : right.val < decoded.values.val.length := by
            rw [values.1, consequent]; exact (basis.code.implicationAt semantic.reason).consequent.isLt
          have rawInside : position.val < raw.val.length := by rw [meaning.length]; exact inside
          have tableInside : position.val < 2 ^ (layout.subject.observation.atoms.val + basis.code.impCount) :=
            (basis.index ⟨position.val, inside⟩).isLt
          have witness : Signature.Witness basis.code (basis.key ⟨source.val, sourceInside⟩) semantic.reason
              (basis.key ⟨position.val, inside⟩) ↔ source &&& position = source ∧
              decoded.values.val.getD (basis.code.implicationAt semantic.reason).antecedent.val false = true ∧
              decoded.values.val.getD (basis.code.implicationAt semantic.reason).consequent.val false = false :=
            Predicates.witness_values layout basis.checked source position
              ⟨basis.sized, sourceInside⟩ ⟨basis.sized, inside⟩ semantic.reason decoded.values values.2
          have lawIff : law ↔ flag = true → decoded.values.val.getD left.val false = true →
              decoded.values.val.getD right.val false = false →
              CertificateCheck.precedes semantic meaning.table[position.val] = true := by
            dsimp only [law, TargetLaw]
            rw [←lawful, witness, ←antecedent, ←consequent]
            simp only [Basis.key, Equiv.apply_symm_apply, Basis.index, contained, true_and, and_imp]
          simp only [slice_index decoded.values left false leftInside,
            slice_index decoded.values right false rightInside, slice_index raw position none rawInside,
            precedes_run basis entry semantic rank _ _ (meaning.represents ⟨position.val, inside⟩), Basis.index, bind_tc_ok]
          cases flag <;> cases leftValue : decoded.values.val.getD left.val false <;>
            cases rightValue : decoded.values.val.getD right.val false <;>
            cases predecessor : CertificateCheck.precedes semantic meaning.table[position.val] <;>
            simp only [Bool.false_eq_true, ite_false, ite_true]
          all_goals first
            | exact advance after rest preserved spent (lawIff.mpr (by simp only [leftValue, rightValue, predecessor,
                Bool.false_eq_true, Bool.true_eq_false, false_implies, implies_true, true_implies]))
            | exact ⟨_, rfl, preserved, rfl, spent, fun h => by
                have failed := lawIff.mp h rfl leftValue rightValue
                simp only [predecessor, Bool.false_eq_true] at failed⟩
    · simp only [if_neg contained]
      apply advance scratch chargedBudget (preserves_refl _ _ _) (spent_mono chargedCost (by omega))
      intro _ witness
      exact False.elim (contained ((Inclusion.numbered basis.code source position
        (basis.index ⟨source.val, sourceInside⟩).isLt (basis.index ⟨position.val, inside⟩).isLt).mp witness.1))

end Intuit.Dense.Exclusions

/-- info: 'Intuit.Dense.Exclusions.target_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Exclusions.target_step
