import Intuit.Dense.ExclusionBasis

/-! Repeated decoding and local-law scans consume the same owned budget. -/

namespace Intuit.Dense.Exclusions

open Aeneas Aeneas.Std Result intuit
open MinervaOrder.Intuitionistic.Finite

def ValuesMeaning {layout : dense.DenseLayout} (basis : Basis layout)
    (index : Fin layout.signatures.val) (values : Slice Bool) : Prop :=
  values.val.length = layout.subject.query.formula.nodes.val.length ∧
    ∀ i : Fin layout.subject.query.formula.nodes.val.length,
      values.val.getD i.val false = Signature.values basis.code (basis.key index) i

theorem decode_run {layout : dense.DenseLayout} (basis : Basis layout) (position : Std.Usize)
    (inside : position.val < layout.signatures.val) (scratch : Slice Bool) (initial : error.Budget) :
    ∃ pair, dense.decode.DenseSignature.decode_with_budget ⟨layout, position⟩ scratch initial = ok pair ∧
      Preserves scratch pair.2 0 layout.subject.query.formula.nodes.val.length ∧
      match pair.1 with
      | .Err refusal => Refused layout.subject.query.formula.nodes.val.length scratch.val.length initial
          layout.subject.query.formula.nodes.val.length refusal
      | .Ok (decoded, rest) => Spent initial rest layout.subject.query.formula.nodes.val.length ∧
          decoded.signature = ⟨layout, position⟩ ∧ ValuesMeaning basis ⟨position.val, inside⟩ decoded.values := by
  let selected : dense.access.DenseSignature := ⟨layout, position⟩
  have valid : Access.ValidSignature selected := ⟨basis.sized, inside⟩
  obtain ⟨⟨result, after⟩, actual, outcome⟩ := Decode.budget_run selected valid basis.checked scratch initial
  refine ⟨_, actual, Decode.budget_preserves selected valid basis.checked scratch after initial result actual, ?_⟩
  cases result with
  | Err refusal =>
    rcases outcome with storage | work
    · exact Or.inr ⟨storage.1, Slice.len layout.subject.query.formula.nodes, Slice.len scratch, rfl, rfl, storage.2.2⟩
    · exact Or.inl ⟨work.2.2.1, work.2.1⟩
  | Ok pair =>
    rcases pair with ⟨decoded, rest⟩
    obtain ⟨retained, length, meaning⟩ := Decode.budget_semantic selected valid basis.checked scratch after
      initial rest decoded actual
    have cost : rest.remaining.val + layout.subject.query.formula.nodes.val.length = initial.remaining.val := outcome.2.1
    exact ⟨⟨by omega, by omega⟩, retained, length, meaning⟩

theorem locality_run {layout : dense.DenseLayout} (basis : Basis layout) (position : Std.Usize)
    (inside : position.val < layout.signatures.val) (decoded : dense.decode.DenseValues)
    (retained : decoded.signature = ⟨layout, position⟩)
    (meaning : ValuesMeaning basis ⟨position.val, inside⟩ decoded.values) (initial : error.Budget) :
    ∃ result, dense.locality.scan decoded initial = ok result ∧
      match result with
      | .Err refusal => refusal = workRefusal ∧ initial.remaining.val < layout.subject.query.formula.nodes.val.length
      | .Ok (flag, rest) => Spent initial rest layout.subject.query.formula.nodes.val.length ∧
          (flag = true ↔ Signature.Local basis.code (basis.key ⟨position.val, inside⟩)) := by
  have valid := Decode.nodesValid ⟨layout, position⟩ basis.checked
  have decodedValid : Intuit.Formula.Valid decoded.signature.layout.subject.query.formula.atoms.val
      decoded.signature.layout.subject.query.formula.nodes := by rw [retained]; exact valid
  have capacity : decoded.signature.layout.subject.query.formula.nodes.val.length ≤ decoded.values.val.length := by
    rw [retained, meaning.1]
  have law : Locality.Prefix layout.subject.query.formula.nodes decoded.values
      layout.subject.query.formula.nodes.val.length ↔
      Signature.Local basis.code (basis.key ⟨position.val, inside⟩) := by
    exact (Locality.prefix_iff_implications _ (Frontier.Check.subject layout.subject basis.checked).nodes decoded.values).trans
      (Predicates.local_values ⟨layout, position⟩ ⟨basis.sized, inside⟩ basis.checked decoded.values meaning.2).symm
  obtain ⟨result, actual, outcome⟩ := Locality.scan_run decoded decodedValid capacity initial
  rw [retained] at outcome
  refine ⟨result, actual, ?_⟩
  cases result with
  | Err refusal => exact ⟨outcome.1, outcome.2.1⟩
  | Ok pair =>
    rcases pair with ⟨flag, rest⟩
    cases flag with
    | true =>
      have cost : rest.remaining.val + layout.subject.query.formula.nodes.val.length = initial.remaining.val := outcome.1
      exact ⟨⟨by omega, by omega⟩, iff_of_true rfl (law.mp outcome.2)⟩
    | false =>
      obtain ⟨i, before, _, bad, spent⟩ := outcome
      have before : i < layout.subject.query.formula.nodes.val.length := before
      have cost : rest.remaining.val + (i + 1) = initial.remaining.val := spent
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      simp only [Bool.false_eq_true, false_iff]
      intro lawful
      have := law.mpr lawful i before
      simp only [bad, Bool.false_eq_true] at this

end Intuit.Dense.Exclusions

/-- info: 'Intuit.Dense.Exclusions.decode_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Exclusions.decode_run

/-- info: 'Intuit.Dense.Exclusions.locality_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Exclusions.locality_run
