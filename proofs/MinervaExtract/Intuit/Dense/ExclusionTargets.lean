import Intuit.Dense.ExclusionTarget

/-! Target iteration covers the complete signature vocabulary under a shared work bound. -/

namespace Intuit.Dense.Exclusions

open Aeneas Aeneas.Std Result ControlFlow WP intuit
open MinervaOrder.Intuitionistic.Finite

theorem targets_run {layout : dense.DenseLayout} (basis : Basis layout) {raw : Admission.Exclusions}
    (meaning : TableMeaning basis raw) (source : Std.Usize) (sourceInside : source.val < layout.signatures.val)
    (entry : dense.certificate.DenseExclusion) (semantic : Signature.Exclusion basis.code)
    (rank : semantic.rank.val = entry.rank.val) (left right : Std.Usize)
    (antecedent : left.val = (basis.code.implicationAt semantic.reason).antecedent.val)
    (consequent : right.val = (basis.code.implicationAt semantic.reason).consequent.val)
    (scratch : Slice Bool) (initial : error.Budget) :
    ∃ pair, dense.exclusions.targets ⟨layout, source⟩ entry left right raw scratch initial = ok pair ∧
      Outcome layout.subject.query.formula.nodes.val.length scratch initial
        (layout.signatures.val * (1 + 2 * layout.subject.query.formula.nodes.val.length))
        (∀ i, TargetLaw basis.code meaning.table (basis.key ⟨source.val, sourceInside⟩) semantic (basis.key i)) pair := by
  simp only [dense.exclusions.targets, dense.access.DenseSignature.impl.layout,
    dense.access.DenseSignature.impl.index, bind_tc_ok, dense.exclusions.targets_loop]
  let cost := 1 + 2 * layout.subject.query.formula.nodes.val.length
  let law := fun i => TargetLaw basis.code meaning.table (basis.key ⟨source.val, sourceInside⟩) semantic (basis.key i)
  let inv := fun state : Std.Usize × Slice Bool × error.Budget =>
    state.1.val ≤ layout.signatures.val ∧ Preserves scratch state.2.1 0 layout.subject.query.formula.nodes.val.length ∧
      Spent initial state.2.2 (state.1.val * cost) ∧ ∀ i, i.val < state.1.val → law i
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun state => layout.signatures.val - state.1.val)
  · rintro ⟨position, current, budget⟩ ⟨bound, preserved, spent, checked⟩
    dsimp only [Prod.fst, Prod.snd] at bound preserved spent checked ⊢
    change WP.spec (targetBody layout entry left right raw source position current budget) _
    by_cases inside : position.val < layout.signatures.val
    · obtain ⟨step, actual, outcome⟩ := target_step basis meaning source position sourceInside inside
        entry semantic rank left right antecedent consequent current budget
      rw [actual]
      simp only [spec_ok]
      have costBound : position.val * cost + cost ≤ layout.signatures.val * cost := by
        calc
          _ = (position.val + 1) * cost := by simp only [Nat.add_mul, Nat.one_mul]
          _ ≤ _ := Nat.mul_le_mul_right cost inside
      cases step with
      | cont state =>
        rcases state with ⟨next, after, rest⟩
        obtain ⟨advanced, safe, consumed, lawful⟩ := outcome
        have totalSpent : Spent initial rest (next.val * cost) := by
          rw [advanced, Nat.add_mul, Nat.one_mul]
          exact spent_trans spent consumed
        refine ⟨⟨by dsimp; omega, preserves_trans preserved safe, totalSpent, ?_⟩, by dsimp; omega⟩
        intro i before
        by_cases earlier : i.val < position.val
        · exact checked i earlier
        · have same : i = ⟨position.val, inside⟩ := by
            apply Fin.ext
            change i.val = position.val
            dsimp at before
            omega
          simpa only [same] using lawful
      | done pair =>
        rcases pair with ⟨result, after⟩
        obtain ⟨safe, outcome⟩ := outcome
        refine ⟨preserves_trans preserved safe, ?_⟩
        cases result with
        | Err refusal =>
          have refused : Refused layout.subject.query.formula.nodes.val.length scratch.val.length budget cost refusal := by
            simpa only [preserved.1] using outcome
          exact refused_mono (refused_after spent refused) costBound
        | Ok pair =>
          rcases pair with ⟨flag, rest⟩
          obtain ⟨rfl, consumed, failed⟩ := outcome
          exact ⟨spent_mono (spent_trans spent consumed) costBound,
            iff_of_false Bool.false_ne_true (fun all => failed (all ⟨position.val, inside⟩))⟩
    · have finished : position.val = layout.signatures.val := by omega
      simp only [targetBody, dense.exclusions.targets_loop.body, Access.signature_selection, inside,
        ite_false, bind_tc_ok, spec_ok, Outcome]
      exact ⟨preserved, by simpa only [finished] using spent,
        iff_of_true True.intro (fun i => checked i (by rw [finished]; exact i.isLt))⟩
  · exact ⟨by simp, preserves_refl _ _ _, ⟨by simp, by simp⟩, fun _ impossible => by cases impossible⟩

end Intuit.Dense.Exclusions

/-- info: 'Intuit.Dense.Exclusions.targets_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Exclusions.targets_run
