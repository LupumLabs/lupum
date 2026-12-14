import Intuit.Dense.SaturationTarget

/-! Exhausting the numbered target space proves absence, including self-witnesses. -/

namespace Intuit.Dense.Saturation

open Aeneas Aeneas.Std Result ControlFlow WP intuit
open MinervaOrder.Intuitionistic.Finite
open Exclusions

theorem supported_run {layout : dense.DenseLayout} (basis : Basis layout) (raw : Admission.Exclusions)
    (capacity : layout.signatures.val ≤ raw.val.length) (source : Std.Usize)
    (sourceInside : source.val < layout.signatures.val) (reason : basis.code.Implications) (left right : Std.Usize)
    (antecedent : left.val = (basis.code.implicationAt reason).antecedent.val)
    (consequent : right.val = (basis.code.implicationAt reason).consequent.val)
    (scratch : Slice Bool) (initial : error.Budget) :
    ∃ pair, dense.saturation.supported ⟨layout, source⟩ left right raw scratch initial = ok pair ∧
      Outcome layout.subject.query.formula.nodes.val.length scratch initial
        (layout.signatures.val * (1 + 2 * layout.subject.query.formula.nodes.val.length))
        (HasWitness basis raw ⟨source.val, sourceInside⟩ reason) pair := by
  simp only [dense.saturation.supported, dense.saturation.supported_loop]
  let cost := 1 + 2 * layout.subject.query.formula.nodes.val.length
  let law := WitnessAt basis raw ⟨source.val, sourceInside⟩ reason
  let inv := fun state : Slice Bool × error.Budget × Std.Usize =>
    state.2.2.val ≤ layout.signatures.val ∧ Preserves scratch state.1 0 layout.subject.query.formula.nodes.val.length ∧
      Spent initial state.2.1 (state.2.2.val * cost) ∧ ∀ i, i.val < state.2.2.val → ¬law i
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun state => layout.signatures.val - state.2.2.val)
  · rintro ⟨current, budget, position⟩ ⟨bound, preserved, spent, checked⟩
    dsimp only [Prod.fst, Prod.snd] at bound preserved spent checked ⊢
    change WP.spec (supportedBody layout source left right raw current budget position) _
    by_cases inside : position.val < layout.signatures.val
    · obtain ⟨step, actual, outcome⟩ := target_step basis raw capacity source position sourceInside inside
        reason left right antecedent consequent current budget
      rw [actual]
      simp only [spec_ok]
      have costBound : position.val * cost + cost ≤ layout.signatures.val * cost := by
        calc
          _ = (position.val + 1) * cost := by simp only [Nat.add_mul, Nat.one_mul]
          _ ≤ _ := Nat.mul_le_mul_right cost inside
      cases step with
      | cont state =>
        rcases state with ⟨after, rest, next⟩
        obtain ⟨advanced, safe, consumed, absent⟩ := outcome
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
          simpa only [same] using absent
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
          obtain ⟨rfl, consumed, witness⟩ := outcome
          exact ⟨spent_mono (spent_trans spent consumed) costBound,
            iff_of_true rfl ⟨⟨position.val, inside⟩, witness⟩⟩
    · have finished : position.val = layout.signatures.val := by omega
      simp only [supportedBody, dense.saturation.supported_loop.body, dense.access.DenseSignature.impl.layout,
        Access.signature_selection, inside, ite_false, bind_tc_ok, spec_ok, Outcome]
      refine ⟨preserved, by simpa only [finished] using spent, iff_of_false Bool.false_ne_true ?_⟩
      rintro ⟨i, witness⟩
      exact checked i (by rw [finished]; exact i.isLt) witness
  · exact ⟨by simp, preserves_refl _ _ _, ⟨by simp, by simp⟩, fun _ impossible => by cases impossible⟩

end Intuit.Dense.Saturation

/-- info: 'Intuit.Dense.Saturation.supported_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Saturation.supported_run
