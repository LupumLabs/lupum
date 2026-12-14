import Intuit.Dense.CaseAssignment

/-! A successful scan has checked every numbered slot with one owned work allowance. -/

namespace Intuit.Dense.Cases

open Aeneas Aeneas.Std Result ControlFlow WP intuit

abbrev scanWork (layout : dense.DenseLayout) := layout.cases.val * (1 + caseWork layout)

theorem scan_run (layout : dense.DenseLayout) (exclusions : Admission.Exclusions) (reasons : Admission.Reasons)
    (length : reasons.val.length = layout.cases.val) (claim : dense.universal.DenseClaim)
    (law : Fin layout.cases.val → Prop)
    (checked : ∀ (position : Std.Usize) (inside : position.val < layout.cases.val)
      (reconstruction scratch : Slice Bool) (initial : error.Budget),
      required layout ≤ reconstruction.val.length → nodes layout ≤ scratch.val.length →
      ∃ pair, dense.universal.case ⟨layout, position⟩ exclusions
        (reasons.val.getD position.val .Conclusion) claim reconstruction scratch initial = ok pair ∧
        Outcome layout reconstruction scratch initial (caseWork layout) (law ⟨position.val, inside⟩) pair)
    (reconstruction scratch : Slice Bool)
    (capacity : required layout ≤ reconstruction.val.length)
    (scratchCapacity : nodes layout ≤ scratch.val.length) (initial : error.Budget) :
    ∃ pair, dense.universal.scan layout exclusions reasons claim reconstruction scratch initial = ok pair ∧
      Outcome layout reconstruction scratch initial (scanWork layout) (∀ i, law i) pair := by
  unfold dense.universal.scan dense.universal.scan_loop
  let inv := fun state : Std.Usize × Slice Bool × Slice Bool × error.Budget =>
    state.1.val ≤ layout.cases.val ∧
    Preserves reconstruction state.2.1 0 (required layout) ∧
    Preserves scratch state.2.2.1 0 (nodes layout) ∧
    Exclusions.Spent initial state.2.2.2 (state.1.val * (1 + caseWork layout)) ∧
    ∀ i : Fin layout.cases.val, i.val < state.1.val → law i
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun state => layout.cases.val - state.1.val)
  · rintro ⟨position, current, decoded, budget⟩ ⟨bound, framed, decodedFrame, spent, verifiedPrefix⟩
    dsimp only at bound framed decodedFrame spent verifiedPrefix ⊢
    rw [dense.universal.scan_loop.body]
    rw [Access.assignment_selection]
    by_cases inside : position.val < layout.cases.val
    · simp only [inside, ite_true, bind_tc_ok]
      have slotBound : (position.val + 1) * (1 + caseWork layout) ≤ scanWork layout :=
        Nat.mul_le_mul_right _ inside
      have strictBound : position.val * (1 + caseWork layout) < scanWork layout :=
        Nat.mul_lt_mul_of_pos_right inside (by omega)
      obtain ⟨charged, chargeRun, cost⟩ := spend budget
      rw [chargeRun]
      simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
      cases charged with
      | Err refusal =>
        simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, bind_tc_ok, spec_ok]
        refine ⟨framed, decodedFrame, cost.1, ?_⟩
        have used := spent.2
        omega
      | Ok middle =>
        have chargeSpent : Exclusions.Spent budget middle 1 := ⟨by omega, by omega⟩
        have chargedSpent := Exclusions.spent_trans spent chargeSpent
        rw [slice_index reasons position .Conclusion (by omega)]
        simp only [bind_tc_ok]
        obtain ⟨⟨result, after, scratchAfter⟩, actual, rowFrame, scratchFrame, outcome⟩ :=
          checked position inside current decoded middle (by rw [framed.1]; exact capacity)
            (by rw [decodedFrame.1]; exact scratchCapacity)
        rw [actual]
        simp only [bind_tc_ok, uncurry_apply_pair]
        have allFramed := preserves_trans framed rowFrame
        have allDecoded := preserves_trans decodedFrame scratchFrame
        cases result with
        | Err refusal =>
          simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            core.convert.FromSame.from, bind_tc_ok, spec_ok]
          refine ⟨allFramed, allDecoded, outcome.1, ?_⟩
          have used := chargedSpent.2
          have short := outcome.2
          nlinarith
        | Ok pair =>
          rcases pair with ⟨flag, rest⟩
          obtain ⟨caseSpent, correct⟩ := outcome
          have totalSpent : Exclusions.Spent initial rest ((position.val + 1) * (1 + caseWork layout)) :=
            Exclusions.spent_mono (Exclusions.spent_trans chargedSpent caseSpent) (by nlinarith)
          cases flag with
          | false =>
            simp only [bind_tc_ok]
            refine ⟨allFramed, allDecoded, Exclusions.spent_mono totalSpent slotBound, ?_⟩
            simp only [Bool.false_eq_true, false_iff]
            exact fun all => Bool.false_ne_true (correct.mpr (all ⟨position.val, inside⟩))
          | true =>
            simp only [bind_tc_ok]
            obtain ⟨next, advanced, nextSpec⟩ := spec_imp_exists
              (Std.Usize.add_spec (x := position) (y := 1#usize) (by have := layout.cases.hmax; scalar_tac))
            have nextPosition : next.val = position.val + 1 := by simpa using nextSpec
            rw [advanced]
            simp only [bind_tc_ok]
            change (next.val ≤ layout.cases.val ∧
              Preserves reconstruction after 0 (required layout) ∧
              Preserves scratch scratchAfter 0 (nodes layout) ∧
              Exclusions.Spent initial rest (next.val * (1 + caseWork layout)) ∧
              ∀ i : Fin layout.cases.val, i.val < next.val → law i) ∧
              layout.cases.val - next.val < layout.cases.val - position.val
            refine ⟨⟨by omega, allFramed, allDecoded, ?_, ?_⟩, by omega⟩
            · simpa only [nextPosition] using totalSpent
            · intro i before
              by_cases earlier : i.val < position.val
              · exact verifiedPrefix i earlier
              · have same : i = ⟨position.val, inside⟩ := Fin.ext (by change i.val = position.val; omega)
                exact same ▸ correct.mp rfl
    · have finished : position.val = layout.cases.val := by omega
      simp only [inside, ite_false, bind_tc_ok, spec_ok]
      refine ⟨framed, decodedFrame, ?_, ?_⟩
      · simpa only [finished] using spent
      · exact iff_of_true rfl (fun i => verifiedPrefix i (by rw [finished]; exact i.isLt))
  · exact ⟨by simp, preserves_refl _ _ _, preserves_refl _ _ _, ⟨le_rfl, by simp⟩,
      fun _ impossible => by cases impossible⟩

end Intuit.Dense.Cases

/-- info: 'Intuit.Dense.Cases.scan_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Cases.scan_run
