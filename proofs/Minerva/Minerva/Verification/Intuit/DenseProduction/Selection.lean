import Minerva.Verification.Intuit.DenseProduction.Targets

/-! Selection uses one reconstruction and the retained exclusion numbering. -/

namespace Minerva.Verification.Intuit.DenseProduction

open Aeneas Aeneas.Std Result ControlFlow WP intuit
open _root_.Intuit _root_.Intuit.Dense
open MinervaOrder.Intuitionistic.Finite

noncomputable def rowSlots (rows : dense.reconstruct.DenseRows) (source : Std.Usize) :
    Slice (Option Std.Usize) :=
  ⟨(Cases.recorded rows).entries.val.slice (Intuit.Rows.boundary (Cases.recorded rows) source.val).val
    (Intuit.Rows.header (Cases.recorded rows) source.val).«end».val, by
      simp only [List.slice, List.length_take, List.length_drop]
      have := (Cases.recorded rows).entries.property
      omega⟩

noncomputable def profileNumber (rows : dense.reconstruct.DenseRows)
    (checked : Frontier.Query.Valid (Profile.subject rows)) (source : Std.Usize) : ℕ :=
  ((StorageNumbering.signatureIndex (BoundaryCoverage.program (Profile.subject rows) checked))
    (Profile.rowProfile rows checked source)).val

noncomputable def worldPlan (rows : dense.reconstruct.DenseRows)
    (checked : Frontier.Query.Valid (Profile.subject rows)) (exclusions : Admission.Exclusions)
    (source : Std.Usize) : ℕ × Option dense.certificate.DenseReason := by
  classical
  exact
    if Signature.Local (BoundaryCoverage.program (Profile.subject rows) checked)
        (Profile.rowProfile rows checked source) then
      if (exclusions.val.getD (profileNumber rows checked source) none).isSome then
        (localProfileWork rows checked source, some (.Excluded source))
      else
        let targets := targetPlan rows checked source (rowSlots rows source)
        (localProfileWork rows checked source + targets.1, targets.2.map (.Nonpersistent source))
    else (localProfileWork rows checked source, some (.InvalidLocal source))

noncomputable def worldEntry (rows : dense.reconstruct.DenseRows)
    (checked : Frontier.Query.Valid (Profile.subject rows)) (exclusions : Admission.Exclusions)
    (source : ℕ) : ℕ × Option dense.certificate.DenseReason :=
  if inside : source < (Profile.worlds rows).val then
    let raw : Std.Usize := ⟨source, by have := (Profile.worlds rows).hmax; omega⟩
    let selected := worldPlan rows checked exclusions raw
    (1 + selected.1, selected.2)
  else (0, none)

noncomputable def worldsPlan (rows : dense.reconstruct.DenseRows)
    (checked : Frontier.Query.Valid (Profile.subject rows)) (exclusions : Admission.Exclusions) :
    ℕ × Option dense.certificate.DenseReason :=
  search (worldEntry rows checked exclusions) (Profile.worlds rows).val 0

noncomputable def selectPlan (rows : dense.reconstruct.DenseRows)
    (checked : Frontier.Query.Valid (Profile.subject rows))
    (exclusions : Admission.Exclusions) (claim : dense.universal.DenseClaim) :
    ℕ × Option dense.certificate.DenseReason := by
  classical
  exact
    if Reconstruct.values rows.assignment checked
        (Evaluation.root (Frontier.Check.subject (Profile.subject rows) checked))
        (BoundaryCoverage.point (Profile.subject rows) checked) = (Cases.request claim).value
    then (0, some .Conclusion)
    else worldsPlan rows (by simpa only [Profile.subject] using checked) exclusions

theorem profile_index (rows : dense.reconstruct.DenseRows)
    (checked : Frontier.Query.Valid (Profile.subject rows)) (world index : Std.Usize)
    (view : Profile.View rows world ⟨rows.assignment.layout, index⟩) :
    index.val = profileNumber rows checked world := by
  have numbered := Profile.numbered rows checked world index view
  have numbers := congrArg (fun key =>
    ((StorageNumbering.signatureIndex (BoundaryCoverage.program (Profile.subject rows) checked)) key).val) numbered
  simpa only [Equiv.apply_symm_apply, Access.signatureIndex, profileNumber] using numbers

theorem rowSlots_selected (rows : dense.reconstruct.DenseRows)
    (checked : Frontier.Query.Valid (Profile.subject rows)) (source : Std.Usize)
    (inside : source.val < (Profile.worlds rows).val) :
    intuit.rows.Rows.row (Cases.recorded rows) source = ok (some (rowSlots rows source)) ∧
      (rowSlots rows source).val.length = Intuit.Rows.length (Cases.recorded rows) source.val := by
  have before : source.val < (Cases.recorded rows).prefixes.val.length := by
    rw [Cases.recorded_worlds rows checked]; exact inside
  obtain ⟨slots, actual, contents, length⟩ :=
    Cases.selected_row (Cases.recorded rows) checked.observation.rows source before
  have same : slots = rowSlots rows source := Subtype.ext contents
  subst slots
  exact ⟨actual, length⟩

theorem world_run (rows : dense.reconstruct.DenseRows)
    (basis : Exclusions.Basis rows.assignment.layout) (exclusions : Admission.Exclusions)
    (length : exclusions.val.length = rows.assignment.layout.signatures.val)
    (storage : (Profile.dag rows).nodes.val.length * (Profile.worlds rows).val ≤ rows.values.val.length)
    (source : Std.Usize) (inside : source.val < (Profile.worlds rows).val)
    (scratch : Slice Bool) (capacity : (Profile.dag rows).nodes.val.length ≤ scratch.val.length)
    (initial : error.Budget) :
    ∃ pair, dense.production.world rows source exclusions scratch initial = ok pair ∧
      Intuit.Preserves scratch pair.2 0 (Profile.dag rows).nodes.val.length ∧
      Exact initial (worldPlan rows basis.checked exclusions source).1
        (worldPlan rows basis.checked exclusions source).2 pair.1 := by
  classical
  obtain ⟨⟨result, after⟩, actual, framed, outcome⟩ :=
    local_profile_exact rows basis.sized basis.checked storage source inside scratch capacity initial
  rw [dense.production.world, actual]
  simp only [bind_tc_ok, uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch]
  cases result with
  | Err refusal =>
      simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from, bind_tc_ok]
      have lower : localProfileWork rows basis.checked source ≤ (worldPlan rows basis.checked exclusions source).1 := by
        unfold worldPlan
        split
        · split <;> dsimp only <;> omega
        · exact le_rfl
      exact ⟨_, rfl, framed, outcome.1, lt_of_lt_of_le outcome.2 lower⟩
  | Ok pair =>
      rcases pair with ⟨profile, middle⟩
      simp only [bind_tc_ok, uncurry_apply_pair]
      cases profile with
      | none => exact False.elim outcome
      | some pair =>
          rcases pair with ⟨signature, flag⟩
          obtain ⟨view, profileSpent, localLaw⟩ := outcome
          dsimp only
          cases flag with
          | false =>
              simp only [uncurry_apply_pair]
              have invalid : ¬Signature.Local basis.code (Profile.rowProfile rows basis.checked source) :=
                fun valid => Bool.false_ne_true (localLaw.mpr valid)
              simp only [Bool.false_eq_true, ite_false]
              refine ⟨_, rfl, framed, ?_, ?_⟩
              · simp [worldPlan, invalid]
              · simpa only [worldPlan, if_neg invalid] using profileSpent
          | true =>
              simp only [uncurry_apply_pair]
              have valid := localLaw.mp rfl
              rcases signature with ⟨layout, index⟩
              have retained := view.layout
              dsimp only at retained
              subst layout
              have indexSame := profile_index rows basis.checked source index view
              have indexBound : index.val < exclusions.val.length := by rw [length]; exact view.valid.2
              simp only [ite_true, dense.access.DenseSignature.impl.index, bind_tc_ok]
              rw [Intuit.slice_index exclusions index none indexBound]
              simp only [bind_tc_ok]
              have isSome : core.option.Option.is_some (exclusions.val.getD index.val none) =
                  (exclusions.val.getD (profileNumber rows basis.checked source) none).isSome := by
                rw [indexSame]
                cases exclusions.val.getD (profileNumber rows basis.checked source) none <;> rfl
              rw [isSome]
              cases present : (exclusions.val.getD (profileNumber rows basis.checked source) none).isSome with
              | true =>
                  simp only [ite_true]
                  refine ⟨_, rfl, framed, ?_, ?_⟩
                  · simp only [worldPlan, if_pos valid, present, ite_true]
                  · simpa only [worldPlan, if_pos valid, present, ite_true] using profileSpent
              | false =>
                  simp only [Bool.false_eq_true, ite_false, dense.reconstruct.DenseRows.impl.assignment,
                    dense.access.DenseAssignment.impl.layout, dense.DenseLayout.impl.subject,
                    frontier.FrontierQuery.impl.observation, presentation.Presentation.impl.reachability,
                    reachability.Reachability.impl.rows, bind_tc_ok]
                  rw [(rowSlots_selected rows basis.checked source inside).1]
                  simp only [bind_tc_ok]
                  obtain ⟨targetResult, targetRun, targetOutcome⟩ :=
                    targets_run rows basis.sized basis.checked storage source ⟨rows.assignment.layout, index⟩ view
                      (rowSlots rows source) middle
                  rw [targetRun]
                  simp only [bind_tc_ok]
                  cases targetResult with
                  | Err refusal =>
                      simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                        core.convert.FromSame.from, bind_tc_ok]
                      refine ⟨_, rfl, framed, targetOutcome.1, ?_⟩
                      have short := targetOutcome.2
                      simp only [worldPlan, if_pos valid, present, Bool.false_eq_true, ite_false]
                      omega
                  | Ok pair =>
                      rcases pair with ⟨target, rest⟩
                      obtain ⟨same, targetSpent⟩ := targetOutcome
                      simp only [bind_tc_ok, uncurry_apply_pair]
                      cases target with
                      | none =>
                          refine ⟨_, rfl, framed, ?_, ?_⟩
                          · simp only [worldPlan, if_pos valid, present, Bool.false_eq_true, ite_false, ←same, Option.map_none]
                          · simp only [worldPlan, if_pos valid, present, Bool.false_eq_true, ite_false]
                            omega
                      | some target =>
                          refine ⟨_, rfl, framed, ?_, ?_⟩
                          · simp only [worldPlan, if_pos valid, present, Bool.false_eq_true, ite_false, ←same, Option.map_some]
                          · simp only [worldPlan, if_pos valid, present, Bool.false_eq_true, ite_false]
                            omega

theorem worldEntry_at (rows : dense.reconstruct.DenseRows)
    (checked : Frontier.Query.Valid (Profile.subject rows)) (exclusions : Admission.Exclusions)
    (source : Std.Usize) (inside : source.val < (Profile.worlds rows).val) :
    worldEntry rows checked exclusions source.val =
      (1 + (worldPlan rows checked exclusions source).1,
        (worldPlan rows checked exclusions source).2) := by
  unfold worldEntry
  rw [dif_pos inside]
  have rawSame : (⟨source.val, by have := (Profile.worlds rows).hmax; omega⟩ : Std.Usize) = source :=
    UScalar.eq_of_val_eq rfl
  simp only [rawSame]

theorem worlds_run (rows : dense.reconstruct.DenseRows)
    (basis : Exclusions.Basis rows.assignment.layout) (exclusions : Admission.Exclusions)
    (length : exclusions.val.length = rows.assignment.layout.signatures.val)
    (storage : (Profile.dag rows).nodes.val.length * (Profile.worlds rows).val ≤ rows.values.val.length)
    (scratch : Slice Bool) (capacity : (Profile.dag rows).nodes.val.length ≤ scratch.val.length)
    (initial : error.Budget) :
    ∃ pair, dense.production.worlds rows exclusions scratch initial = ok pair ∧
      Intuit.Preserves scratch pair.2 0 (Profile.dag rows).nodes.val.length ∧
      Exact initial (worldsPlan rows basis.checked exclusions).1
        (worldsPlan rows basis.checked exclusions).2 pair.1 := by
  classical
  unfold dense.production.worlds
  simp only [dense.reconstruct.DenseRows.impl.assignment, dense.access.DenseAssignment.impl.layout,
    dense.DenseLayout.impl.subject, frontier.FrontierQuery.impl.query, query.Query.impl.model,
    model.Model.impl.frame, frame.Frame.impl.worlds, bind_tc_ok]
  unfold dense.production.worlds_loop
  let entry := worldEntry rows basis.checked exclusions
  let full := worldsPlan rows basis.checked exclusions
  let suffix := fun source => search entry ((Profile.worlds rows).val - source) source
  let inv := fun state : Slice Bool × error.Budget × Std.Usize =>
    state.2.2.val ≤ (Profile.worlds rows).val ∧
    Intuit.Preserves scratch state.1 0 (Profile.dag rows).nodes.val.length ∧
    state.2.1.remaining.val + full.1 = initial.remaining.val + (suffix state.2.2.val).1 ∧
    full.2 = (suffix state.2.2.val).2
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun state => (Profile.worlds rows).val - state.2.2.val)
  · rintro ⟨decoded, budget, source⟩ ⟨bound, framed, spent, answer⟩
    dsimp only at bound framed spent answer ⊢
    rw [dense.production.worlds_loop.body]
    by_cases inside : source < Profile.worlds rows
    · have before : source.val < (Profile.worlds rows).val := inside
      have count : (Profile.worlds rows).val - source.val =
          ((Profile.worlds rows).val - (source.val + 1)) + 1 := by omega
      have suffixStep : suffix source.val =
          match (entry source.val).2 with
          | some value => ((entry source.val).1, some value)
          | none => ((entry source.val).1 + (suffix (source.val + 1)).1,
              (suffix (source.val + 1)).2) := by
        dsimp [suffix]
        rw [count, search]
        cases (entry source.val).2 <;> rfl
      have entryAt : entry source.val =
          (1 + (worldPlan rows basis.checked exclusions source).1,
            (worldPlan rows basis.checked exclusions source).2) := worldEntry_at rows basis.checked exclusions source before
      have minimum : 1 + (worldPlan rows basis.checked exclusions source).1 ≤ (suffix source.val).1 := by
        have lower := search_cost_ge entry ((Profile.worlds rows).val - source.val) source.val (by omega)
        simpa only [entryAt] using lower
      simp only [if_pos inside]
      obtain ⟨charged, chargeRun, chargeCost⟩ := Intuit.spend budget
      rw [chargeRun]
      simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
      cases charged with
      | Err refusal =>
          simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            core.convert.FromSame.from, bind_tc_ok, spec_ok]
          change Intuit.Preserves scratch decoded 0 (Profile.dag rows).nodes.val.length ∧
            refusal = Intuit.workRefusal ∧ initial.remaining.val < full.1
          exact ⟨framed, chargeCost.1, by have empty := chargeCost.2; omega⟩
      | Ok middle =>
          simp only [bind_tc_ok]
          obtain ⟨⟨result, after⟩, actual, rowFrame, outcome⟩ :=
            world_run rows basis exclusions length storage source before decoded
              (by rw [framed.1]; exact capacity) middle
          rw [actual]
          simp only [bind_tc_ok, uncurry_apply_pair]
          have allFramed := Intuit.preserves_trans framed rowFrame
          cases result with
          | Err refusal =>
              simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                core.convert.FromSame.from, bind_tc_ok, spec_ok]
              change Intuit.Preserves scratch after 0 (Profile.dag rows).nodes.val.length ∧
                refusal = Intuit.workRefusal ∧ initial.remaining.val < full.1
              have charged : middle.remaining.val + 1 = budget.remaining.val := chargeCost
              have short := outcome.2
              exact ⟨allFramed, outcome.1, by omega⟩
          | Ok pair =>
              rcases pair with ⟨reason, rest⟩
              obtain ⟨same, rowSpent⟩ := outcome
              simp only [bind_tc_ok, uncurry_apply_pair]
              cases reason with
              | some reason =>
                  simp only [core.option.Option.is_some]
                  change Intuit.Preserves scratch after 0 (Profile.dag rows).nodes.val.length ∧
                    some reason = full.2 ∧ rest.remaining.val + full.1 = initial.remaining.val
                  have selected : (entry source.val).2 = some reason := by rw [entryAt]; exact same.symm
                  rw [selected] at suffixStep
                  have suffixAnswer : (suffix source.val).2 = some reason :=
                    congrArg (fun p : ℕ × Option dense.certificate.DenseReason => p.2) suffixStep
                  have suffixCost : (suffix source.val).1 =
                      1 + (worldPlan rows basis.checked exclusions source).1 := by
                    simpa only [entryAt] using
                      congrArg (fun p : ℕ × Option dense.certificate.DenseReason => p.1) suffixStep
                  have charged : middle.remaining.val + 1 = budget.remaining.val := chargeCost
                  exact ⟨allFramed, (answer.trans suffixAnswer).symm, by omega⟩
              | none =>
                  simp only [core.option.Option.is_some]
                  obtain ⟨next, advanced, nextSpec⟩ := spec_imp_exists
                    (Std.Usize.add_spec (x := source) (y := 1#usize)
                      (by have := (Profile.worlds rows).hmax; scalar_tac))
                  have nextVal : next.val = source.val + 1 := by simpa using nextSpec
                  rw [advanced]
                  simp only [bind_tc_ok]
                  change inv (after, rest, next) ∧
                    (Profile.worlds rows).val - next.val < (Profile.worlds rows).val - source.val
                  have absent : (entry source.val).2 = none := by rw [entryAt]; exact same.symm
                  rw [absent] at suffixStep
                  have suffixCost := congrArg (fun p : ℕ × Option dense.certificate.DenseReason => p.1) suffixStep
                  have suffixAnswer := congrArg (fun p : ℕ × Option dense.certificate.DenseReason => p.2) suffixStep
                  simp only [entryAt] at suffixCost suffixAnswer
                  have charged : middle.remaining.val + 1 = budget.remaining.val := chargeCost
                  dsimp only [inv]
                  refine ⟨⟨by omega, allFramed, ?_, ?_⟩, by omega⟩
                  · rw [nextVal]; omega
                  · rw [nextVal]; exact answer.trans suffixAnswer
    · have endPosition : source.val = (Profile.worlds rows).val := by
        change ¬source.val < (Profile.worlds rows).val at inside
        omega
      simp only [if_neg inside, spec_ok]
      change Intuit.Preserves scratch decoded 0 (Profile.dag rows).nodes.val.length ∧
        none = full.2 ∧ budget.remaining.val + full.1 = initial.remaining.val
      have atEnd : suffix source.val = (0, none) := by simp [suffix, endPosition, search]
      rw [atEnd] at spent answer
      exact ⟨framed, answer.symm, by dsimp only at spent; omega⟩
  · exact ⟨by simp, Intuit.preserves_refl _ _ _, by simp [full, worldsPlan, suffix, entry], rfl⟩

theorem select_run (rows : dense.reconstruct.DenseRows)
    (basis : Exclusions.Basis rows.assignment.layout) (exclusions : Admission.Exclusions)
    (claim : dense.universal.DenseClaim)
    (length : exclusions.val.length = rows.assignment.layout.signatures.val)
    (reconstruction : Slice Bool) (view : Reconstruct.View rows.assignment basis.checked reconstruction rows)
    (scratch : Slice Bool) (capacity : (Profile.dag rows).nodes.val.length ≤ scratch.val.length)
    (initial : error.Budget) :
    ∃ pair, dense.production.select rows exclusions claim scratch initial = ok pair ∧
      Intuit.Preserves scratch pair.2 0 (Profile.dag rows).nodes.val.length ∧
      Exact initial (selectPlan rows basis.checked exclusions claim).1
        (selectPlan rows basis.checked exclusions claim).2 pair.1 := by
  classical
  have nonempty : (Profile.dag rows).nodes.val.length ≠ 0 := basis.checked.query.subject.nonempty
  obtain ⟨root, selected, position⟩ := spec_imp_exists
    (Std.Usize.sub_spec (x := Slice.len (Profile.dag rows).nodes) (y := 1#usize)
      (by have positive := Nat.pos_of_ne_zero nonempty; scalar_tac))
  have rootValue : root.val = (Profile.dag rows).nodes.val.length - 1 := by simpa using position.1
  have nodeInside : root.val < (Profile.dag rows).nodes.val.length := by omega
  have worldInside : (Profile.subject rows).query.world.val < (Reconstruct.frame rows.assignment).worlds.val := by
    simpa only [Reconstruct.frame, basis.checked.model, Presentation.rawModel] using basis.checked.query.subject.world
  simp only [dense.production.select, dense.reconstruct.DenseRows.impl.assignment,
    dense.access.DenseAssignment.impl.layout, dense.DenseLayout.impl.subject,
    frontier.FrontierQuery.impl.query, query.Query.impl.world, query.Query.impl.formula,
    formula.Formula.impl.nodes, bind_tc_ok, selected]
  rw [Reconstruct.value_getter rows.assignment basis.checked reconstruction rows view]
  simp only [worldInside, nodeInside, _root_.dite_true, bind_tc_ok]
  have sameRoot : (⟨root.val, nodeInside⟩ : Fin (Profile.dag rows).nodes.val.length) =
      Evaluation.root (Frontier.Check.subject (Profile.subject rows) basis.checked) := Fin.ext rootValue
  simp only [sameRoot]
  have storage : (Profile.dag rows).nodes.val.length * (Profile.worlds rows).val ≤ rows.values.val.length := by
    rw [view.length, Reconstruct.required_cells rows.assignment basis.checked]
    simp only [Profile.worlds, Profile.dag, Reconstruct.frame, basis.checked.model, Intuit.Presentation.rawModel]
    exact le_rfl
  obtain ⟨pair, actual, framed, outcome⟩ :=
    worlds_run rows basis exclusions length storage scratch capacity initial
  cases claim <;> cases value : Reconstruct.values rows.assignment basis.checked
      (Evaluation.root (Frontier.Check.subject (Profile.subject rows) basis.checked))
      (BoundaryCoverage.point (Profile.subject rows) basis.checked)
  · simp only [Bool.false_eq_true, ite_false, bind_tc_ok, actual]
    exact ⟨pair, rfl, framed, by simpa only [selectPlan, Cases.request,
      BoundaryAssignment.RootClaim.value, value, Bool.false_eq_true, if_false] using outcome⟩
  · simp only [ite_true, bind_tc_ok]
    exact ⟨_, rfl, Intuit.preserves_refl _ _ _, by simp [selectPlan, Cases.request,
      BoundaryAssignment.RootClaim.value, value, Exact]⟩
  · simp only [Bool.false_eq_true, ite_false, bind_tc_ok]
    exact ⟨_, rfl, Intuit.preserves_refl _ _ _, by simp [selectPlan, Cases.request,
      BoundaryAssignment.RootClaim.value, value, Exact]⟩
  · simp only [ite_true, bind_tc_ok, Bool.false_eq_true, ite_false, actual]
    exact ⟨pair, rfl, framed, by simpa only [selectPlan, Cases.request,
      BoundaryAssignment.RootClaim.value, value, Bool.true_eq_false, if_false] using outcome⟩

theorem worlds_positive (selected : dense.access.DenseAssignment)
    (checked : Frontier.Query.Valid selected.layout.subject) :
    0 < (Reconstruct.frame selected).worlds.val := by
  have inside : selected.layout.subject.query.world.val < (Reconstruct.frame selected).worlds.val := by
    simpa only [Reconstruct.frame, checked.model, Presentation.rawModel] using checked.query.subject.world
  omega

noncomputable def canonicalValues (selected : dense.access.DenseAssignment)
    (checked : Frontier.Query.Valid selected.layout.subject) : Slice Bool :=
  ⟨List.ofFn (fun cell : Fin (Reconstruct.required selected).val =>
    Reconstruct.values selected checked
      ⟨cell.val / (Reconstruct.frame selected).worlds.val, by
        apply (Nat.div_lt_iff_lt_mul (worlds_positive selected checked)).mpr
        simpa only [Reconstruct.required_cells selected checked] using cell.isLt⟩
      ⟨cell.val % (Reconstruct.frame selected).worlds.val,
        Nat.mod_lt _ (worlds_positive selected checked)⟩), by
      simp only [List.length_ofFn]
      have := (Reconstruct.required selected).hmax
      scalar_tac⟩

noncomputable def canonicalRows (selected : dense.access.DenseAssignment)
    (checked : Frontier.Query.Valid selected.layout.subject) : dense.reconstruct.DenseRows :=
  ⟨selected, canonicalValues selected checked, 0#usize⟩

theorem canonicalValues_content (selected : dense.access.DenseAssignment)
    (checked : Frontier.Query.Valid selected.layout.subject)
    (i : Fin selected.layout.subject.query.formula.nodes.val.length)
    (w : Fin (Reconstruct.frame selected).worlds.val) :
    (canonicalValues selected checked).val.getD
      (i.val * (Reconstruct.frame selected).worlds.val + w.val) false =
        Reconstruct.values selected checked i w := by
  have cell : i.val * (Reconstruct.frame selected).worlds.val + w.val < (Reconstruct.required selected).val := by
    rw [Reconstruct.required_cells selected checked]
    have := i.isLt; have := w.isLt; nlinarith
  have storage : i.val * (Reconstruct.frame selected).worlds.val + w.val <
      (canonicalValues selected checked).val.length := by simpa only [canonicalValues, List.length_ofFn] using cell
  rw [List.getD_eq_getElem (hn := storage)]
  simp only [canonicalValues, List.getElem_ofFn]
  congr 2
  · rw [Nat.mul_comm, Nat.mul_add_div (worlds_positive selected checked), Nat.div_eq_of_lt w.isLt, Nat.add_zero]
  · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt w.isLt]

theorem canonicalValues_eq (rows : dense.reconstruct.DenseRows)
    (checked : Frontier.Query.Valid (Profile.subject rows)) (after : Slice Bool)
    (view : Reconstruct.View rows.assignment checked after rows) :
    rows.values = canonicalValues rows.assignment checked := by
  apply Subtype.ext
  apply List.ext_getElem (by rw [view.length]; simp only [canonicalValues, List.length_ofFn])
  intro cell hi hj
  have inside : cell < (Reconstruct.required rows.assignment).val := by simpa only [view.length] using hi
  let node : Fin (Profile.dag rows).nodes.val.length :=
    ⟨cell / (Reconstruct.frame rows.assignment).worlds.val, by
      apply (Nat.div_lt_iff_lt_mul (worlds_positive rows.assignment checked)).mpr
      simpa only [Reconstruct.required_cells rows.assignment checked] using inside⟩
  let world : Fin (Reconstruct.frame rows.assignment).worlds.val :=
    ⟨cell % (Reconstruct.frame rows.assignment).worlds.val,
      Nat.mod_lt _ (worlds_positive rows.assignment checked)⟩
  have coordinate : node.val * (Reconstruct.frame rows.assignment).worlds.val + world.val = cell := by
    simpa only [node, world, Nat.mul_comm] using Nat.div_add_mod cell (Reconstruct.frame rows.assignment).worlds.val
  have source := view.content node world
  have target := canonicalValues_content rows.assignment checked node world
  rw [coordinate, List.getD_eq_getElem (hn := hi)] at source
  rw [coordinate, List.getD_eq_getElem (hn := hj)] at target
  exact source.trans target.symm

theorem selectPlan_canonical (rows : dense.reconstruct.DenseRows)
    (checked : Frontier.Query.Valid (Profile.subject rows)) (after : Slice Bool)
    (view : Reconstruct.View rows.assignment checked after rows)
    (exclusions : Admission.Exclusions) (claim : dense.universal.DenseClaim) :
    selectPlan rows checked exclusions claim =
      selectPlan (canonicalRows rows.assignment checked) checked exclusions claim := by
  have payload := canonicalValues_eq rows checked after view
  exact congrArg (fun values => selectPlan ⟨rows.assignment, values, rows.work⟩
    checked exclusions claim) payload

noncomputable def casePlan (selected : dense.access.DenseAssignment)
    (checked : Frontier.Query.Valid selected.layout.subject)
    (exclusions : Admission.Exclusions) (claim : dense.universal.DenseClaim) :
    ℕ × Option dense.certificate.DenseReason :=
  let result := selectPlan (canonicalRows selected checked) checked exclusions claim
  (Reconstruct.work selected + result.1, result.2)

def BufferMeaning (selected : dense.access.DenseAssignment)
    (checked : Frontier.Query.Valid selected.layout.subject) (buffer : Slice Bool) : Prop :=
  ∀ i w, buffer.val.getD (i.val * (Reconstruct.frame selected).worlds.val + w.val) false =
    Reconstruct.values selected checked i w

theorem view_bufferMeaning (selected : dense.access.DenseAssignment)
    (checked : Frontier.Query.Valid selected.layout.subject) (after : Slice Bool)
    (rows : dense.reconstruct.DenseRows) (view : Reconstruct.View selected checked after rows) :
    BufferMeaning selected checked after := by
  intro i w
  have inside : i.val * (Reconstruct.frame selected).worlds.val + w.val < (Reconstruct.required selected).val := by
    rw [Reconstruct.required_cells selected checked]
    have := i.isLt; have := w.isLt; nlinarith
  have content := view.content i w
  rw [view.contents] at content
  simpa only [List.getD, List.getElem?_take, inside, ite_true] using content

theorem case_run (selected : dense.access.DenseAssignment)
    (basis : Exclusions.Basis selected.layout) (inside : selected.index.val < selected.layout.cases.val)
    (exclusions : Admission.Exclusions) (length : exclusions.val.length = selected.layout.signatures.val)
    (claim : dense.universal.DenseClaim) (reconstruction scratch : Slice Bool)
    (reconstructionCapacity : (Reconstruct.required selected).val ≤ reconstruction.val.length)
    (capacity : selected.layout.subject.query.formula.nodes.val.length ≤ scratch.val.length)
    (initial : error.Budget) :
    ∃ triple, dense.production.case selected exclusions claim reconstruction scratch initial = ok triple ∧
      Intuit.Preserves reconstruction triple.2.1 0 (Reconstruct.required selected).val ∧
      Intuit.Preserves scratch triple.2.2 0 selected.layout.subject.query.formula.nodes.val.length ∧
      Exact initial (casePlan selected basis.checked exclusions claim).1
        (casePlan selected basis.checked exclusions claim).2 triple.1 ∧
      match triple.1 with
      | .Err _ => True
      | .Ok _ => BufferMeaning selected basis.checked triple.2.1 := by
  obtain ⟨⟨result, after⟩, actual, framed, outcome⟩ :=
    Reconstruct.budget_run selected ⟨basis.sized, inside⟩ basis.checked reconstruction initial
  rw [dense.production.case, actual]
  simp only [bind_tc_ok, uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch]
  cases result with
  | Err refusal =>
      simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from, bind_tc_ok]
      rcases outcome with short | ⟨_, notEnough, refused⟩
      · omega
      · exact ⟨_, rfl, framed, Intuit.preserves_refl _ _ _,
          ⟨refused, lt_of_lt_of_le notEnough (Nat.le_add_right _ _)⟩, trivial⟩
  | Ok pair =>
      rcases pair with ⟨rows, middle⟩
      obtain ⟨_, reconstructSpent, view⟩ := outcome
      simp only [bind_tc_ok, uncurry_apply_pair]
      have retained := view.assignment
      subst selected
      obtain ⟨⟨selectedResult, updated⟩, selection, scratchFrame, selectionOutcome⟩ :=
        select_run rows basis exclusions claim length after view scratch capacity middle
      rw [selection]
      simp only [bind_tc_ok]
      have canonical := selectPlan_canonical rows basis.checked after view exclusions claim
      rw [canonical] at selectionOutcome
      cases selectedResult with
      | Err refusal =>
          refine ⟨_, rfl, framed, scratchFrame, ⟨selectionOutcome.1, ?_⟩, trivial⟩
          have short : middle.remaining.val <
              (selectPlan (canonicalRows rows.assignment basis.checked) basis.checked exclusions claim).1 :=
            selectionOutcome.2
          change initial.remaining.val < Reconstruct.work rows.assignment +
            (selectPlan (canonicalRows rows.assignment basis.checked) basis.checked exclusions claim).1
          omega
      | Ok pair =>
          rcases pair with ⟨reason, rest⟩
          obtain ⟨same, selectionSpent⟩ := selectionOutcome
          refine ⟨_, rfl, framed, scratchFrame, ⟨same, ?_⟩, view_bufferMeaning _ _ _ _ view⟩
          change rest.remaining.val + (Reconstruct.work rows.assignment +
            (selectPlan (canonicalRows rows.assignment basis.checked) basis.checked exclusions claim).1) = initial.remaining.val
          omega

theorem rowSlots_bound (rows : dense.reconstruct.DenseRows) (source : Std.Usize) :
    (rowSlots rows source).val.length ≤ (Cases.recorded rows).entries.val.length := by
  simp only [rowSlots, List.slice, List.length_take, List.length_drop]
  omega

theorem worldPlan_bound (rows : dense.reconstruct.DenseRows)
    (checked : Frontier.Query.Valid (Profile.subject rows)) (exclusions : Admission.Exclusions)
    (source : Std.Usize) :
    (worldPlan rows checked exclusions source).1 ≤ Cases.profileWork rows +
      (Cases.recorded rows).entries.val.length * (1 + Profile.work rows) := by
  classical
  have localBound := localProfileWork_bound rows checked source
  have targets := targetPlan_bound rows checked source (rowSlots rows source)
  have slots := Nat.mul_le_mul_right (1 + Profile.work rows) (rowSlots_bound rows source)
  unfold worldPlan
  split
  · split
    · exact le_trans localBound (Nat.le_add_right _ _)
    · dsimp only
      omega
  · exact le_trans localBound (Nat.le_add_right _ _)

def selectionBound (layout : dense.DenseLayout) : ℕ :=
  let dag := layout.subject.query.formula
  layout.subject.query.model.frame.worlds.val *
    (1 + (dag.atoms.val + 3 * dag.nodes.val.length) +
      layout.subject.observation.reachability.rows.entries.val.length *
        (1 + (dag.atoms.val + dag.nodes.val.length)))

theorem worldsPlan_bound (rows : dense.reconstruct.DenseRows)
    (checked : Frontier.Query.Valid (Profile.subject rows)) (exclusions : Admission.Exclusions) :
    (worldsPlan rows checked exclusions).1 ≤ selectionBound rows.assignment.layout := by
  classical
  have common : selectionBound rows.assignment.layout = (Profile.worlds rows).val *
      (1 + Cases.profileWork rows + (Cases.recorded rows).entries.val.length * (1 + Profile.work rows)) := by
    dsimp only [selectionBound, Cases.profileWork, Profile.work, Profile.worlds, Profile.dag,
      Cases.recorded, Profile.subject]
    ring
  rw [common]
  apply search_bound (worldEntry rows checked exclusions) (Profile.worlds rows).val 0
    (1 + Cases.profileWork rows + (Cases.recorded rows).entries.val.length * (1 + Profile.work rows))
  intro source _ inside
  have bound : source < (Profile.worlds rows).val := by omega
  simp only [worldEntry, dif_pos bound]
  have result := worldPlan_bound rows checked exclusions
    (⟨source, by have := (Profile.worlds rows).hmax; omega⟩ : Std.Usize)
  omega

theorem selectPlan_bound (rows : dense.reconstruct.DenseRows)
    (checked : Frontier.Query.Valid (Profile.subject rows)) (exclusions : Admission.Exclusions)
    (claim : dense.universal.DenseClaim) :
    (selectPlan rows checked exclusions claim).1 ≤ selectionBound rows.assignment.layout := by
  classical
  unfold selectPlan
  split
  · exact Nat.zero_le _
  · exact worldsPlan_bound rows checked exclusions

def caseBound (layout : dense.DenseLayout) : ℕ :=
  Reconstruct.work ⟨layout, 0#usize⟩ + selectionBound layout

theorem casePlan_bound (selected : dense.access.DenseAssignment)
    (checked : Frontier.Query.Valid selected.layout.subject)
    (exclusions : Admission.Exclusions) (claim : dense.universal.DenseClaim) :
    (casePlan selected checked exclusions claim).1 ≤ caseBound selected.layout := by
  have bound := selectPlan_bound (canonicalRows selected checked) checked exclusions claim
  have workSame : Reconstruct.work selected = Reconstruct.work ⟨selected.layout, 0#usize⟩ := rfl
  change Reconstruct.work selected +
    (selectPlan (canonicalRows selected checked) checked exclusions claim).1 ≤ _
  rw [workSame]
  exact Nat.add_le_add_left bound _

end Minerva.Verification.Intuit.DenseProduction

/-- info: 'Minerva.Verification.Intuit.DenseProduction.rowSlots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.rowSlots

/-- info: 'Minerva.Verification.Intuit.DenseProduction.profileNumber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.profileNumber

/-- info: 'Minerva.Verification.Intuit.DenseProduction.worldPlan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.worldPlan

/-- info: 'Minerva.Verification.Intuit.DenseProduction.worldEntry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.worldEntry

/-- info: 'Minerva.Verification.Intuit.DenseProduction.worldsPlan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.worldsPlan

/-- info: 'Minerva.Verification.Intuit.DenseProduction.selectPlan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.selectPlan

/-- info: 'Minerva.Verification.Intuit.DenseProduction.profile_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.profile_index

/-- info: 'Minerva.Verification.Intuit.DenseProduction.rowSlots_selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.rowSlots_selected

/-- info: 'Minerva.Verification.Intuit.DenseProduction.world_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.world_run

/-- info: 'Minerva.Verification.Intuit.DenseProduction.worldEntry_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.worldEntry_at

/-- info: 'Minerva.Verification.Intuit.DenseProduction.worlds_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.worlds_run

/-- info: 'Minerva.Verification.Intuit.DenseProduction.select_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.select_run

/-- info: 'Minerva.Verification.Intuit.DenseProduction.worlds_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.worlds_positive

/-- info: 'Minerva.Verification.Intuit.DenseProduction.canonicalValues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.canonicalValues

/-- info: 'Minerva.Verification.Intuit.DenseProduction.canonicalRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.canonicalRows

/-- info: 'Minerva.Verification.Intuit.DenseProduction.canonicalValues_content' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.canonicalValues_content

/-- info: 'Minerva.Verification.Intuit.DenseProduction.canonicalValues_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.canonicalValues_eq

/-- info: 'Minerva.Verification.Intuit.DenseProduction.selectPlan_canonical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.selectPlan_canonical

/-- info: 'Minerva.Verification.Intuit.DenseProduction.casePlan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.casePlan

/-- info: 'Minerva.Verification.Intuit.DenseProduction.BufferMeaning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.BufferMeaning

/-- info: 'Minerva.Verification.Intuit.DenseProduction.view_bufferMeaning' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.view_bufferMeaning

/-- info: 'Minerva.Verification.Intuit.DenseProduction.case_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.case_run

/-- info: 'Minerva.Verification.Intuit.DenseProduction.rowSlots_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.rowSlots_bound

/-- info: 'Minerva.Verification.Intuit.DenseProduction.worldPlan_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.worldPlan_bound

/-- info: 'Minerva.Verification.Intuit.DenseProduction.selectionBound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.selectionBound

/-- info: 'Minerva.Verification.Intuit.DenseProduction.worldsPlan_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.worldsPlan_bound

/-- info: 'Minerva.Verification.Intuit.DenseProduction.selectPlan_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.selectPlan_bound

/-- info: 'Minerva.Verification.Intuit.DenseProduction.caseBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.caseBound

/-- info: 'Minerva.Verification.Intuit.DenseProduction.casePlan_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.casePlan_bound
