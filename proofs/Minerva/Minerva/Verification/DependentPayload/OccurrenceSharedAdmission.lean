import Minerva.Verification.DependentPayload.OccurrenceSharedMaps
import Minerva.Verification.DependentPayload.OccurrenceSharedCost
import Minerva.Verification.DependentPayload.OccurrenceSharedEvaluation
import Minerva.Verification.DependentPayload.OccurrenceSharedNavigation

/-! Admission correspondence uses the actual generated checker and its meter.
The semantic checked-source invariant concerns the entire retained raw source. -/

namespace Minerva.Verification.DependentPayload.OccurrenceShared.Admission

open Aeneas Aeneas.Std Result WP
open Minerva.Affect.DependentCode

set_option backward.isDefEq.respectTransparency false

local instance (raw : dependent_occurrence_shared.shared_seed.Seed) :
    Decidable ((Maps.seed raw).Valid) := by
  unfold Maps.seed Minerva.Affect.DependentCode.SharedSource.Seed.Valid
  infer_instance

def Checked (checked : dependent_occurrence_shared.CheckedSource) : Prop :=
  (Maps.source checked.source).Valid

theorem raw_source_eq (checked : dependent_occurrence_shared.CheckedSource) :
    dependent_occurrence_shared.raw_source checked = ok checked.source := rfl

theorem checked_seed_eq (checked : dependent_occurrence_shared.CheckedSource) :
    dependent_occurrence_shared.checked_seed checked = ok checked.source.seed := rfl

theorem admit_retains_source (raw : dependent_occurrence_shared.Source) (budget : Usize)
    (admission : dependent_occurrence_shared.Admission)
    (returned : dependent_occurrence_shared.admit raw budget = ok (.Ok admission)) :
    admission.checked.source = raw := by
  obtain ⟨initial, initialized⟩ : ∃ work, dependent_occurrence_shared.empty_work = ok work := ⟨_, rfl⟩
  rw [dependent_occurrence_shared.admit, initialized, bind_tc_ok] at returned
  cases validated : dependent_occurrence_shared.validate raw ⟨initial, budget⟩ <;>
    simp [validated] at returned
  case ok result =>
    rcases result with ⟨validation, meter⟩
    cases validation <;> simp_all
    cases returned
    rfl

theorem refusal_retains_source (raw : dependent_occurrence_shared.Source) (budget : Usize)
    (refusal : dependent_occurrence_shared.AdmissionRefusal)
    (returned : dependent_occurrence_shared.admit raw budget = ok (.Err refusal)) :
    refusal.source = raw := by
  obtain ⟨initial, initialized⟩ : ∃ work, dependent_occurrence_shared.empty_work = ok work := ⟨_, rfl⟩
  rw [dependent_occurrence_shared.admit, initialized, bind_tc_ok] at returned
  cases validated : dependent_occurrence_shared.validate raw ⟨initial, budget⟩ <;>
    simp [validated] at returned
  case ok result =>
    rcases result with ⟨validation, meter⟩
    cases validation <;> simp_all
    cases returned
    rfl

theorem validate_seed_valid (raw : dependent_occurrence_shared.Source)
    (before after : dependent_occurrence_shared.Meter)
    (returned : dependent_occurrence_shared.validate raw before = ok (.Ok (), after)) :
    (Maps.seed raw.seed).Valid := by
  by_contra invalid
  have rejected : dependent_occurrence_shared.shared_seed.seed_valid raw.seed = ok false := by
    simpa [invalid] using Evaluation.seed_valid_exact raw.seed
  cases charged : dependent_occurrence_shared.admission_tick before <;>
    simp [dependent_occurrence_shared.validate, charged, rejected] at returned
  case ok result =>
    rcases result with ⟨result, meter⟩
    cases result <;>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at returned

theorem admit_seed_valid (raw : dependent_occurrence_shared.Source) (budget : Usize)
    (admission : dependent_occurrence_shared.Admission)
    (returned : dependent_occurrence_shared.admit raw budget = ok (.Ok admission)) :
    (Maps.seed admission.checked.source.seed).Valid := by
  rw [admit_retains_source raw budget admission returned]
  obtain ⟨initial, initialized⟩ : ∃ work, dependent_occurrence_shared.empty_work = ok work := ⟨_, rfl⟩
  rw [dependent_occurrence_shared.admit, initialized, bind_tc_ok] at returned
  cases validated : dependent_occurrence_shared.validate raw ⟨initial, budget⟩ <;>
    simp [validated] at returned
  case ok result =>
    rcases result with ⟨validation, meter⟩
    cases validation with
    | Err error => simp at returned
    | Ok value =>
        cases value
        exact validate_seed_valid raw ⟨initial, budget⟩ meter validated

theorem admission_tick_accounted (before : dependent_occurrence_shared.Meter)
    (valid : Cost.Valid before) :
    ∃ result after, dependent_occurrence_shared.admission_tick before = ok (result, after) ∧
      Cost.Valid after ∧ after.remaining.val ≤ before.remaining.val ∧
      after.work.spent.val + after.remaining.val = before.work.spent.val + before.remaining.val ∧
      (∀ error, result = .Err error → error = .Resource) := by
  obtain ⟨result, after, executed, nextValid, remaining, conserved, _⟩ :=
    Cost.tick_accounted before .Metadata valid
  cases result with
  | Ok value =>
      refine ⟨.Ok (), after, ?_, nextValid, remaining, conserved, ?_⟩
      · simp [dependent_occurrence_shared.admission_tick, executed]
      · intro error impossible
        cases impossible
  | Err error =>
      refine ⟨.Err .Resource, after, ?_, nextValid, remaining, conserved, ?_⟩
      · simp [dependent_occurrence_shared.admission_tick, executed]
      · intro other same
        cases same
        rfl

theorem admission_tick_progress (before after : dependent_occurrence_shared.Meter)
    (valid : Cost.Valid before)
    (returned : dependent_occurrence_shared.admission_tick before = ok (.Ok (), after)) :
    after.remaining.val < before.remaining.val := by
  have nonzero : before.remaining ≠ 0#usize := by
    intro empty
    simp [dependent_occurrence_shared.admission_tick,
      Cost.tick_resource before .Metadata empty] at returned
  obtain ⟨actual, charged, _, _, remaining⟩ :=
    Cost.tick_success before .Metadata valid (by scalar_tac)
  have executed : dependent_occurrence_shared.admission_tick before = ok (.Ok (), actual) := by
    simp [dependent_occurrence_shared.admission_tick, charged]
  have same : after = actual := by
    simpa only [returned, Result.ok.injEq, Prod.mk.injEq, true_and] using executed
  cases same
  have positive : 0 < before.remaining.val := by scalar_tac
  omega

theorem is_ordinal_exact (declaration : dependent_occurrence_shared.Decl) :
    dependent_occurrence_shared.is_ordinal declaration =
      ok (decide (Maps.decl declaration =
        Minerva.Affect.DependentCode.SharedSource.Decl.ordinalRoot)) := by
  cases declaration <;> rfl

theorem target_at_observes (raw : dependent_occurrence_shared.Source) (target level : Usize) :
    ∃ answer, dependent_occurrence_shared.target_at raw target level = ok answer ∧
      (answer = true ↔ (Maps.source raw).planAt level.val target.val) := by
  simp only [dependent_occurrence_shared.target_at, alloc.vec.Vec.deref, core.slice.Slice.get,
    core.slice.index.Usize.get, Slice.getElem?_Usize_eq, bind_tc_ok]
  cases located : raw.plans.val[target.val]? with
  | none =>
      refine ⟨false, rfl, ?_⟩
      simp [Minerva.Affect.DependentCode.SharedSource.Source.planAt, Maps.source, located]
  | some plan =>
      refine ⟨decide (plan.level = level), rfl, ?_⟩
      simp [Minerva.Affect.DependentCode.SharedSource.Source.planAt, Maps.source, Maps.plan, located]
      exact ⟨congrArg UScalar.val, UScalar.eq_of_val_eq⟩

private theorem ordinal_lookup_iff (raw : dependent_occurrence_shared.Source) (call field : Nat) :
    ((Maps.source raw).contextAt call)[field]? =
        some ⟨.ordinal, .root⟩ ↔
      field ≤ call ∧ (field = 0 ∨ ∃ level,
        raw.levels.val[field - 1]? = some level ∧
          level.declaration = .OrdinalRoot) := by
  cases field with
  | zero =>
      simp [Minerva.Affect.DependentCode.SharedSource.Source.contextAt,
        Minerva.Affect.DependentCode.SharedSource.initialContext]
  | succ field =>
      by_cases bound : field < call
      · cases located : raw.levels.val[field]? with
        | none =>
            simp [Minerva.Affect.DependentCode.SharedSource.Source.contextAt,
              Minerva.Affect.DependentCode.SharedSource.initialContext, Maps.source,
              located, bound]
        | some level =>
            cases declaration : level.declaration <;>
              simp [Minerva.Affect.DependentCode.SharedSource.Source.contextAt,
                Minerva.Affect.DependentCode.SharedSource.initialContext, Maps.source,
                Maps.level, Maps.decl, Minerva.Affect.DependentCode.SharedSource.Decl.field,
                Minerva.Affect.DependentCode.SharedSource.Decl.family,
                Minerva.Affect.DependentCode.SharedSource.Decl.origin,
                located, declaration, bound]
      · simp [Minerva.Affect.DependentCode.SharedSource.Source.contextAt,
          Minerva.Affect.DependentCode.SharedSource.initialContext, Maps.source,
          bound]

theorem ordinal_field_observes (raw : dependent_occurrence_shared.Source) (call field : Usize) :
    ∃ answer, dependent_occurrence_shared.ordinal_field raw call field = ok answer ∧
      (answer = true ↔ ((Maps.source raw).contextAt call.val)[field.val]? =
        some ⟨.ordinal, .root⟩) := by
  by_cases future : field > call
  · refine ⟨false, by simp [dependent_occurrence_shared.ordinal_field, future], ?_⟩
    rw [ordinal_lookup_iff]
    have outside : ¬ field.val ≤ call.val := by scalar_tac
    simp [outside]
  · by_cases zero : field = 0#usize
    · refine ⟨true, by simp [dependent_occurrence_shared.ordinal_field, zero], ?_⟩
      rw [ordinal_lookup_iff]
      have value : field.val = 0 := by simpa using congrArg UScalar.val zero
      simp [value]
    · obtain ⟨index, subtraction, indexValue⟩ := spec_imp_exists
        (Usize.sub_spec (x := field) (y := 1#usize) (by scalar_tac))
      have indexVal : index.val = field.val - 1 := by simpa using indexValue.1
      have fieldBound : field.val ≤ call.val := by scalar_tac
      have nonzero : field.val ≠ 0 := by scalar_tac
      simp only [dependent_occurrence_shared.ordinal_field, future, zero, ↓reduceIte,
        subtraction, bind_tc_ok, alloc.vec.Vec.deref, core.slice.Slice.get,
        core.slice.index.Usize.get, Slice.getElem?_Usize_eq]
      cases located : raw.levels.val[index.val]? with
      | none =>
          refine ⟨false, rfl, ?_⟩
          rw [ordinal_lookup_iff]
          simp [fieldBound, nonzero, ← indexVal, located]
      | some level =>
          cases declaration : level.declaration <;>
            simp only [declaration, dependent_occurrence_shared.is_ordinal]
          all_goals refine ⟨_, rfl, ?_⟩
          all_goals rw [ordinal_lookup_iff]
          all_goals simp [fieldBound, nonzero, ← indexVal, located, declaration]

theorem term_valid_observes (raw : dependent_occurrence_shared.Source) (call : Usize)
    (declaration : dependent_occurrence_shared.Decl) (term : dependent_occurrence_shared.Term)
    (formed : (Maps.decl declaration).Valid ((Maps.source raw).contextAt call.val)) :
    ∃ answer, dependent_occurrence_shared.term_valid raw call declaration term = ok answer ∧
      (answer = true ↔ (Maps.term term).Valid ((Maps.source raw).contextAt call.val)
        (Maps.decl declaration)) := by
  cases declaration with
  | OrdinalRoot =>
      cases term with
      | OrdinalField field =>
          obtain ⟨answer, returned, observed⟩ := ordinal_field_observes raw call field
          refine ⟨answer, returned, ?_⟩
          simpa [Maps.term, Maps.decl, SharedSource.Term.Valid] using observed
      | OrdinalZero | OrdinalLast | BitsFill _ _ | BitsPattern _ _ _ =>
          refine ⟨_, rfl, ?_⟩
          simp [Maps.term, Maps.decl, SharedSource.Term.Valid]
  | BitsAt expected =>
      cases term with
      | OrdinalZero | OrdinalLast | OrdinalField _ =>
          refine ⟨false, rfl, ?_⟩
          simp [Maps.term, Maps.decl, SharedSource.Term.Valid]
      | BitsFill ordinal _ | BitsPattern ordinal _ _ =>
          refine ⟨decide (expected = ordinal), rfl, ?_⟩
          simp only [decide_eq_true_eq, Maps.term, Maps.decl, SharedSource.Term.Valid,
            SharedSource.Decl.bitsAt.injEq]
          constructor
          · intro same
            subst ordinal
            exact ⟨rfl, formed⟩
          · intro same
            exact UScalar.eq_of_val_eq same.1

theorem validate_captures_accounted (level : dependent_occurrence_shared.Level) (call : Usize)
    (before : dependent_occurrence_shared.Meter) (valid : Cost.Valid before) :
    ∃ result after, dependent_occurrence_shared.validate_captures level call before = ok (result, after) ∧
      Cost.Valid after ∧ after.remaining.val ≤ before.remaining.val ∧
      after.work.spent.val + after.remaining.val = before.work.spent.val + before.remaining.val ∧
      (result = .Ok () → ∀ capture ∈ level.captures.val,
        capture.child.val < level.nodes.val.length) := by
  have specification : dependent_occurrence_shared.validate_captures level call before ⦃ fun result =>
      Cost.Valid result.2 ∧ result.2.remaining.val ≤ before.remaining.val ∧
        result.2.work.spent.val + result.2.remaining.val = before.work.spent.val + before.remaining.val ∧
        (result.1 = .Ok () → ∀ capture ∈ level.captures.val,
          capture.child.val < level.nodes.val.length) ⦄ := by
    unfold dependent_occurrence_shared.validate_captures dependent_occurrence_shared.validate_captures_loop
    apply loop.spec_decr_nat
      (inv := fun (current, position) => Cost.Valid current ∧
        current.remaining.val ≤ before.remaining.val ∧
        current.work.spent.val + current.remaining.val = before.work.spent.val + before.remaining.val ∧
        position.val ≤ level.captures.val.length ∧
        ∀ index (bound : index < level.captures.val.length), index < position.val →
          level.captures.val[index].child.val < level.nodes.val.length)
      (measure := fun (_, position) => level.captures.val.length - position.val)
    · rintro ⟨current, position⟩ ⟨currentValid, currentBound, currentCost, positionBound, prior⟩
      dsimp only
      unfold dependent_occurrence_shared.validate_captures_loop.body
      by_cases inside : position.val < level.captures.val.length
      · have notEnded : ¬ position >= alloc.vec.Vec.len level.captures := by simpa using inside
        rw [if_neg notEnded]
        obtain ⟨result, after, charged, afterValid, afterBound, afterCost, _⟩ :=
          admission_tick_accounted current currentValid
        rw [charged, bind_tc_ok]
        dsimp only
        cases result with
        | Err error =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              bind_tc_ok]
            change Cost.Valid after ∧ after.remaining.val ≤ before.remaining.val ∧
              after.work.spent.val + after.remaining.val = before.work.spent.val + before.remaining.val ∧ _
            refine ⟨afterValid, by omega, afterCost.trans currentCost, ?_⟩
            intro impossible
            cases impossible
        | Ok value =>
            cases value
            obtain ⟨capture, fetched, captured⟩ := spec_imp_exists
              (alloc.vec.Vec.index_usize_spec level.captures position inside)
            subst capture
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
              alloc.vec.Vec.index_slice_index, fetched]
            change (if level.captures.val[position.val].child >= alloc.vec.Vec.len level.nodes then
                ok (ControlFlow.done (core.result.Result.Err
                  (dependent_occurrence_shared.OccSharedAdmitError.Capture call position), after))
              else do let next ← position + 1#usize; ok (ControlFlow.cont (after, next))) ⦃ _ ⦄
            by_cases bad : level.captures.val[position.val].child >= alloc.vec.Vec.len level.nodes
            · simp only [if_pos bad]
              change Cost.Valid after ∧ after.remaining.val ≤ before.remaining.val ∧
                after.work.spent.val + after.remaining.val = before.work.spent.val + before.remaining.val ∧ _
              refine ⟨afterValid, by omega, afterCost.trans currentCost, ?_⟩
              intro impossible
              cases impossible
            · obtain ⟨next, advanced, nextValue⟩ := spec_imp_exists
                (Usize.add_spec (x := position) (y := 1#usize)
                  (by have := level.captures.property; scalar_tac))
              have nextVal : next.val = position.val + 1 := by simpa using nextValue
              rw [if_neg bad, advanced, bind_tc_ok]
              simp only [spec_ok]
              refine ⟨⟨afterValid, by omega, afterCost.trans currentCost, by omega, ?_⟩, by omega⟩
              intro index bound beforeNext
              by_cases old : index < position.val
              · exact prior index bound old
              · have same : index = position.val := by omega
                subst index
                simpa using Nat.lt_of_not_ge bad
      · have ended : position >= alloc.vec.Vec.len level.captures := by simpa using Nat.le_of_not_gt inside
        rw [if_pos ended]
        simp only [spec_ok]
        refine ⟨currentValid, currentBound, currentCost, ?_⟩
        intro _ capture member
        obtain ⟨index, bound, rfl⟩ := List.mem_iff_getElem.mp member
        exact prior index bound (by omega)
    · exact ⟨valid, Nat.le_refl _, rfl, by simp, by simp⟩
  obtain ⟨⟨result, after⟩, returned, checked⟩ := spec_imp_exists specification
  exact ⟨result, after, returned, checked⟩

theorem validate_entries_accounted (level : dependent_occurrence_shared.Level) (call node : Usize)
    (entries : alloc.vec.Vec Usize) (before : dependent_occurrence_shared.Meter)
    (valid : Cost.Valid before) :
    ∃ result after, dependent_occurrence_shared.validate_entries level call node entries before =
      ok (result, after) ∧ Cost.Valid after ∧ after.remaining.val ≤ before.remaining.val ∧
      after.work.spent.val + after.remaining.val = before.work.spent.val + before.remaining.val ∧
      (result = .Ok () → ∀ entry ∈ entries.val, ∃ capture,
        level.captures.val[entry.val]? = some capture ∧ capture.child.val < node.val) := by
  have specification : dependent_occurrence_shared.validate_entries level call node entries before
      ⦃ fun result => Cost.Valid result.2 ∧ result.2.remaining.val ≤ before.remaining.val ∧
        result.2.work.spent.val + result.2.remaining.val = before.work.spent.val + before.remaining.val ∧
        (result.1 = .Ok () → ∀ entry ∈ entries.val, ∃ capture,
          level.captures.val[entry.val]? = some capture ∧ capture.child.val < node.val) ⦄ := by
    unfold dependent_occurrence_shared.validate_entries dependent_occurrence_shared.validate_entries_loop
    apply loop.spec_decr_nat
      (inv := fun (current, position) => Cost.Valid current ∧
        current.remaining.val ≤ before.remaining.val ∧
        current.work.spent.val + current.remaining.val = before.work.spent.val + before.remaining.val ∧
        position.val ≤ entries.val.length ∧
        ∀ index (bound : index < entries.val.length), index < position.val → ∃ capture,
          level.captures.val[entries.val[index].val]? = some capture ∧ capture.child.val < node.val)
      (measure := fun (_, position) => entries.val.length - position.val)
    · rintro ⟨current, position⟩ ⟨currentValid, currentBound, currentCost, positionBound, prior⟩
      dsimp only
      unfold dependent_occurrence_shared.validate_entries_loop.body
      by_cases inside : position.val < entries.val.length
      · have notEnded : ¬ position >= alloc.vec.Vec.len entries := by simpa using inside
        rw [if_neg notEnded]
        obtain ⟨result, after, charged, afterValid, afterBound, afterCost, _⟩ :=
          admission_tick_accounted current currentValid
        rw [charged, bind_tc_ok]
        dsimp only
        cases result with
        | Err error =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              bind_tc_ok]
            change Cost.Valid after ∧ after.remaining.val ≤ before.remaining.val ∧
              after.work.spent.val + after.remaining.val = before.work.spent.val + before.remaining.val ∧ _
            refine ⟨afterValid, by omega, afterCost.trans currentCost, ?_⟩
            intro impossible
            cases impossible
        | Ok value =>
            cases value
            obtain ⟨entry, fetched, selected⟩ := spec_imp_exists
              (alloc.vec.Vec.index_usize_spec entries position inside)
            subst entry
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
              alloc.vec.Vec.index_slice_index, fetched, alloc.vec.Vec.deref,
              core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq]
            change (match level.captures.val[entries.val[position.val].val]? with
              | none => ok (ControlFlow.done
                  (core.result.Result.Err (dependent_occurrence_shared.OccSharedAdmitError.Node call node), after))
              | some capture => if capture.child >= node then ok (ControlFlow.done
                  (core.result.Result.Err (dependent_occurrence_shared.OccSharedAdmitError.Node call node), after))
                else do let next ← position + 1#usize; ok (ControlFlow.cont (after, next))) ⦃ _ ⦄
            cases located : level.captures.val[entries.val[position.val].val]? with
            | none =>
                simp only [spec_ok]
                refine ⟨afterValid, by omega, afterCost.trans currentCost, ?_⟩
                intro impossible
                cases impossible
            | some capture =>
                change (if capture.child >= node then ok (ControlFlow.done
                    (core.result.Result.Err (dependent_occurrence_shared.OccSharedAdmitError.Node call node), after))
                  else do let next ← position + 1#usize; ok (ControlFlow.cont (after, next))) ⦃ _ ⦄
                by_cases bad : capture.child >= node
                · simp only [if_pos bad, spec_ok]
                  refine ⟨afterValid, by omega, afterCost.trans currentCost, ?_⟩
                  intro impossible
                  cases impossible
                · obtain ⟨next, advanced, nextValue⟩ := spec_imp_exists
                    (Usize.add_spec (x := position) (y := 1#usize)
                      (by have := entries.property; scalar_tac))
                  have nextVal : next.val = position.val + 1 := by simpa using nextValue
                  rw [if_neg bad, advanced, bind_tc_ok]
                  simp only [spec_ok]
                  refine ⟨⟨afterValid, by omega, afterCost.trans currentCost, by omega, ?_⟩, by omega⟩
                  intro index bound beforeNext
                  by_cases old : index < position.val
                  · exact prior index bound old
                  · have same : index = position.val := by omega
                    subst index
                    exact ⟨capture, located, by scalar_tac⟩
      · have ended : position >= alloc.vec.Vec.len entries := by simpa using Nat.le_of_not_gt inside
        rw [if_pos ended]
        simp only [spec_ok]
        refine ⟨currentValid, currentBound, currentCost, ?_⟩
        intro _ entry member
        obtain ⟨index, bound, rfl⟩ := List.mem_iff_getElem.mp member
        exact prior index bound (by omega)
    · exact ⟨valid, Nat.le_refl _, rfl, by simp, by simp⟩
  obtain ⟨⟨result, after⟩, returned, checked⟩ := spec_imp_exists specification
  exact ⟨result, after, returned, checked⟩

theorem validate_node_accounted (level : dependent_occurrence_shared.Level) (call node : Usize)
    (before : dependent_occurrence_shared.Meter) (inside : node.val < level.nodes.val.length)
    (valid : Cost.Valid before) :
    ∃ result after, dependent_occurrence_shared.validate_node level call node before = ok (result, after) ∧
      Cost.Valid after ∧ after.remaining.val ≤ before.remaining.val ∧
      after.work.spent.val + after.remaining.val = before.work.spent.val + before.remaining.val ∧
      (result = .Ok () → (Maps.node level.nodes.val[node.val]).Valid (Maps.level level) node.val) := by
  obtain ⟨result, after, charged, afterValid, afterBound, afterCost, _⟩ :=
    admission_tick_accounted before valid
  rw [dependent_occurrence_shared.validate_node, charged, bind_tc_ok]
  dsimp only
  cases result with
  | Err error =>
      refine ⟨.Err error, after, ?_, afterValid, afterBound, afterCost, ?_⟩
      · simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
      · intro impossible
        cases impossible
  | Ok value =>
      cases value
      obtain ⟨selected, fetched, selectedValue⟩ := spec_imp_exists
        (alloc.vec.Vec.index_usize_spec level.nodes node inside)
      subst selected
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
        alloc.vec.Vec.index_slice_index, fetched]
      cases chosen : level.nodes.val[node.val] with
      | Empty =>
          refine ⟨.Ok (), after, rfl, afterValid, afterBound, afterCost, ?_⟩
          simp [Maps.node, SharedSource.Node.Valid]
      | Emit release slot =>
          by_cases bounded : slot < alloc.vec.Vec.len level.emissions
          · refine ⟨.Ok (), after, by simp [bounded], afterValid, afterBound, afterCost, ?_⟩
            simp only [Maps.node, SharedSource.Node.Valid]
            intro _
            simpa [Maps.level] using bounded
          · refine ⟨.Err (.Node call node), after, by simp [bounded], afterValid, afterBound, afterCost, ?_⟩
            intro impossible
            cases impossible
      | Choice left right =>
          by_cases leftBad : left >= node
          · refine ⟨.Err (.Node call node), after, by simp [leftBad], afterValid, afterBound, afterCost, ?_⟩
            intro impossible
            cases impossible
          · by_cases rightBad : right >= node
            · refine ⟨.Err (.Node call node), after, by simp [leftBad, rightBad],
                afterValid, afterBound, afterCost, ?_⟩
              intro impossible
              cases impossible
            · refine ⟨.Ok (), after, by simp [leftBad, rightBad], afterValid, afterBound, afterCost, ?_⟩
              simp only [Maps.node, SharedSource.Node.Valid]
              intro _
              exact ⟨by scalar_tac, by scalar_tac⟩
      | Gate release child =>
          by_cases bounded : child < node
          · refine ⟨.Ok (), after, by simp [bounded], afterValid, afterBound, afterCost, ?_⟩
            simp only [Maps.node, SharedSource.Node.Valid]
            intro _
            exact bounded
          · refine ⟨.Err (.Node call node), after, by simp [bounded], afterValid, afterBound, afterCost, ?_⟩
            intro impossible
            cases impossible
      | Captured entries =>
          obtain ⟨result, final, checked, finalValid, finalBound, finalCost, observed⟩ :=
            validate_entries_accounted level call node entries after afterValid
          refine ⟨result, final, checked, finalValid, by omega, finalCost.trans afterCost, ?_⟩
          intro success
          simp only [Maps.node, SharedSource.Node.Valid]
          intro entry member
          obtain ⟨raw, retained, rfl⟩ := List.mem_map.mp member
          obtain ⟨capture, located, smaller⟩ := observed success raw retained
          exact ⟨Maps.capture capture, by simpa [Maps.level] using congrArg (Option.map Maps.capture) located,
            smaller⟩

theorem validate_emissions_accounted (raw : dependent_occurrence_shared.Source) (call : Usize)
    (level : dependent_occurrence_shared.Level)
    (located : raw.levels.val[call.val]? = some level) (before : dependent_occurrence_shared.Meter)
    (formed : (Maps.decl level.declaration).Valid ((Maps.source raw).contextAt call.val))
    (valid : Cost.Valid before) :
    ∃ result after, dependent_occurrence_shared.validate_emissions raw call before = ok (result, after) ∧
      Cost.Valid after ∧ after.remaining.val ≤ before.remaining.val ∧
      after.work.spent.val + after.remaining.val = before.work.spent.val + before.remaining.val ∧
      (result = .Ok () → ∀ term ∈ level.emissions.val,
        (Maps.term term).Valid ((Maps.source raw).contextAt call.val) (Maps.decl level.declaration)) := by
  have specification : dependent_occurrence_shared.validate_emissions raw call before ⦃ fun result =>
      Cost.Valid result.2 ∧ result.2.remaining.val ≤ before.remaining.val ∧
        result.2.work.spent.val + result.2.remaining.val = before.work.spent.val + before.remaining.val ∧
        (result.1 = .Ok () → ∀ term ∈ level.emissions.val,
          (Maps.term term).Valid ((Maps.source raw).contextAt call.val) (Maps.decl level.declaration)) ⦄ := by
    obtain ⟨inside, levelValue⟩ := List.getElem?_eq_some_iff.mp located
    obtain ⟨selected, fetched, selectedValue⟩ := spec_imp_exists
      (alloc.vec.Vec.index_usize_spec raw.levels call inside)
    subst selected
    rw [levelValue] at fetched
    unfold dependent_occurrence_shared.validate_emissions
    rw [alloc.vec.Vec.index_slice_index, fetched, bind_tc_ok]
    unfold dependent_occurrence_shared.validate_emissions_loop
    apply loop.spec_decr_nat
      (inv := fun (current, position) => Cost.Valid current ∧
        current.remaining.val ≤ before.remaining.val ∧
        current.work.spent.val + current.remaining.val = before.work.spent.val + before.remaining.val ∧
        position.val ≤ level.emissions.val.length ∧
        ∀ index (bound : index < level.emissions.val.length), index < position.val →
          (Maps.term level.emissions.val[index]).Valid ((Maps.source raw).contextAt call.val)
            (Maps.decl level.declaration))
      (measure := fun (_, position) => level.emissions.val.length - position.val)
    · rintro ⟨current, position⟩ ⟨currentValid, currentBound, currentCost, positionBound, prior⟩
      dsimp only
      unfold dependent_occurrence_shared.validate_emissions_loop.body
      by_cases inside : position.val < level.emissions.val.length
      · have notEnded : ¬ position >= alloc.vec.Vec.len level.emissions := by simpa using inside
        rw [if_neg notEnded]
        obtain ⟨result, after, charged, afterValid, afterBound, afterCost, _⟩ :=
          admission_tick_accounted current currentValid
        rw [charged, bind_tc_ok]
        cases result with
        | Err error =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              bind_tc_ok]
            change Cost.Valid after ∧ after.remaining.val ≤ before.remaining.val ∧
              after.work.spent.val + after.remaining.val = before.work.spent.val + before.remaining.val ∧ _
            refine ⟨afterValid, by omega, afterCost.trans currentCost, ?_⟩
            intro impossible
            cases impossible
        | Ok value =>
            cases value
            obtain ⟨term, fetched, selected⟩ := spec_imp_exists
              (alloc.vec.Vec.index_usize_spec level.emissions position inside)
            subst term
            obtain ⟨answer, tested, observed⟩ :=
              term_valid_observes raw call level.declaration level.emissions.val[position.val] formed
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
              alloc.vec.Vec.index_slice_index, fetched]
            change (do
              let answer ← dependent_occurrence_shared.term_valid raw call level.declaration
                level.emissions.val[position.val]
              if answer then do let next ← position + 1#usize; ok (ControlFlow.cont (after, next))
              else ok (ControlFlow.done
                (core.result.Result.Err (dependent_occurrence_shared.OccSharedAdmitError.Term call position), after))) ⦃ _ ⦄
            rw [tested, bind_tc_ok]
            cases answer with
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
                refine ⟨afterValid, by omega, afterCost.trans currentCost, ?_⟩
                intro impossible
                cases impossible
            | true =>
                obtain ⟨next, advanced, nextValue⟩ := spec_imp_exists
                  (Usize.add_spec (x := position) (y := 1#usize)
                    (by have := level.emissions.property; scalar_tac))
                have nextVal : next.val = position.val + 1 := by simpa using nextValue
                simp only [↓reduceIte, advanced, bind_tc_ok, spec_ok]
                refine ⟨⟨afterValid, by omega, afterCost.trans currentCost, by omega, ?_⟩, by omega⟩
                intro index bound beforeNext
                by_cases old : index < position.val
                · exact prior index bound old
                · have same : index = position.val := by omega
                  subst index
                  exact observed.mp rfl
      · have ended : position >= alloc.vec.Vec.len level.emissions := by simpa using Nat.le_of_not_gt inside
        rw [if_pos ended]
        simp only [spec_ok]
        refine ⟨currentValid, currentBound, currentCost, ?_⟩
        intro _ term member
        obtain ⟨index, bound, rfl⟩ := List.mem_iff_getElem.mp member
        exact prior index bound (by omega)
    · exact ⟨valid, Nat.le_refl _, rfl, by simp, by simp⟩
  obtain ⟨⟨result, after⟩, returned, checked⟩ := spec_imp_exists specification
  exact ⟨result, after, returned, checked⟩

theorem validate_nodes_accounted (level : dependent_occurrence_shared.Level) (call : Usize)
    (before : dependent_occurrence_shared.Meter) (valid : Cost.Valid before) :
    ∃ result after, dependent_occurrence_shared.validate_level_loop0 call before level.emissions
      level.nodes level.captures level.base 0#usize = ok (result, after) ∧
      Cost.Valid after ∧ after.remaining.val ≤ before.remaining.val ∧
      after.work.spent.val + after.remaining.val = before.work.spent.val + before.remaining.val ∧
      (result = .Ok () → ∀ index rawNode, level.nodes.val[index]? = some rawNode →
        (Maps.node rawNode).Valid (Maps.level level) index) := by
  have specification : dependent_occurrence_shared.validate_level_loop0 call before level.emissions
      level.nodes level.captures level.base 0#usize ⦃ fun result =>
      Cost.Valid result.2 ∧ result.2.remaining.val ≤ before.remaining.val ∧
        result.2.work.spent.val + result.2.remaining.val = before.work.spent.val + before.remaining.val ∧
        (result.1 = .Ok () → ∀ index rawNode, level.nodes.val[index]? = some rawNode →
          (Maps.node rawNode).Valid (Maps.level level) index) ⦄ := by
    unfold dependent_occurrence_shared.validate_level_loop0
    apply loop.spec_decr_nat
      (inv := fun (current, position) => Cost.Valid current ∧
        current.remaining.val ≤ before.remaining.val ∧
        current.work.spent.val + current.remaining.val = before.work.spent.val + before.remaining.val ∧
        position.val ≤ level.nodes.val.length ∧
        ∀ index (bound : index < level.nodes.val.length), index < position.val →
          (Maps.node level.nodes.val[index]).Valid (Maps.level level) index)
      (measure := fun (_, position) => level.nodes.val.length - position.val)
    · rintro ⟨current, position⟩ ⟨currentValid, currentBound, currentCost, positionBound, prior⟩
      dsimp only
      unfold dependent_occurrence_shared.validate_level_loop0.body
      by_cases inside : position.val < level.nodes.val.length
      · have notEnded : ¬ position >= alloc.vec.Vec.len level.nodes := by simpa using inside
        rw [if_neg notEnded]
        obtain ⟨result, after, checked, afterValid, afterBound, afterCost, observed⟩ :=
          validate_node_accounted { level with declaration := .OrdinalRoot } call position current inside currentValid
        rw [checked, bind_tc_ok]
        cases result with
        | Err error =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              bind_tc_ok]
            change Cost.Valid after ∧ after.remaining.val ≤ before.remaining.val ∧
              after.work.spent.val + after.remaining.val = before.work.spent.val + before.remaining.val ∧ _
            refine ⟨afterValid, by omega, afterCost.trans currentCost, ?_⟩
            intro impossible
            cases impossible
        | Ok value =>
            cases value
            obtain ⟨next, advanced, nextValue⟩ := spec_imp_exists
              (Usize.add_spec (x := position) (y := 1#usize)
                (by have := level.nodes.property; scalar_tac))
            have nextVal : next.val = position.val + 1 := by simpa using nextValue
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, advanced]
            change (Cost.Valid after ∧ after.remaining.val ≤ before.remaining.val ∧
              after.work.spent.val + after.remaining.val = before.work.spent.val + before.remaining.val ∧
              next.val ≤ level.nodes.val.length ∧
              ∀ index (bound : index < level.nodes.val.length), index < next.val →
                (Maps.node level.nodes.val[index]).Valid (Maps.level level) index) ∧
              level.nodes.val.length - next.val < level.nodes.val.length - position.val
            refine ⟨⟨afterValid, by omega, afterCost.trans currentCost, by omega, ?_⟩, by omega⟩
            intro index bound beforeNext
            by_cases old : index < position.val
            · exact prior index bound old
            · have same : index = position.val := by omega
              subst index
              exact observed rfl
      · have ended : position >= alloc.vec.Vec.len level.nodes := by simpa using Nat.le_of_not_gt inside
        rw [if_pos ended]
        simp only [spec_ok]
        refine ⟨currentValid, currentBound, currentCost, ?_⟩
        intro _ index rawNode located
        obtain ⟨bound, atIndex⟩ := List.getElem?_eq_some_iff.mp located
        rw [← atIndex]
        exact prior index bound (by omega)
    · exact ⟨valid, Nat.le_refl _, rfl, by simp, by simp⟩
  obtain ⟨⟨result, after⟩, returned, checked⟩ := spec_imp_exists specification
  exact ⟨result, after, returned, checked⟩

theorem validate_bits_nodes_eq (call ordinalLevel : Usize)
    (emissions : alloc.vec.Vec dependent_occurrence_shared.Term)
    (nodes : alloc.vec.Vec dependent_occurrence_shared.Node)
    (captures : alloc.vec.Vec dependent_occurrence_shared.Capture) (base position : Usize)
    (meter : dependent_occurrence_shared.Meter) :
    dependent_occurrence_shared.validate_level_loop1 call meter ordinalLevel emissions nodes captures base position =
      dependent_occurrence_shared.validate_level_loop0 call meter emissions nodes captures base position := by
  rfl

private theorem level_checks_accounted (raw : dependent_occurrence_shared.Source) (call : Usize)
    (level : dependent_occurrence_shared.Level)
    (located : raw.levels.val[call.val]? = some level) (before : dependent_occurrence_shared.Meter)
    (formed : (Maps.decl level.declaration).Valid ((Maps.source raw).contextAt call.val))
    (valid : Cost.Valid before) :
    ∃ result after,
      ((do
        let (emissions, middle) ← dependent_occurrence_shared.validate_emissions raw call before
        let control ← core.result.Result.Insts.CoreOpsTry.branch emissions
        match control with
        | .Continue _ =>
          let (captures, next) ← dependent_occurrence_shared.validate_captures level call middle
          let control ← core.result.Result.Insts.CoreOpsTry.branch captures
          match control with
          | .Continue _ =>
            if level.base >= alloc.vec.Vec.len level.nodes then
              ok (.Err (.Node call level.base), next)
            else
              dependent_occurrence_shared.validate_level_loop0 call next level.emissions level.nodes
                level.captures level.base 0#usize
          | .Break residual =>
            let refused ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Unit (core.convert.FromSame dependent_occurrence_shared.OccSharedAdmitError) residual
            ok (refused, next)
        | .Break residual =>
          let refused ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame dependent_occurrence_shared.OccSharedAdmitError) residual
          ok (refused, middle)) : Result
                  ((core.result.Result Unit dependent_occurrence_shared.OccSharedAdmitError) ×
                    dependent_occurrence_shared.Meter)) = ok (result, after) ∧
      Cost.Valid after ∧ after.remaining.val ≤ before.remaining.val ∧
      after.work.spent.val + after.remaining.val = before.work.spent.val + before.remaining.val ∧
      (result = .Ok () → (Maps.level level).Valid ((Maps.source raw).contextAt call.val)) := by
  obtain ⟨emissions, middle, checkedEmissions, middleValid, middleBound, middleCost, emissionsValid⟩ :=
    validate_emissions_accounted raw call level located before formed valid
  cases emissions with
  | Err error =>
      refine ⟨.Err error, middle, ?_, middleValid, middleBound, middleCost,
        by intro impossible; cases impossible⟩
      simp [checkedEmissions, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  | Ok value =>
      cases value
      obtain ⟨captures, next, checkedCaptures, nextValid, nextBound, nextCost, capturesValid⟩ :=
        validate_captures_accounted level call middle middleValid
      cases captures with
      | Err error =>
          refine ⟨.Err error, next, ?_, nextValid, by omega, nextCost.trans middleCost,
            by intro impossible; cases impossible⟩
          simp [checkedEmissions, checkedCaptures, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
      | Ok value =>
          cases value
          by_cases bad : level.base >= alloc.vec.Vec.len level.nodes
          · refine ⟨.Err (.Node call level.base), next, ?_, nextValid, by omega,
              nextCost.trans middleCost, by intro impossible; cases impossible⟩
            simp [checkedEmissions, checkedCaptures, bad,
              core.result.Result.Insts.CoreOpsTry.branch]
          · obtain ⟨result, after, checkedNodes, afterValid, afterBound, afterCost, nodesValid⟩ :=
              validate_nodes_accounted level call next nextValid
            refine ⟨result, after, ?_, afterValid, by omega,
              afterCost.trans (nextCost.trans middleCost), ?_⟩
            · simpa [checkedEmissions, checkedCaptures, bad,
                core.result.Result.Insts.CoreOpsTry.branch] using checkedNodes
            · intro success
              refine ⟨formed, ?_, by simpa [Maps.level] using Nat.lt_of_not_ge bad, ?_, ?_⟩
              · intro term member
                obtain ⟨stored, retained, rfl⟩ := List.mem_map.mp member
                exact emissionsValid rfl stored retained
              · intro index node lookup
                obtain ⟨stored, retained, mapped⟩ : ∃ stored,
                    level.nodes.val[index]? = some stored ∧ Maps.node stored = node := by
                  simpa [Maps.level] using lookup
                rw [← mapped]
                exact nodesValid success index stored retained
              · intro capture member
                obtain ⟨stored, retained, rfl⟩ := List.mem_map.mp member
                simpa [Maps.level, Maps.capture] using capturesValid rfl stored retained

theorem validate_level_accounted (raw : dependent_occurrence_shared.Source) (call : Usize)
    (before : dependent_occurrence_shared.Meter) (inside : call.val < raw.levels.val.length)
    (valid : Cost.Valid before) :
    ∃ result after, dependent_occurrence_shared.validate_level raw call before = ok (result, after) ∧
      Cost.Valid after ∧ after.remaining.val ≤ before.remaining.val ∧
      after.work.spent.val + after.remaining.val = before.work.spent.val + before.remaining.val ∧
      (result = .Ok () →
        (Maps.level raw.levels.val[call.val]).Valid ((Maps.source raw).contextAt call.val)) := by
  obtain ⟨result, first, charged, firstValid, firstBound, firstCost, _⟩ :=
    admission_tick_accounted before valid
  cases result with
  | Err error =>
      refine ⟨.Err error, first, ?_, firstValid, firstBound, firstCost,
        by intro impossible; cases impossible⟩
      simp [dependent_occurrence_shared.validate_level, charged,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  | Ok value =>
      cases value
      obtain ⟨level, fetched, levelValue⟩ := spec_imp_exists
        (alloc.vec.Vec.index_usize_spec raw.levels call inside)
      subst level
      have located : raw.levels.val[call.val]? = some raw.levels.val[call.val] := by simp [inside]
      cases declaration : raw.levels.val[call.val].declaration with
      | OrdinalRoot =>
          have formed : (Maps.decl raw.levels.val[call.val].declaration).Valid
              ((Maps.source raw).contextAt call.val) := by
            simp [declaration, Maps.decl, SharedSource.Decl.Valid]
          obtain ⟨result, after, checked, afterValid, afterBound, afterCost, observed⟩ :=
            level_checks_accounted raw call raw.levels.val[call.val] located first formed firstValid
          refine ⟨result, after, ?_, afterValid, by omega, afterCost.trans firstCost, observed⟩
          simp only [dependent_occurrence_shared.validate_level, charged, bind_tc_ok,
            core.result.Result.Insts.CoreOpsTry.branch, alloc.vec.Vec.index_slice_index, fetched,
            declaration]
          convert checked using 1
          rfl
      | BitsAt ordinal =>
          obtain ⟨answer, tested, observed⟩ := ordinal_field_observes raw call ordinal
          cases answer with
          | false =>
              refine ⟨.Err (.Declaration call), first, ?_, firstValid, firstBound, firstCost,
                by intro impossible; cases impossible⟩
              simp [dependent_occurrence_shared.validate_level, charged,
                alloc.vec.Vec.index_slice_index, fetched, declaration, tested, core.result.Result.Insts.CoreOpsTry.branch]
          | true =>
              have formed : (Maps.decl raw.levels.val[call.val].declaration).Valid
                  ((Maps.source raw).contextAt call.val) := by
                simpa [declaration, Maps.decl, SharedSource.Decl.Valid] using observed.mp rfl
              obtain ⟨result, after, checked, afterValid, afterBound, afterCost, levelValid⟩ :=
                level_checks_accounted raw call raw.levels.val[call.val] located first formed firstValid
              refine ⟨result, after, ?_, afterValid, by omega, afterCost.trans firstCost, levelValid⟩
              simp only [dependent_occurrence_shared.validate_level, charged, bind_tc_ok,
                core.result.Result.Insts.CoreOpsTry.branch, alloc.vec.Vec.index_slice_index, fetched,
                declaration, tested, ↓reduceIte, validate_bits_nodes_eq]
              convert checked using 1
              rfl

open dependent_occurrence_shared

private def validate_table (length : Usize)
    (check : Usize → Meter → Result ((core.result.Result Unit OccSharedAdmitError) × Meter))
    (before : Meter) : Result ((core.result.Result Unit OccSharedAdmitError) × Meter) := do
  loop (fun (current, position) => do
    if position >= length then ok (ControlFlow.done (.Ok (), current))
    else
      let (result, after) ← check position current
      let control ← core.result.Result.Insts.CoreOpsTry.branch result
      match control with
      | .Continue _ =>
        let next ← position + 1#usize
        ok (ControlFlow.cont (after, next))
      | .Break residual =>
        let refused ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame OccSharedAdmitError) residual
        ok (ControlFlow.done (refused, after))) (before, 0#usize)

private theorem validate_table_accounted (length : Usize)
    (check : Usize → Meter → Result ((core.result.Result Unit OccSharedAdmitError) × Meter))
    (property : Usize → Prop)
    (checks : ∀ index current, index.val < length.val → Cost.Valid current →
      ∃ result after, check index current = ok (result, after) ∧
        Cost.Valid after ∧ after.remaining.val ≤ current.remaining.val ∧
        after.work.spent.val + after.remaining.val = current.work.spent.val + current.remaining.val ∧
        (result = .Ok () → property index))
    (before : Meter) (valid : Cost.Valid before) :
    ∃ result after, validate_table length check before = ok (result, after) ∧
      Cost.Valid after ∧ after.remaining.val ≤ before.remaining.val ∧
      after.work.spent.val + after.remaining.val = before.work.spent.val + before.remaining.val ∧
      (result = .Ok () → ∀ index, index.val < length.val → property index) := by
  have specification : validate_table length check before ⦃ fun result =>
      Cost.Valid result.2 ∧ result.2.remaining.val ≤ before.remaining.val ∧
        result.2.work.spent.val + result.2.remaining.val = before.work.spent.val + before.remaining.val ∧
        (result.1 = .Ok () → ∀ index, index.val < length.val → property index) ⦄ := by
    unfold validate_table
    apply loop.spec_decr_nat
      (inv := fun (current, position) => Cost.Valid current ∧
        current.remaining.val ≤ before.remaining.val ∧
        current.work.spent.val + current.remaining.val = before.work.spent.val + before.remaining.val ∧
        position.val ≤ length.val ∧ ∀ index : Usize, index.val < position.val → property index)
      (measure := fun (_, position) => length.val - position.val)
    · rintro ⟨current, position⟩ ⟨currentValid, currentBound, currentCost, positionBound, prior⟩
      dsimp only
      by_cases inside : position.val < length.val
      · have notEnded : ¬ position >= length := by scalar_tac
        rw [if_neg notEnded]
        obtain ⟨result, after, checked, afterValid, afterBound, afterCost, observed⟩ :=
          checks position current inside currentValid
        rw [checked, bind_tc_ok]
        try dsimp only
        cases result with
        | Err error =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              bind_tc_ok]
            change Cost.Valid after ∧ after.remaining.val ≤ before.remaining.val ∧
              after.work.spent.val + after.remaining.val = before.work.spent.val + before.remaining.val ∧ _
            refine ⟨afterValid, by omega, afterCost.trans currentCost, ?_⟩
            intro impossible
            cases impossible
        | Ok value =>
            cases value
            obtain ⟨next, advanced, nextValue⟩ := spec_imp_exists
              (Usize.add_spec (x := position) (y := 1#usize) (by scalar_tac))
            have nextVal : next.val = position.val + 1 := by simpa using nextValue
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, advanced]
            change (Cost.Valid after ∧ after.remaining.val ≤ before.remaining.val ∧
              after.work.spent.val + after.remaining.val = before.work.spent.val + before.remaining.val ∧
              next.val ≤ length.val ∧ ∀ index : Usize, index.val < next.val → property index) ∧
              length.val - next.val < length.val - position.val
            refine ⟨⟨afterValid, by omega, afterCost.trans currentCost, by omega, ?_⟩, by omega⟩
            intro index beforeNext
            by_cases old : index.val < position.val
            · exact prior index old
            · have same : index = position := UScalar.eq_of_val_eq (by omega)
              subst index
              exact observed rfl
      · have ended : position >= length := by scalar_tac
        rw [if_pos ended]
        simp only [spec_ok]
        exact ⟨currentValid, currentBound, currentCost, by intro _ index bound; exact prior index (by omega)⟩
    · exact ⟨valid, Nat.le_refl _, rfl, by simp, by simp⟩
  obtain ⟨⟨result, after⟩, returned, checked⟩ := spec_imp_exists specification
  exact ⟨result, after, returned, checked⟩

theorem validate_levels_accounted (raw : Source) (before : Meter) (valid : Cost.Valid before) :
    ∃ result after, dependent_occurrence_shared.validate_levels raw before = ok (result, after) ∧
      Cost.Valid after ∧ after.remaining.val ≤ before.remaining.val ∧
      after.work.spent.val + after.remaining.val = before.work.spent.val + before.remaining.val ∧
      (result = .Ok () → ∀ (index : Nat) (level : SharedSource.Level),
        (Maps.source raw).levels[index]? = some level →
        level.Valid ((Maps.source raw).contextAt index)) := by
  obtain ⟨result, after, executed, afterValid, afterBound, afterCost, observed⟩ :=
    validate_table_accounted (alloc.vec.Vec.len raw.levels)
      (fun index current => dependent_occurrence_shared.validate_level raw index current)
      (fun index => ∀ level, raw.levels.val[index.val]? = some level →
        (Maps.level level).Valid ((Maps.source raw).contextAt index.val))
      (by
        intro index current inside currentValid
        obtain ⟨result, after, executed, afterValid, afterBound, afterCost, observed⟩ :=
          validate_level_accounted raw index current inside currentValid
        refine ⟨result, after, executed, afterValid, afterBound, afterCost, ?_⟩
        intro success level located
        have same : level = raw.levels.val[index.val] :=
          (List.getElem?_eq_some_iff.mp located).2.symm
        subst level
        exact observed success) before valid
  refine ⟨result, after, ?_, afterValid, afterBound, afterCost, ?_⟩
  · convert executed using 1
    rfl
  · intro success index level lookup
    obtain ⟨stored, retained, mapped⟩ : ∃ stored,
        raw.levels.val[index]? = some stored ∧ Maps.level stored = level := by
      simpa [Maps.source] using lookup
    have inside := (List.getElem?_eq_some_iff.mp retained).1
    let coordinate := Usize.ofNatCore index (by have := raw.levels.property; scalar_tac)
    rw [← mapped]
    exact observed success coordinate inside stored retained

theorem validate_plan_routes_accounted (raw : Source) (planId : Usize) (plan : Plan)
    (located : raw.plans.val[planId.val]? = some plan) (routes : alloc.vec.Vec Usize)
    (before : Meter) (valid : Cost.Valid before) :
    ∃ result after, dependent_occurrence_shared.validate_plan_routes raw planId routes before =
      ok (result, after) ∧ Cost.Valid after ∧ after.remaining.val ≤ before.remaining.val ∧
      after.work.spent.val + after.remaining.val = before.work.spent.val + before.remaining.val ∧
      (result = .Ok () → ∀ routeId ∈ routes.val, ∃ route,
        raw.routes.val[routeId.val]? = some route ∧ route.owner_call = plan.level) := by
  obtain ⟨planBound, planValue⟩ := List.getElem?_eq_some_iff.mp located
  obtain ⟨selected, fetchedPlan, selectedValue⟩ := spec_imp_exists
    (alloc.vec.Vec.index_usize_spec raw.plans planId planBound)
  subst selected
  rw [planValue] at fetchedPlan
  have specification : dependent_occurrence_shared.validate_plan_routes raw planId routes before
      ⦃ fun result => Cost.Valid result.2 ∧ result.2.remaining.val ≤ before.remaining.val ∧
        result.2.work.spent.val + result.2.remaining.val = before.work.spent.val + before.remaining.val ∧
        (result.1 = .Ok () → ∀ routeId ∈ routes.val, ∃ route,
          raw.routes.val[routeId.val]? = some route ∧ route.owner_call = plan.level) ⦄ := by
    unfold dependent_occurrence_shared.validate_plan_routes dependent_occurrence_shared.validate_plan_routes_loop
    apply loop.spec_decr_nat
      (inv := fun (current, position) => Cost.Valid current ∧
        current.remaining.val ≤ before.remaining.val ∧
        current.work.spent.val + current.remaining.val = before.work.spent.val + before.remaining.val ∧
        position.val ≤ routes.val.length ∧
        ∀ index (bound : index < routes.val.length), index < position.val → ∃ route,
          raw.routes.val[routes.val[index].val]? = some route ∧ route.owner_call = plan.level)
      (measure := fun (_, position) => routes.val.length - position.val)
    · rintro ⟨current, position⟩ ⟨currentValid, currentBound, currentCost, positionBound, prior⟩
      dsimp only
      unfold dependent_occurrence_shared.validate_plan_routes_loop.body
      by_cases inside : position.val < routes.val.length
      · have notEnded : ¬ position >= alloc.vec.Vec.len routes := by simpa using inside
        rw [if_neg notEnded]
        obtain ⟨result, after, charged, afterValid, afterBound, afterCost, _⟩ :=
          admission_tick_accounted current currentValid
        rw [charged, bind_tc_ok]
        dsimp only
        cases result with
        | Err error =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              bind_tc_ok]
            change Cost.Valid after ∧ after.remaining.val ≤ before.remaining.val ∧
              after.work.spent.val + after.remaining.val = before.work.spent.val + before.remaining.val ∧ _
            exact ⟨afterValid, by omega, afterCost.trans currentCost, by intro impossible; cases impossible⟩
        | Ok value =>
            cases value
            obtain ⟨identifier, fetched, identifierValue⟩ := spec_imp_exists
              (alloc.vec.Vec.index_usize_spec routes position inside)
            subst identifier
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
              alloc.vec.Vec.index_slice_index, fetched, alloc.vec.Vec.deref,
              core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq]
            change (match raw.routes.val[routes.val[position.val].val]? with
              | none => ok (ControlFlow.done ((.Err (.Plan planId) : core.result.Result Unit OccSharedAdmitError), after))
              | some route => do
                let selected ← alloc.vec.Vec.index_usize raw.plans planId
                if route.owner_call = selected.level then do
                  let next ← position + 1#usize
                  ok (ControlFlow.cont (after, next))
                else ok (ControlFlow.done ((.Err (.Plan planId) : core.result.Result Unit OccSharedAdmitError), after))) ⦃ _ ⦄
            cases routeLookup : raw.routes.val[routes.val[position.val].val]? with
            | none =>
                simp only [spec_ok]
                exact ⟨afterValid, by omega, afterCost.trans currentCost,
                  by intro impossible; cases impossible⟩
            | some route =>
                rw [fetchedPlan]
                change (if route.owner_call = plan.level then do
                    let next ← position + 1#usize
                    ok (ControlFlow.cont (after, next))
                  else ok (ControlFlow.done ((.Err (.Plan planId) : core.result.Result Unit OccSharedAdmitError), after))) ⦃ _ ⦄
                by_cases sameOwner : route.owner_call = plan.level
                · obtain ⟨next, advanced, nextValue⟩ := spec_imp_exists
                    (Usize.add_spec (x := position) (y := 1#usize)
                      (by have := routes.property; scalar_tac))
                  have nextVal : next.val = position.val + 1 := by simpa using nextValue
                  rw [if_pos sameOwner, advanced, bind_tc_ok]
                  simp only [spec_ok]
                  refine ⟨⟨afterValid, by omega, afterCost.trans currentCost, by omega, ?_⟩, by omega⟩
                  intro index bound beforeNext
                  by_cases old : index < position.val
                  · exact prior index bound old
                  · have same : index = position.val := by omega
                    subst index
                    exact ⟨route, routeLookup, sameOwner⟩
                · rw [if_neg sameOwner]
                  simp only [spec_ok]
                  exact ⟨afterValid, by omega, afterCost.trans currentCost,
                    by intro impossible; cases impossible⟩
      · have ended : position >= alloc.vec.Vec.len routes := by simpa using Nat.le_of_not_gt inside
        rw [if_pos ended]
        simp only [spec_ok]
        refine ⟨currentValid, currentBound, currentCost, ?_⟩
        intro _ routeId member
        obtain ⟨index, bound, rfl⟩ := List.mem_iff_getElem.mp member
        exact prior index bound (by omega)
    · exact ⟨valid, Nat.le_refl _, rfl, by simp, by simp⟩
  obtain ⟨⟨result, after⟩, returned, checked⟩ := spec_imp_exists specification
  exact ⟨result, after, returned, checked⟩

private def refusal_error (otherwise : OccSharedAdmitError) : OccSharedError → OccSharedAdmitError
  | .Resource => .Resource
  | _ => otherwise

private theorem mapped_call_valid (raw : Source) (plan : Plan) (selected : Menu)
    (routes : alloc.vec.Vec Usize) (level : Level) (kind : plan.kind = .Call selected routes)
    (located : raw.levels.val[plan.level.val]? = some level)
    (menuValid : (Maps.menu selected).Valid (Maps.level level))
    (count : routes.val.length = level.emissions.val.length)
    (routesValid : ∀ identifier ∈ routes.val, ∃ route,
      raw.routes.val[identifier.val]? = some route ∧ route.owner_call = plan.level) :
    (Maps.plan plan).Valid (Maps.source raw) := by
  simp only [Maps.plan, kind, Maps.planKind, SharedSource.Plan.Valid]
  refine ⟨Maps.level level, ?_, menuValid, ?_, ?_⟩
  · simpa [Maps.source] using congrArg (Option.map Maps.level) located
  · simpa [Maps.level] using count
  · intro identifier member
    obtain ⟨stored, retained, rfl⟩ := List.mem_map.mp member
    obtain ⟨route, lookup, owner⟩ := routesValid stored retained
    exact ⟨Maps.route route, by simpa [Maps.source] using congrArg (Option.map Maps.route) lookup,
      congrArg UScalar.val owner⟩

private theorem assoc_menu_valid (level : Level) (parts : Usize × Usize × Usize)
    (shape : ∃ inner,
      level.nodes.val[level.base.val]? = some (.Choice inner parts.2.2) ∧
      level.nodes.val[inner.val]? = some (.Choice parts.1 parts.2.1)) :
    SharedSource.Menu.Valid (Maps.level level) .headAssoc := by
  obtain ⟨inner, outer, inside⟩ := shape
  refine ⟨parts.1.val, parts.2.1.val, parts.2.2.val, inner.val, ?_, ?_⟩
  · simpa [Maps.level, Maps.node] using congrArg (Option.map Maps.node) outer
  · simpa [Maps.level, Maps.node] using congrArg (Option.map Maps.node) inside

private theorem swap_menu_valid (level : Level) (entries : alloc.vec.Vec Usize)
    (located : level.nodes.val[level.base.val]? = some (.Captured entries))
    (count : entries.val.length = 2) :
    SharedSource.Menu.Valid (Maps.level level) .swapCapturedPair := by
  obtain ⟨first, second, pair⟩ := List.length_eq_two.mp count
  refine ⟨first.val, second.val, ?_⟩
  simpa [Maps.level, Maps.node, pair] using congrArg (Option.map Maps.node) located

theorem validate_plan_accounted (raw : Source) (planId : Usize) (plan : Plan)
    (located : raw.plans.val[planId.val]? = some plan) (before : Meter) (valid : Cost.Valid before) :
    ∃ result after, dependent_occurrence_shared.validate_plan raw planId before = ok (result, after) ∧
      Cost.Valid after ∧ after.remaining.val ≤ before.remaining.val ∧
      after.work.spent.val + after.remaining.val = before.work.spent.val + before.remaining.val ∧
      (result = .Ok () → (Maps.plan plan).Valid (Maps.source raw)) := by
  let post (result : core.result.Result Unit OccSharedAdmitError) (after : Meter) :=
    Cost.Valid after ∧ after.remaining.val ≤ before.remaining.val ∧
      after.work.spent.val + after.remaining.val = before.work.spent.val + before.remaining.val ∧
      (result = .Ok () → (Maps.plan plan).Valid (Maps.source raw))
  change ∃ result after, _ = ok (result, after) ∧ post result after
  have finish (result : core.result.Result Unit OccSharedAdmitError) (after : Meter)
      (afterValid : Cost.Valid after) (bounded : after.remaining.val ≤ before.remaining.val)
      (conserved : after.work.spent.val + after.remaining.val = before.work.spent.val + before.remaining.val)
      (meaning : result = .Ok () → (Maps.plan plan).Valid (Maps.source raw))
      (returned : dependent_occurrence_shared.validate_plan raw planId before = ok (result, after)) :
      ∃ result after, dependent_occurrence_shared.validate_plan raw planId before = ok (result, after) ∧
        post result after := ⟨result, after, returned, afterValid, bounded, conserved, meaning⟩
  have routed (selected : Menu) (routes : alloc.vec.Vec Usize) (level : Level)
      (kind : plan.kind = .Call selected routes)
      (levelLookup : raw.levels.val[plan.level.val]? = some level)
      (menuValid : (Maps.menu selected).Valid (Maps.level level))
      (count : routes.val.length = level.emissions.val.length)
      (middle : Meter) (middleValid : Cost.Valid middle)
      (bounded : middle.remaining.val ≤ before.remaining.val)
      (conserved : middle.work.spent.val + middle.remaining.val = before.work.spent.val + before.remaining.val)
      (replayed : ∀ result after,
        dependent_occurrence_shared.validate_plan_routes raw planId routes middle = ok (result, after) →
        dependent_occurrence_shared.validate_plan raw planId before = ok (result, after)) :
      ∃ result after, dependent_occurrence_shared.validate_plan raw planId before = ok (result, after) ∧
        post result after := by
    obtain ⟨result, after, checked, afterValid, afterBound, afterCost, routeValid⟩ :=
      validate_plan_routes_accounted raw planId plan located routes middle middleValid
    exact finish result after afterValid (by omega) (afterCost.trans conserved)
      (fun success => mapped_call_valid raw plan selected routes level kind levelLookup menuValid count
        (routeValid success)) (replayed result after checked)
  obtain ⟨tickResult, first, charged, firstValid, firstBound, firstCost, _⟩ :=
    admission_tick_accounted before valid
  cases tickResult with
  | Err error =>
      apply finish (.Err error) first firstValid firstBound firstCost (by intro impossible; cases impossible)
      simp [dependent_occurrence_shared.validate_plan, charged,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  | Ok value =>
      cases value
      obtain ⟨planBound, planValue⟩ := List.getElem?_eq_some_iff.mp located
      obtain ⟨selectedPlan, fetched, selectedValue⟩ := spec_imp_exists
        (alloc.vec.Vec.index_usize_spec raw.plans planId planBound)
      subst selectedPlan
      rw [planValue] at fetched
      cases kind : plan.kind with
      | Done =>
          by_cases same : plan.level.val = raw.levels.val.length
          · refine finish (.Ok ()) first firstValid firstBound firstCost ?_ ?_
            · intro _
              simpa [Maps.plan, kind, Maps.planKind, SharedSource.Plan.Valid, Maps.source] using same
            · simp [dependent_occurrence_shared.validate_plan, charged, alloc.vec.Vec.index_slice_index,
                fetched, kind, same, core.result.Result.Insts.CoreOpsTry.branch]
          · apply finish (.Err (.Plan planId)) first firstValid firstBound firstCost
              (by intro impossible; cases impossible)
            simp [dependent_occurrence_shared.validate_plan, charged, alloc.vec.Vec.index_slice_index,
              fetched, kind, same, core.result.Result.Insts.CoreOpsTry.branch]
      | Call selected routes =>
          cases levelLookup : raw.levels.val[plan.level.val]? with
          | none =>
              apply finish (.Err (.Plan planId)) first firstValid firstBound firstCost
                (by intro impossible; cases impossible)
              simp [dependent_occurrence_shared.validate_plan, charged, alloc.vec.Vec.index_slice_index,
                fetched, kind, alloc.vec.Vec.deref, core.slice.Slice.get, core.slice.index.Usize.get,
                Slice.getElem?_Usize_eq, levelLookup, core.result.Result.Insts.CoreOpsTry.branch]
          | some level =>
              by_cases count : routes.val.length = level.emissions.val.length
              · cases selected with
                | Original =>
                    apply routed .Original routes level kind levelLookup (by trivial) count
                      first firstValid firstBound firstCost
                    intro result after checked
                    cases result with
                    | Err error =>
                        simp [dependent_occurrence_shared.validate_plan, charged, alloc.vec.Vec.index_slice_index,
                          fetched, kind, alloc.vec.Vec.deref, core.slice.Slice.get, core.slice.index.Usize.get,
                          Slice.getElem?_Usize_eq, levelLookup, count, checked,
                          core.result.Result.Insts.CoreOpsTry.branch,
                          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
                    | Ok value =>
                        cases value
                        simp [dependent_occurrence_shared.validate_plan, charged, alloc.vec.Vec.index_slice_index,
                          fetched, kind, alloc.vec.Vec.deref, core.slice.Slice.get, core.slice.index.Usize.get,
                          Slice.getElem?_Usize_eq, levelLookup, count, checked,
                          core.result.Result.Insts.CoreOpsTry.branch]
                | HeadAssoc =>
                    obtain ⟨partsResult, middle, partsRun, middleValid, middleBound, middleCost, partsMeaning⟩ :=
                      Navigation.assoc_parts_total level first firstValid
                    cases partsResult with
                    | Err error =>
                        apply finish (.Err (refusal_error (.Plan planId) error)) middle middleValid
                          (by omega) (middleCost.trans firstCost) (by intro impossible; cases impossible)
                        cases error <;>
                          simp [dependent_occurrence_shared.validate_plan, charged, alloc.vec.Vec.index_slice_index,
                            fetched, kind, alloc.vec.Vec.deref, core.slice.Slice.get, core.slice.index.Usize.get,
                            Slice.getElem?_Usize_eq, levelLookup, count, partsRun, refusal_error,
                            core.result.Result.Insts.CoreOpsTry.branch]
                    | Ok parts =>
                        apply routed .HeadAssoc routes level kind levelLookup
                          (assoc_menu_valid level parts (partsMeaning parts rfl)) count middle middleValid
                          (by omega) (middleCost.trans firstCost)
                        intro result after checked
                        cases result with
                        | Err error =>
                            simp [dependent_occurrence_shared.validate_plan, charged, alloc.vec.Vec.index_slice_index,
                              fetched, kind, alloc.vec.Vec.deref, core.slice.Slice.get, core.slice.index.Usize.get,
                              Slice.getElem?_Usize_eq, levelLookup, count, partsRun, checked,
                              core.result.Result.Insts.CoreOpsTry.branch,
                              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
                        | Ok value =>
                            cases value
                            simp [dependent_occurrence_shared.validate_plan, charged, alloc.vec.Vec.index_slice_index,
                              fetched, kind, alloc.vec.Vec.deref, core.slice.Slice.get, core.slice.index.Usize.get,
                              Slice.getElem?_Usize_eq, levelLookup, count, partsRun, checked,
                              core.result.Result.Insts.CoreOpsTry.branch]
                | SwapCapturedPair =>
                    cases nodeLookup : level.nodes.val[level.base.val]? with
                    | none =>
                        apply finish (.Err (.Plan planId)) first firstValid firstBound firstCost
                          (by intro impossible; cases impossible)
                        simp [dependent_occurrence_shared.validate_plan, charged, alloc.vec.Vec.index_slice_index,
                          fetched, kind, alloc.vec.Vec.deref, core.slice.Slice.get, core.slice.index.Usize.get,
                          Slice.getElem?_Usize_eq, levelLookup, count, nodeLookup,
                          core.result.Result.Insts.CoreOpsTry.branch]
                    | some node =>
                        cases node with
                        | Empty | Emit _ _ | Choice _ _ | Gate _ _ =>
                            apply finish (.Err (.Plan planId)) first firstValid firstBound firstCost
                              (by intro impossible; cases impossible)
                            simp [dependent_occurrence_shared.validate_plan, charged, alloc.vec.Vec.index_slice_index,
                              fetched, kind, alloc.vec.Vec.deref, core.slice.Slice.get, core.slice.index.Usize.get,
                              Slice.getElem?_Usize_eq, levelLookup, count, nodeLookup,
                              core.result.Result.Insts.CoreOpsTry.branch]
                        | Captured entries =>
                            by_cases pair : entries.val.length = 2
                            · apply routed .SwapCapturedPair routes level kind levelLookup
                                (swap_menu_valid level entries nodeLookup pair) count first firstValid
                                firstBound firstCost
                              intro result after checked
                              cases result with
                              | Err error =>
                                  simp [dependent_occurrence_shared.validate_plan, charged, alloc.vec.Vec.index_slice_index,
                                    fetched, kind, alloc.vec.Vec.deref, core.slice.Slice.get, core.slice.index.Usize.get,
                                    Slice.getElem?_Usize_eq, levelLookup, count, nodeLookup, pair, checked,
                                    core.result.Result.Insts.CoreOpsTry.branch,
                                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
                              | Ok value =>
                                  cases value
                                  simp [dependent_occurrence_shared.validate_plan, charged, alloc.vec.Vec.index_slice_index,
                                    fetched, kind, alloc.vec.Vec.deref, core.slice.Slice.get, core.slice.index.Usize.get,
                                    Slice.getElem?_Usize_eq, levelLookup, count, nodeLookup, pair, checked,
                                    core.result.Result.Insts.CoreOpsTry.branch]
                            · apply finish (.Err (.Plan planId)) first firstValid firstBound firstCost
                                (by intro impossible; cases impossible)
                              simp [dependent_occurrence_shared.validate_plan, charged, alloc.vec.Vec.index_slice_index,
                                fetched, kind, alloc.vec.Vec.deref, core.slice.Slice.get, core.slice.index.Usize.get,
                                Slice.getElem?_Usize_eq, levelLookup, count, nodeLookup, pair,
                                core.result.Result.Insts.CoreOpsTry.branch]
              · apply finish (.Err (.Plan planId)) first firstValid firstBound firstCost
                  (by intro impossible; cases impossible)
                simp [dependent_occurrence_shared.validate_plan, charged, alloc.vec.Vec.index_slice_index,
                  fetched, kind, alloc.vec.Vec.deref, core.slice.Slice.get, core.slice.index.Usize.get,
                  Slice.getElem?_Usize_eq, levelLookup, count, core.result.Result.Insts.CoreOpsTry.branch]

theorem validate_plans_accounted (raw : Source) (before : Meter) (valid : Cost.Valid before) :
    ∃ result after, dependent_occurrence_shared.validate_plans raw before = ok (result, after) ∧
      Cost.Valid after ∧ after.remaining.val ≤ before.remaining.val ∧
      after.work.spent.val + after.remaining.val = before.work.spent.val + before.remaining.val ∧
      (result = .Ok () → ∀ plan ∈ (Maps.source raw).plans, plan.Valid (Maps.source raw)) := by
  obtain ⟨result, after, executed, afterValid, afterBound, afterCost, observed⟩ :=
    validate_table_accounted (alloc.vec.Vec.len raw.plans)
      (fun index current => dependent_occurrence_shared.validate_plan raw index current)
      (fun index => ∀ plan, raw.plans.val[index.val]? = some plan →
        (Maps.plan plan).Valid (Maps.source raw))
      (by
        intro index current inside currentValid
        obtain ⟨result, after, executed, afterValid, afterBound, afterCost, observed⟩ :=
          validate_plan_accounted raw index raw.plans.val[index.val] (by simp) current currentValid
        refine ⟨result, after, executed, afterValid, afterBound, afterCost, ?_⟩
        intro success plan located
        have same : plan = raw.plans.val[index.val] :=
          (List.getElem?_eq_some_iff.mp located).2.symm
        subst plan
        exact observed success) before valid
  refine ⟨result, after, ?_, afterValid, afterBound, afterCost, ?_⟩
  · convert executed using 1
    rfl
  · intro success plan member
    obtain ⟨stored, retained, rfl⟩ := List.mem_map.mp member
    obtain ⟨index, inside, rfl⟩ := List.mem_iff_getElem.mp retained
    let coordinate := Usize.ofNatCore index (by have := raw.plans.property; scalar_tac)
    exact observed success coordinate inside _ (by simp [coordinate, inside])

private theorem tick_refined (before : Meter) (charge : Charge) (valid : Cost.Valid before) :
    ∃ result after, dependent_occurrence_shared.tick before charge = ok (result, after) ∧
      Cost.Valid after ∧ after.remaining.val ≤ before.remaining.val ∧
      after.work.spent.val + after.remaining.val = before.work.spent.val + before.remaining.val ∧
      after.work.spent.val ≤ before.work.spent.val + 1 ∧
      (∀ error, result = .Err error → error = .Resource ∧ after.remaining.val = 0) ∧
      (result = .Ok () → after.work.spent.val = before.work.spent.val + 1) := by
  by_cases empty : before.remaining = 0#usize
  · refine ⟨.Err .Resource, before, Cost.tick_resource before charge empty, valid, Nat.le_refl _, rfl,
      by omega, ?_, by intro impossible; cases impossible⟩
    intro error same
    cases same
    exact ⟨rfl, by simpa using congrArg UScalar.val empty⟩
  · obtain ⟨after, charged, afterValid, spent, remaining⟩ :=
      Cost.tick_success before charge valid (by scalar_tac)
    refine ⟨.Ok (), after, charged, afterValid, by omega, by omega, by omega, ?_, ?_⟩
    · intro error impossible
      cases impossible
    · intro _
      exact spent

private theorem key_words_accounted (left right : alloc.vec.Vec SiteTag)
    (sameLength : left.val.length = right.val.length) (before : Meter) (valid : Cost.Valid before) :
    ∃ result after, dependent_occurrence_shared.key_equal_loop left right before 0#usize = ok (result, after) ∧
      Cost.Valid after ∧ after.remaining.val ≤ before.remaining.val ∧
      after.work.spent.val + after.remaining.val = before.work.spent.val + before.remaining.val ∧
      (result = .Err .Resource ∨ result = .Ok (decide (left.val.map Maps.siteTag = right.val.map Maps.siteTag))) ∧
      after.work.spent.val ≤ before.work.spent.val + left.val.length ∧
      (result = .Err .Resource → after.remaining.val = 0) := by
  have specification : dependent_occurrence_shared.key_equal_loop left right before 0#usize
      ⦃ fun result => Cost.Valid result.2 ∧ result.2.remaining.val ≤ before.remaining.val ∧
        result.2.work.spent.val + result.2.remaining.val = before.work.spent.val + before.remaining.val ∧
        (result.1 = .Err .Resource ∨
          result.1 = .Ok (decide (left.val.map Maps.siteTag = right.val.map Maps.siteTag))) ∧
        result.2.work.spent.val ≤ before.work.spent.val + left.val.length ∧
        (result.1 = .Err .Resource → result.2.remaining.val = 0) ⦄ := by
    unfold dependent_occurrence_shared.key_equal_loop
    apply loop.spec_decr_nat
      (inv := fun (current, position) => Cost.Valid current ∧
        current.remaining.val ≤ before.remaining.val ∧
        current.work.spent.val + current.remaining.val = before.work.spent.val + before.remaining.val ∧
        position.val ≤ left.val.length ∧ current.work.spent.val = before.work.spent.val + position.val ∧
        ∀ index (bound : index < left.val.length), index < position.val →
          Maps.siteTag left.val[index] = Maps.siteTag right.val[index])
      (measure := fun (_, position) => left.val.length - position.val)
    · rintro ⟨current, position⟩ ⟨currentValid, currentBound, currentCost, positionBound, currentSpent, prior⟩
      dsimp only
      unfold dependent_occurrence_shared.key_equal_loop.body
      by_cases inside : position.val < left.val.length
      · have notEnded : ¬ position >= alloc.vec.Vec.len left := by simpa using inside
        rw [if_neg notEnded]
        obtain ⟨result, after, charged, afterValid, afterBound, afterCost, spentBound, errorMeaning, successSpent⟩ :=
          tick_refined current .KeyTag currentValid
        rw [charged, bind_tc_ok]
        try dsimp only
        cases result with
        | Err error =>
            change Cost.Valid after ∧ after.remaining.val ≤ before.remaining.val ∧
              after.work.spent.val + after.remaining.val = before.work.spent.val + before.remaining.val ∧
              _ ∧ after.work.spent.val ≤ before.work.spent.val + left.val.length ∧ _
            exact ⟨afterValid, by omega, afterCost.trans currentCost, Or.inl rfl, by omega,
              by intro _; exact (errorMeaning error rfl).2⟩
        | Ok value =>
            cases value
            have rightInside : position.val < right.val.length := by omega
            obtain ⟨first, fetchedFirst, firstValue⟩ := spec_imp_exists
              (alloc.vec.Vec.index_usize_spec left position inside)
            obtain ⟨second, fetchedSecond, secondValue⟩ := spec_imp_exists
              (alloc.vec.Vec.index_usize_spec right position rightInside)
            subst first
            subst second
            simp only [alloc.vec.Vec.index_slice_index, fetchedFirst, fetchedSecond, bind_tc_ok,
              Evaluation.site_tag_equal_exact]
            change (if decide (Maps.siteTag left.val[position.val] = Maps.siteTag right.val[position.val]) then do
                let next ← position + 1#usize
                ok (ControlFlow.cont (after, next))
              else ok (ControlFlow.done (core.result.Result.Ok false, after))) ⦃ _ ⦄
            by_cases same : Maps.siteTag left.val[position.val] = Maps.siteTag right.val[position.val]
            · obtain ⟨next, advanced, nextValue⟩ := spec_imp_exists
                (Usize.add_spec (x := position) (y := 1#usize) (by have := left.property; scalar_tac))
              have nextVal : next.val = position.val + 1 := by simpa using nextValue
              simp only [same, decide_true, ↓reduceIte, advanced, bind_tc_ok]
              change (Cost.Valid after ∧ after.remaining.val ≤ before.remaining.val ∧
                after.work.spent.val + after.remaining.val = before.work.spent.val + before.remaining.val ∧
                next.val ≤ left.val.length ∧ after.work.spent.val = before.work.spent.val + next.val ∧
                ∀ index (bound : index < left.val.length), index < next.val →
                  Maps.siteTag left.val[index] = Maps.siteTag right.val[index]) ∧
                left.val.length - next.val < left.val.length - position.val
              refine ⟨⟨afterValid, by omega, afterCost.trans currentCost, by omega,
                by have := successSpent rfl; omega, ?_⟩, by omega⟩
              intro index bound beforeNext
              by_cases old : index < position.val
              · exact prior index bound old
              · have equal : index = position.val := by omega
                subst index
                exact same
            · have different : left.val.map Maps.siteTag ≠ right.val.map Maps.siteTag := by
                intro equal
                have observed := congrArg (fun tags : List SharedSource.SiteTag => tags[position.val]?) equal
                apply same
                simpa [inside, rightInside] using observed
              simp only [same, decide_false, Bool.false_eq_true, ↓reduceIte]
              change Cost.Valid after ∧ after.remaining.val ≤ before.remaining.val ∧
                after.work.spent.val + after.remaining.val = before.work.spent.val + before.remaining.val ∧
                _ ∧ after.work.spent.val ≤ before.work.spent.val + left.val.length ∧ _
              exact ⟨afterValid, by omega, afterCost.trans currentCost,
                Or.inr (by simp [different]), by omega, by intro impossible; cases impossible⟩
      · have ended : position >= alloc.vec.Vec.len left := by simpa using Nat.le_of_not_gt inside
        rw [if_pos ended]
        have equal : left.val.map Maps.siteTag = right.val.map Maps.siteTag := by
          apply List.ext_getElem (by simpa using sameLength)
          intro index leftBound rightBound
          have bound : index < left.val.length := by simpa using leftBound
          simpa using prior index bound (by omega)
        simp only [spec_ok]
        exact ⟨currentValid, currentBound, currentCost, Or.inr (by simp [equal]), by omega,
          by intro impossible; cases impossible⟩
    · exact ⟨valid, Nat.le_refl _, rfl, by simp, by simp, by simp⟩
  obtain ⟨⟨result, after⟩, returned, checked⟩ := spec_imp_exists specification
  exact ⟨result, after, returned, checked⟩

theorem key_equal_accounted (left right : SiteKey) (before : Meter) (valid : Cost.Valid before) :
    ∃ result after, dependent_occurrence_shared.key_equal left right before = ok (result, after) ∧
      Cost.Valid after ∧ after.remaining.val ≤ before.remaining.val ∧
      after.work.spent.val + after.remaining.val = before.work.spent.val + before.remaining.val ∧
      (result = .Err .Resource ∨ result = .Ok (decide (Maps.siteKey left = Maps.siteKey right))) ∧
      after.work.spent.val ≤ before.work.spent.val + left.word.val.length ∧
      (result = .Err .Resource → after.remaining.val = 0) := by
  by_cases samePlan : left.plan.val = right.plan.val
  · by_cases sameLength : left.word.val.length = right.word.val.length
    · obtain ⟨result, after, compared, afterValid, afterBound, afterCost, observed, spentBound, exhausted⟩ :=
        key_words_accounted left.word right.word sameLength before valid
      refine ⟨result, after, ?_, afterValid, afterBound, afterCost, ?_, spentBound, exhausted⟩
      · simpa [dependent_occurrence_shared.key_equal, samePlan, sameLength] using compared
      · simpa [Maps.siteKey, SharedSource.SiteKey.mk.injEq, samePlan] using observed
    · have different : Maps.siteKey left ≠ Maps.siteKey right := by
        intro equal
        apply sameLength
        simpa [Maps.siteKey] using congrArg (fun key : SharedSource.SiteKey => key.word.length) equal
      refine ⟨.Ok false, before, ?_, valid, Nat.le_refl _, rfl,
        Or.inr (by simp [different]), by omega, by intro impossible; cases impossible⟩
      simp [dependent_occurrence_shared.key_equal, samePlan, sameLength]
  · have different : Maps.siteKey left ≠ Maps.siteKey right := by
      intro equal
      exact samePlan (congrArg SharedSource.SiteKey.plan equal)
    refine ⟨.Ok false, before, ?_, valid, Nat.le_refl _, rfl,
      Or.inr (by simp [different]), by omega, by intro impossible; cases impossible⟩
    simp [dependent_occurrence_shared.key_equal, samePlan]

private theorem admission_tick_refined (before : Meter) (valid : Cost.Valid before) :
    ∃ result after, dependent_occurrence_shared.admission_tick before = ok (result, after) ∧
      Cost.Valid after ∧ after.remaining.val ≤ before.remaining.val ∧
      after.work.spent.val + after.remaining.val = before.work.spent.val + before.remaining.val ∧
      after.work.spent.val ≤ before.work.spent.val + 1 ∧
      (∀ error, result = .Err error → error = .Resource ∧ after.remaining.val = 0) := by
  obtain ⟨result, after, charged, afterValid, afterBound, afterCost, spentBound, errorMeaning, _⟩ :=
    tick_refined before .Metadata valid
  cases result with
  | Err error =>
      refine ⟨.Err .Resource, after, ?_, afterValid, afterBound, afterCost, spentBound, ?_⟩
      · simp [dependent_occurrence_shared.admission_tick, charged]
      · intro other same
        cases same
        exact ⟨rfl, (errorMeaning error rfl).2⟩
  | Ok value =>
      cases value
      exact ⟨.Ok (), after, by simp [dependent_occurrence_shared.admission_tick, charged],
        afterValid, afterBound, afterCost, spentBound, by intro error impossible; cases impossible⟩

theorem validate_previous_keys_accounted (routeId : Usize) (cases : alloc.vec.Vec SiteCase)
    (limit : Usize) (bounded : limit.val ≤ cases.val.length) (key : SiteKey)
    (before : Meter) (valid : Cost.Valid before) :
    ∃ result after, dependent_occurrence_shared.validate_case_loop routeId cases limit before
      key.plan key.word 0#usize = ok (result, after) ∧
      Cost.Valid after ∧ after.remaining.val ≤ before.remaining.val ∧
      after.work.spent.val + after.remaining.val = before.work.spent.val + before.remaining.val ∧
      ((result = .Err .Resource ∧ after.remaining.val = 0) ∨
        (result = .Ok () ∧ ∀ index (bound : index < cases.val.length), index < limit.val →
          Maps.siteKey key ≠ Maps.siteKey cases.val[index].key) ∨
        (result = .Err (.DuplicateKey routeId limit) ∧
          ∃ index, ∃ bound : index < cases.val.length, index < limit.val ∧
            Maps.siteKey key = Maps.siteKey cases.val[index].key)) ∧
      after.work.spent.val ≤ before.work.spent.val + limit.val * (key.word.val.length + 1) := by
  have specification : dependent_occurrence_shared.validate_case_loop routeId cases limit before
      key.plan key.word 0#usize ⦃ fun result =>
      Cost.Valid result.2 ∧ result.2.remaining.val ≤ before.remaining.val ∧
        result.2.work.spent.val + result.2.remaining.val = before.work.spent.val + before.remaining.val ∧
        ((result.1 = .Err .Resource ∧ result.2.remaining.val = 0) ∨
          (result.1 = .Ok () ∧ ∀ index (bound : index < cases.val.length), index < limit.val →
            Maps.siteKey key ≠ Maps.siteKey cases.val[index].key) ∨
          (result.1 = .Err (.DuplicateKey routeId limit) ∧
            ∃ index, ∃ bound : index < cases.val.length, index < limit.val ∧
              Maps.siteKey key = Maps.siteKey cases.val[index].key)) ∧
        result.2.work.spent.val ≤ before.work.spent.val + limit.val * (key.word.val.length + 1) ⦄ := by
    unfold dependent_occurrence_shared.validate_case_loop
    apply loop.spec_decr_nat
      (inv := fun (current, position) => Cost.Valid current ∧
        current.remaining.val ≤ before.remaining.val ∧
        current.work.spent.val + current.remaining.val = before.work.spent.val + before.remaining.val ∧
        position.val ≤ limit.val ∧
        current.work.spent.val ≤ before.work.spent.val + position.val * (key.word.val.length + 1) ∧
        ∀ index (bound : index < cases.val.length), index < position.val →
          Maps.siteKey key ≠ Maps.siteKey cases.val[index].key)
      (measure := fun (_, position) => limit.val - position.val)
    · rintro ⟨current, position⟩ ⟨currentValid, currentBound, currentCost, positionBound, currentSpent, prior⟩
      dsimp only
      unfold dependent_occurrence_shared.validate_case_loop.body
      by_cases inside : position.val < limit.val
      · have notEnded : ¬ position >= limit := by scalar_tac
        rw [if_neg notEnded]
        obtain ⟨tickResult, first, charged, firstValid, firstBound, firstCost, firstSpent, tickMeaning⟩ :=
          admission_tick_refined current currentValid
        have prefixBound : (position.val + 1) * (key.word.val.length + 1) ≤
            limit.val * (key.word.val.length + 1) := Nat.mul_le_mul_right _ (by omega)
        have tickBound : first.work.spent.val ≤
            before.work.spent.val + (position.val + 1) * (key.word.val.length + 1) := by
          simp only [Nat.add_mul, Nat.one_mul]
          omega
        rw [charged, bind_tc_ok]
        try dsimp only
        cases tickResult with
        | Err error =>
            obtain ⟨rfl, exhausted⟩ := tickMeaning error rfl
            simp only [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, bind_tc_ok]
            change Cost.Valid first ∧ first.remaining.val ≤ before.remaining.val ∧
              first.work.spent.val + first.remaining.val = before.work.spent.val + before.remaining.val ∧
              _ ∧ first.work.spent.val ≤ before.work.spent.val + limit.val * (key.word.val.length + 1)
            exact ⟨firstValid, by omega, firstCost.trans currentCost, Or.inl ⟨rfl, exhausted⟩, by omega⟩
        | Ok value =>
            cases value
            have caseBound : position.val < cases.val.length := by omega
            obtain ⟨arm, fetched, armValue⟩ := spec_imp_exists
              (alloc.vec.Vec.index_usize_spec cases position caseBound)
            subst arm
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
              alloc.vec.Vec.index_slice_index, fetched]
            change (do
              let (compared, after) ← dependent_occurrence_shared.key_equal key cases.val[position.val].key first
              let control ← core.result.Result.Insts.CoreOpsTry.branch compared
              match control with
              | .Continue same =>
                if same then ok (ControlFlow.done ((.Err (.DuplicateKey routeId limit) : core.result.Result Unit OccSharedAdmitError), after))
                else do
                  let next ← position + 1#usize
                  ok (ControlFlow.cont (after, next))
              | .Break residual =>
                let refused ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  Unit (core.convert.FromSame OccSharedAdmitError) residual
                ok (ControlFlow.done (refused, after))) ⦃ _ ⦄
            obtain ⟨comparison, after, compared, afterValid, afterBound, afterCost, outcome, comparisonSpent, exhausted⟩ :=
              key_equal_accounted key cases.val[position.val].key first firstValid
            have nextSpent : after.work.spent.val ≤
                before.work.spent.val + (position.val + 1) * (key.word.val.length + 1) := by
              simp only [Nat.add_mul, Nat.one_mul]
              omega
            rcases outcome with refused | observed
            · rw [refused] at compared
              rw [compared, bind_tc_ok]
              simp only [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, bind_tc_ok]
              change Cost.Valid after ∧ after.remaining.val ≤ before.remaining.val ∧
                after.work.spent.val + after.remaining.val = before.work.spent.val + before.remaining.val ∧
                _ ∧ after.work.spent.val ≤ before.work.spent.val + limit.val * (key.word.val.length + 1)
              exact ⟨afterValid, by omega, afterCost.trans (firstCost.trans currentCost),
                Or.inl ⟨rfl, exhausted refused⟩, by omega⟩
            · rw [observed] at compared
              rw [compared, bind_tc_ok]
              by_cases same : Maps.siteKey key = Maps.siteKey cases.val[position.val].key
              · simp only [core.result.Result.Insts.CoreOpsTry.branch, same, decide_true]
                change Cost.Valid after ∧ after.remaining.val ≤ before.remaining.val ∧
                  after.work.spent.val + after.remaining.val = before.work.spent.val + before.remaining.val ∧
                  _ ∧ after.work.spent.val ≤ before.work.spent.val + limit.val * (key.word.val.length + 1)
                exact ⟨afterValid, by omega, afterCost.trans (firstCost.trans currentCost),
                  Or.inr (Or.inr ⟨rfl, position.val, caseBound, inside, rfl⟩), by omega⟩
              · obtain ⟨next, advanced, nextValue⟩ := spec_imp_exists
                  (Usize.add_spec (x := position) (y := 1#usize) (by scalar_tac))
                have nextVal : next.val = position.val + 1 := by simpa using nextValue
                simp only [core.result.Result.Insts.CoreOpsTry.branch, same, decide_false, bind_tc_ok, advanced]
                change (Cost.Valid after ∧ after.remaining.val ≤ before.remaining.val ∧
                  after.work.spent.val + after.remaining.val = before.work.spent.val + before.remaining.val ∧
                  next.val ≤ limit.val ∧
                  after.work.spent.val ≤ before.work.spent.val + next.val * (key.word.val.length + 1) ∧
                  ∀ index (bound : index < cases.val.length), index < next.val →
                    Maps.siteKey key ≠ Maps.siteKey cases.val[index].key) ∧
                  limit.val - next.val < limit.val - position.val
                refine ⟨⟨afterValid, by omega, afterCost.trans (firstCost.trans currentCost), by omega,
                  by simpa only [nextVal] using nextSpent, ?_⟩, by omega⟩
                intro index bound beforeNext
                by_cases old : index < position.val
                · exact prior index bound old
                · have equal : index = position.val := by omega
                  subst index
                  exact same
      · have ended : position >= limit := by scalar_tac
        rw [if_pos ended]
        change Cost.Valid current ∧ current.remaining.val ≤ before.remaining.val ∧
          current.work.spent.val + current.remaining.val = before.work.spent.val + before.remaining.val ∧
          _ ∧ current.work.spent.val ≤ before.work.spent.val + limit.val * (key.word.val.length + 1)
        have atEnd : position.val = limit.val := by scalar_tac
        refine ⟨currentValid, currentBound, currentCost, Or.inr (Or.inl ⟨rfl, ?_⟩), ?_⟩
        · intro index bound inside
          exact prior index bound (by omega)
        · simpa only [atEnd] using currentSpent
    · exact ⟨valid, Nat.le_refl _, rfl, by simp, by simp, by simp⟩
  obtain ⟨⟨result, after⟩, returned, checked⟩ := spec_imp_exists specification
  exact ⟨result, after, returned, checked⟩

private theorem site_key_valid_of_walk (raw : Source) (key : SiteKey) (prior : Usize)
    (plan : Plan) (level : Level) (selected : Menu) (routes : alloc.vec.Vec Usize)
    (planLookup : raw.plans.val[key.plan.val]? = some plan) (sameLevel : plan.level.val = prior.val)
    (kind : plan.kind = .Call selected routes) (levelLookup : raw.levels.val[plan.level.val]? = some level)
    (formed : (Maps.level level).Valid ((Maps.source raw).contextAt plan.level.val))
    (before after : Meter) (parsed : Parsed) (valid : Cost.Valid before)
    (walked : dependent_occurrence_shared.walk_site level selected (.Word key.word) 0#usize before =
      ok (.Ok parsed, after)) (finished : parsed.end.val = key.word.val.length) :
    (Maps.source raw).siteKeyAt prior.val (Maps.siteKey key) := by
  obtain ⟨site, word, _⟩ :=
    Navigation.walk_site_word_site level selected key.word before after parsed valid formed walked finished
  refine ⟨Maps.plan plan, Maps.level level, Maps.menu selected, routes.val.map (·.val), ?_,
    sameLevel, ?_, ?_, ?_⟩
  · simpa [Maps.source, Maps.siteKey] using congrArg (Option.map Maps.plan) planLookup
  · simp [Maps.plan, kind, Maps.planKind]
  · simpa [Maps.source, sameLevel] using congrArg (Option.map Maps.level) levelLookup
  · change (((Maps.level level).actualShape (Maps.menu selected)).parse
      (key.word.val.map Maps.siteTag)).isSome
    rw [← word]
    exact ((Maps.level level).actualShape (Maps.menu selected)).parse_siteWord site

theorem validate_case_accounted (raw : Source) (routeId : Usize) (route : Route)
    (routeLookup : raw.routes.val[routeId.val]? = some route)
    (ownerBound : route.owner_call.val < raw.levels.val.length) (prior : Usize)
    (cases : alloc.vec.Vec SiteCase) (index : Usize) (arm : SiteCase)
    (armLookup : cases.val[index.val]? = some arm)
    (levels : ∀ index level, raw.levels.val[index]? = some level →
      (Maps.level level).Valid ((Maps.source raw).contextAt index))
    (before : Meter) (valid : Cost.Valid before) :
    ∃ result after, dependent_occurrence_shared.validate_case raw routeId prior cases index before = ok (result, after) ∧
      Cost.Valid after ∧ after.remaining.val ≤ before.remaining.val ∧
      after.work.spent.val + after.remaining.val = before.work.spent.val + before.remaining.val ∧
      (result = .Ok () → (Maps.source raw).siteKeyAt prior.val (Maps.siteKey arm.key) ∧
        (Maps.source raw).planAt (route.owner_call.val + 1) arm.next.val ∧
        ∀ previous (bound : previous < cases.val.length), previous < index.val →
          Maps.siteKey arm.key ≠ Maps.siteKey cases.val[previous].key) := by
  let post (result : core.result.Result Unit OccSharedAdmitError) (after : Meter) :=
    Cost.Valid after ∧ after.remaining.val ≤ before.remaining.val ∧
      after.work.spent.val + after.remaining.val = before.work.spent.val + before.remaining.val ∧
      (result = .Ok () → (Maps.source raw).siteKeyAt prior.val (Maps.siteKey arm.key) ∧
        (Maps.source raw).planAt (route.owner_call.val + 1) arm.next.val ∧
        ∀ previous (bound : previous < cases.val.length), previous < index.val →
          Maps.siteKey arm.key ≠ Maps.siteKey cases.val[previous].key)
  change ∃ result after, _ = ok (result, after) ∧ post result after
  have finish (result : core.result.Result Unit OccSharedAdmitError) (after : Meter)
      (afterValid : Cost.Valid after) (bounded : after.remaining.val ≤ before.remaining.val)
      (conserved : after.work.spent.val + after.remaining.val = before.work.spent.val + before.remaining.val)
      (meaning : result = .Ok () → (Maps.source raw).siteKeyAt prior.val (Maps.siteKey arm.key) ∧
        (Maps.source raw).planAt (route.owner_call.val + 1) arm.next.val ∧
        ∀ previous (bound : previous < cases.val.length), previous < index.val →
          Maps.siteKey arm.key ≠ Maps.siteKey cases.val[previous].key)
      (returned : dependent_occurrence_shared.validate_case raw routeId prior cases index before = ok (result, after)) :
      ∃ result after, dependent_occurrence_shared.validate_case raw routeId prior cases index before = ok (result, after) ∧
        post result after := ⟨result, after, returned, afterValid, bounded, conserved, meaning⟩
  obtain ⟨armBound, armValue⟩ := List.getElem?_eq_some_iff.mp armLookup
  obtain ⟨selectedArm, fetchedArm, selectedArmValue⟩ := spec_imp_exists
    (alloc.vec.Vec.index_usize_spec cases index armBound)
  subst selectedArm
  rw [armValue] at fetchedArm
  obtain ⟨routeBound, routeValue⟩ := List.getElem?_eq_some_iff.mp routeLookup
  obtain ⟨selectedRoute, fetchedRoute, selectedRouteValue⟩ := spec_imp_exists
    (alloc.vec.Vec.index_usize_spec raw.routes routeId routeBound)
  subst selectedRoute
  rw [routeValue] at fetchedRoute
  obtain ⟨nextLevel, advanced, nextLevelValue⟩ := spec_imp_exists
    (Usize.add_spec (x := route.owner_call) (y := 1#usize) (by have := raw.levels.property; scalar_tac))
  have nextVal : nextLevel.val = route.owner_call.val + 1 := by simpa using nextLevelValue
  obtain ⟨tickResult, first, charged, firstValid, firstBound, firstCost, _⟩ := admission_tick_accounted before valid
  cases tickResult with
  | Err error =>
      apply finish (.Err error) first firstValid firstBound firstCost (by intro impossible; cases impossible)
      simp [dependent_occurrence_shared.validate_case, charged, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  | Ok value =>
      cases value
      obtain ⟨targetAnswer, targetTest, targetMeaning⟩ := target_at_observes raw arm.next nextLevel
      cases targetAnswer with
      | false =>
          apply finish (.Err (.CaseKey routeId index)) first firstValid firstBound firstCost
            (by intro impossible; cases impossible)
          simp [dependent_occurrence_shared.validate_case, charged, alloc.vec.Vec.index_slice_index,
            fetchedArm, fetchedRoute, advanced, targetTest, core.result.Result.Insts.CoreOpsTry.branch]
      | true =>
          have targetValid : (Maps.source raw).planAt (route.owner_call.val + 1) arm.next.val := by
            simpa only [nextVal] using targetMeaning.mp rfl
          cases planLookup : raw.plans.val[arm.key.plan.val]? with
          | none =>
              apply finish (.Err (.CaseKey routeId index)) first firstValid firstBound firstCost
                (by intro impossible; cases impossible)
              simp [dependent_occurrence_shared.validate_case, charged, alloc.vec.Vec.index_slice_index,
                fetchedArm, fetchedRoute, advanced, targetTest, alloc.vec.Vec.deref, core.slice.Slice.get,
                core.slice.index.Usize.get, Slice.getElem?_Usize_eq, planLookup,
                core.result.Result.Insts.CoreOpsTry.branch]
          | some plan =>
              by_cases same : plan.level.val = prior.val
              · have sameRaw : plan.level = prior := UScalar.eq_of_val_eq same
                cases kind : plan.kind with
                | Done =>
                    apply finish (.Err (.CaseKey routeId index)) first firstValid firstBound firstCost
                      (by intro impossible; cases impossible)
                    simp [dependent_occurrence_shared.validate_case, charged, alloc.vec.Vec.index_slice_index,
                      fetchedArm, fetchedRoute, advanced, targetTest, alloc.vec.Vec.deref, core.slice.Slice.get,
                      core.slice.index.Usize.get, Slice.getElem?_Usize_eq, planLookup, kind,
                      core.result.Result.Insts.CoreOpsTry.branch]
                | Call selected routes =>
                    cases levelLookup : raw.levels.val[plan.level.val]? with
                    | none =>
                        apply finish (.Err (.CaseKey routeId index)) first firstValid firstBound firstCost
                          (by intro impossible; cases impossible)
                        simp [dependent_occurrence_shared.validate_case, charged, alloc.vec.Vec.index_slice_index,
                          fetchedArm, fetchedRoute, advanced, targetTest, alloc.vec.Vec.deref, core.slice.Slice.get,
                          core.slice.index.Usize.get, Slice.getElem?_Usize_eq, planLookup, kind, levelLookup,
                          core.result.Result.Insts.CoreOpsTry.branch]
                    | some level =>
                        obtain ⟨walkResult, middle, walked, middleValid, middleBound, middleCost⟩ :=
                          Navigation.walk_site_total level selected (.Word arm.key.word) 0#usize first firstValid
                        cases walkResult with
                        | Err error =>
                            apply finish (.Err (refusal_error (.CaseKey routeId index) error)) middle middleValid
                              (by omega) (middleCost.trans firstCost) (by intro impossible; cases impossible)
                            cases error <;>
                              simp [dependent_occurrence_shared.validate_case, charged, alloc.vec.Vec.index_slice_index,
                                fetchedArm, fetchedRoute, advanced, targetTest, alloc.vec.Vec.deref, core.slice.Slice.get,
                                core.slice.index.Usize.get, Slice.getElem?_Usize_eq, planLookup, if_pos sameRaw, kind, levelLookup,
                                walked, refusal_error, core.result.Result.Insts.CoreOpsTry.branch]
                        | Ok parsed =>
                            by_cases finished : parsed.end.val = arm.key.word.val.length
                            · have finishedRaw : parsed.end = alloc.vec.Vec.len arm.key.word :=
                                UScalar.eq_of_val_eq finished
                              obtain ⟨result, after, previousRun, afterValid, afterBound, afterCost, outcome, _⟩ :=
                                validate_previous_keys_accounted routeId cases index (by omega) arm.key middle middleValid
                              refine finish result after afterValid (by omega) (afterCost.trans (middleCost.trans firstCost))
                                ?_ ?_
                              · intro success
                                have unique : ∀ previous (bound : previous < cases.val.length), previous < index.val →
                                    Maps.siteKey arm.key ≠ Maps.siteKey cases.val[previous].key := by
                                  rcases outcome with ⟨refused, _⟩ | ⟨_, unique⟩ | ⟨refused, _⟩
                                  · rw [success] at refused
                                    cases refused
                                  · exact unique
                                  · rw [success] at refused
                                    cases refused
                                exact ⟨site_key_valid_of_walk raw arm.key prior plan level selected routes planLookup same
                                  kind levelLookup (levels _ _ levelLookup) first middle parsed firstValid walked finished,
                                  targetValid, unique⟩
                              · simp [dependent_occurrence_shared.validate_case, charged, alloc.vec.Vec.index_slice_index,
                                  fetchedArm, fetchedRoute, advanced, targetTest, alloc.vec.Vec.deref, core.slice.Slice.get,
                                  core.slice.index.Usize.get, Slice.getElem?_Usize_eq, planLookup, if_pos sameRaw, kind, levelLookup,
                                  walked, if_pos finishedRaw, previousRun, core.result.Result.Insts.CoreOpsTry.branch]
                            · have unfinished : parsed.end ≠ alloc.vec.Vec.len arm.key.word := by
                                intro equal
                                exact finished (congrArg UScalar.val equal)
                              apply finish (.Err (.CaseKey routeId index)) middle middleValid (by omega)
                                (middleCost.trans firstCost) (by intro impossible; cases impossible)
                              simp [dependent_occurrence_shared.validate_case, charged, alloc.vec.Vec.index_slice_index,
                                fetchedArm, fetchedRoute, advanced, targetTest, alloc.vec.Vec.deref, core.slice.Slice.get,
                                core.slice.index.Usize.get, Slice.getElem?_Usize_eq, planLookup, if_pos sameRaw, kind, levelLookup,
                                walked, unfinished, core.result.Result.Insts.CoreOpsTry.branch]
              · have notSame : plan.level ≠ prior := by
                  intro equal
                  exact same (congrArg UScalar.val equal)
                apply finish (.Err (.CaseKey routeId index)) first firstValid firstBound firstCost
                  (by intro impossible; cases impossible)
                simp [dependent_occurrence_shared.validate_case, charged, alloc.vec.Vec.index_slice_index,
                  fetchedArm, fetchedRoute, advanced, targetTest, alloc.vec.Vec.deref, core.slice.Slice.get,
                  core.slice.index.Usize.get, Slice.getElem?_Usize_eq, planLookup, notSame,
                  core.result.Result.Insts.CoreOpsTry.branch]

theorem validate_cases_accounted (raw : Source) (routeId : Usize) (route : Route)
    (routeLookup : raw.routes.val[routeId.val]? = some route)
    (ownerBound : route.owner_call.val < raw.levels.val.length) (prior : Usize)
    (cases : alloc.vec.Vec SiteCase)
    (levels : ∀ index level, raw.levels.val[index]? = some level →
      (Maps.level level).Valid ((Maps.source raw).contextAt index))
    (before : Meter) (valid : Cost.Valid before) :
    ∃ result after, dependent_occurrence_shared.validate_cases raw routeId prior cases before = ok (result, after) ∧
      Cost.Valid after ∧ after.remaining.val ≤ before.remaining.val ∧
      after.work.spent.val + after.remaining.val = before.work.spent.val + before.remaining.val ∧
      (result = .Ok () → (cases.val.map fun arm => Maps.siteKey arm.key).Nodup ∧
        ∀ arm ∈ cases.val, (Maps.source raw).siteKeyAt prior.val (Maps.siteKey arm.key) ∧
          (Maps.source raw).planAt (route.owner_call.val + 1) arm.next.val) := by
  obtain ⟨result, after, executed, afterValid, afterBound, afterCost, observed⟩ :=
    validate_table_accounted (alloc.vec.Vec.len cases)
      (fun index current => dependent_occurrence_shared.validate_case raw routeId prior cases index current)
      (fun index => ∀ arm, cases.val[index.val]? = some arm →
        (Maps.source raw).siteKeyAt prior.val (Maps.siteKey arm.key) ∧
          (Maps.source raw).planAt (route.owner_call.val + 1) arm.next.val ∧
          ∀ previous (bound : previous < cases.val.length), previous < index.val →
            Maps.siteKey arm.key ≠ Maps.siteKey cases.val[previous].key)
      (by
        intro index current inside currentValid
        obtain ⟨result, after, executed, afterValid, afterBound, afterCost, observed⟩ :=
          validate_case_accounted raw routeId route routeLookup ownerBound prior cases index
            cases.val[index.val] (by simp) levels current currentValid
        refine ⟨result, after, executed, afterValid, afterBound, afterCost, ?_⟩
        intro success arm located
        have same : arm = cases.val[index.val] := (List.getElem?_eq_some_iff.mp located).2.symm
        subst arm
        exact observed success) before valid
  refine ⟨result, after, ?_, afterValid, afterBound, afterCost, ?_⟩
  · convert executed using 1
    rfl
  · intro success
    have checkedIndex (index : Nat) (inside : index < cases.val.length) :
        (Maps.source raw).siteKeyAt prior.val (Maps.siteKey cases.val[index].key) ∧
          (Maps.source raw).planAt (route.owner_call.val + 1) cases.val[index].next.val ∧
          ∀ previous (bound : previous < cases.val.length), previous < index →
            Maps.siteKey cases.val[index].key ≠ Maps.siteKey cases.val[previous].key := by
      let coordinate := Usize.ofNatCore index (by have := cases.property; scalar_tac)
      exact observed success coordinate inside _ (by simp [coordinate, inside])
    constructor
    · apply List.pairwise_iff_getElem.mpr
      intro first second firstBound secondBound earlier
      have firstInside : first < cases.val.length := by simpa using firstBound
      have secondInside : second < cases.val.length := by simpa using secondBound
      simpa only [List.getElem_map] using ((checkedIndex second secondInside).2.2 first firstInside earlier).symm
    · intro arm member
      obtain ⟨index, inside, rfl⟩ := List.mem_iff_getElem.mp member
      exact ⟨(checkedIndex index inside).1, (checkedIndex index inside).2.1⟩

theorem validate_route_accounted (raw : Source) (routeId : Usize) (route : Route)
    (located : raw.routes.val[routeId.val]? = some route)
    (levels : ∀ index level, raw.levels.val[index]? = some level →
      (Maps.level level).Valid ((Maps.source raw).contextAt index))
    (before : Meter) (valid : Cost.Valid before) :
    ∃ result after, dependent_occurrence_shared.validate_route raw routeId before = ok (result, after) ∧
      Cost.Valid after ∧ after.remaining.val ≤ before.remaining.val ∧
      after.work.spent.val + after.remaining.val = before.work.spent.val + before.remaining.val ∧
      (result = .Ok () → (Maps.route route).Valid (Maps.source raw)) := by
  let post (result : core.result.Result Unit OccSharedAdmitError) (after : Meter) :=
    Cost.Valid after ∧ after.remaining.val ≤ before.remaining.val ∧
      after.work.spent.val + after.remaining.val = before.work.spent.val + before.remaining.val ∧
      (result = .Ok () → (Maps.route route).Valid (Maps.source raw))
  change ∃ result after, _ = ok (result, after) ∧ post result after
  have finish (result : core.result.Result Unit OccSharedAdmitError) (after : Meter)
      (afterValid : Cost.Valid after) (bounded : after.remaining.val ≤ before.remaining.val)
      (conserved : after.work.spent.val + after.remaining.val = before.work.spent.val + before.remaining.val)
      (meaning : result = .Ok () → (Maps.route route).Valid (Maps.source raw))
      (returned : dependent_occurrence_shared.validate_route raw routeId before = ok (result, after)) :
      ∃ result after, dependent_occurrence_shared.validate_route raw routeId before = ok (result, after) ∧
        post result after := ⟨result, after, returned, afterValid, bounded, conserved, meaning⟩
  obtain ⟨tickResult, first, charged, firstValid, firstBound, firstCost, _⟩ :=
    admission_tick_accounted before valid
  cases tickResult with
  | Err error =>
      apply finish (.Err error) first firstValid firstBound firstCost (by intro impossible; cases impossible)
      simp [dependent_occurrence_shared.validate_route, charged, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  | Ok value =>
      cases value
      obtain ⟨routeBound, routeValue⟩ := List.getElem?_eq_some_iff.mp located
      obtain ⟨selectedRoute, fetched, selectedValue⟩ := spec_imp_exists
        (alloc.vec.Vec.index_usize_spec raw.routes routeId routeBound)
      subst selectedRoute
      rw [routeValue] at fetched
      by_cases ownerBound : route.owner_call.val < raw.levels.val.length
      · obtain ⟨nextLevel, advanced, nextLevelValue⟩ := spec_imp_exists
          (Usize.add_spec (x := route.owner_call) (y := 1#usize) (by have := raw.levels.property; scalar_tac))
        have nextVal : nextLevel.val = route.owner_call.val + 1 := by simpa using nextLevelValue
        cases kind : route.kind with
        | Closed target =>
            obtain ⟨answer, tested, meaning⟩ := target_at_observes raw target nextLevel
            cases answer with
            | false =>
                apply finish (.Err (.Route routeId)) first firstValid firstBound firstCost
                  (by intro impossible; cases impossible)
                simp [dependent_occurrence_shared.validate_route, charged, alloc.vec.Vec.index_slice_index,
                  fetched, advanced, kind, tested, core.result.Result.Insts.CoreOpsTry.branch]
            | true =>
                refine finish (.Ok ()) first firstValid firstBound firstCost ?_ ?_
                · intro _
                  simp only [Maps.route, kind, Maps.routeKind, SharedSource.Route.Valid]
                  exact ⟨by simpa [Maps.source] using ownerBound, by simpa only [nextVal] using meaning.mp rfl⟩
                · simp [dependent_occurrence_shared.validate_route, charged, alloc.vec.Vec.index_slice_index,
                    fetched, Nat.not_le.mpr ownerBound, advanced, kind, tested, core.result.Result.Insts.CoreOpsTry.branch]
        | Select prior cases otherwise =>
            by_cases future : route.owner_call.val < prior.val
            · apply finish (.Err (.Route routeId)) first firstValid firstBound firstCost
                (by intro impossible; cases impossible)
              simp [dependent_occurrence_shared.validate_route, charged, alloc.vec.Vec.index_slice_index,
                fetched, Nat.not_le.mpr ownerBound, advanced, kind, future, core.result.Result.Insts.CoreOpsTry.branch]
            · have priorTest : prior.val ≤ route.owner_call.val := by omega
              obtain ⟨answer, tested, meaning⟩ := target_at_observes raw otherwise nextLevel
              cases answer with
              | false =>
                  apply finish (.Err (.Route routeId)) first firstValid firstBound firstCost
                    (by intro impossible; cases impossible)
                  simp [dependent_occurrence_shared.validate_route, charged, alloc.vec.Vec.index_slice_index,
                    fetched, advanced, kind, tested, core.result.Result.Insts.CoreOpsTry.branch]
              | true =>
                  obtain ⟨result, after, checked, afterValid, afterBound, afterCost, casesValid⟩ :=
                    validate_cases_accounted raw routeId route located ownerBound prior cases levels first firstValid
                  refine finish result after afterValid (by omega) (afterCost.trans firstCost) ?_ ?_
                  · intro success
                    obtain ⟨distinct, armsValid⟩ := casesValid success
                    simp only [Maps.route, kind, Maps.routeKind, SharedSource.Route.Valid]
                    refine ⟨by simpa [Maps.source] using ownerBound, by scalar_tac, ?_,
                      by simpa only [nextVal] using meaning.mp rfl, ?_⟩
                    · simpa [Maps.siteCase, Function.comp_def] using distinct
                    · intro arm member
                      obtain ⟨stored, retained, rfl⟩ := List.mem_map.mp member
                      exact armsValid stored retained
                  · cases result with
                    | Err error =>
                        simp [dependent_occurrence_shared.validate_route, charged, alloc.vec.Vec.index_slice_index,
                          fetched, Nat.not_le.mpr ownerBound, advanced, kind, Nat.not_lt.mpr priorTest, tested, checked,
                          core.result.Result.Insts.CoreOpsTry.branch,
                          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
                    | Ok value =>
                        cases value
                        simp [dependent_occurrence_shared.validate_route, charged, alloc.vec.Vec.index_slice_index,
                          fetched, Nat.not_le.mpr ownerBound, advanced, kind, Nat.not_lt.mpr priorTest, tested, checked,
                          core.result.Result.Insts.CoreOpsTry.branch]
      · have bad : raw.levels.val.length ≤ route.owner_call.val := Nat.le_of_not_gt ownerBound
        apply finish (.Err (.Route routeId)) first firstValid firstBound firstCost
          (by intro impossible; cases impossible)
        simp [dependent_occurrence_shared.validate_route, charged, alloc.vec.Vec.index_slice_index,
          fetched, bad, core.result.Result.Insts.CoreOpsTry.branch]

theorem validate_routes_accounted (raw : Source)
    (levels : ∀ index level, raw.levels.val[index]? = some level →
      (Maps.level level).Valid ((Maps.source raw).contextAt index))
    (before : Meter) (valid : Cost.Valid before) :
    ∃ result after, dependent_occurrence_shared.validate_routes raw before = ok (result, after) ∧
      Cost.Valid after ∧ after.remaining.val ≤ before.remaining.val ∧
      after.work.spent.val + after.remaining.val = before.work.spent.val + before.remaining.val ∧
      (result = .Ok () → ∀ route ∈ (Maps.source raw).routes, route.Valid (Maps.source raw)) := by
  obtain ⟨result, after, executed, afterValid, afterBound, afterCost, observed⟩ :=
    validate_table_accounted (alloc.vec.Vec.len raw.routes)
      (fun index current => dependent_occurrence_shared.validate_route raw index current)
      (fun index => ∀ route, raw.routes.val[index.val]? = some route →
        (Maps.route route).Valid (Maps.source raw))
      (by
        intro index current inside currentValid
        obtain ⟨result, after, executed, afterValid, afterBound, afterCost, observed⟩ :=
          validate_route_accounted raw index raw.routes.val[index.val] (by simp) levels current currentValid
        refine ⟨result, after, executed, afterValid, afterBound, afterCost, ?_⟩
        intro success route located
        have same : route = raw.routes.val[index.val] := (List.getElem?_eq_some_iff.mp located).2.symm
        subst route
        exact observed success) before valid
  refine ⟨result, after, ?_, afterValid, afterBound, afterCost, ?_⟩
  · convert executed using 1
    rfl
  · intro success route member
    obtain ⟨stored, retained, rfl⟩ := List.mem_map.mp member
    obtain ⟨index, inside, rfl⟩ := List.mem_iff_getElem.mp retained
    let coordinate := Usize.ofNatCore index (by have := raw.routes.property; scalar_tac)
    exact observed success coordinate inside _ (by simp [coordinate, inside])

private def root_checks (source : Source) (meter : Meter) :
    Result ((core.result.Result Unit OccSharedAdmitError) × Meter) := do
  let selected ← core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Plan)
    (alloc.vec.Vec.deref source.plans) source.root_plan
  match selected with
  | none => ok (.Err .Root, meter)
  | some root =>
    if root.level = 0#usize then
      let count := alloc.vec.Vec.len source.levels
      if count = 0#usize then ok (.Ok (), meter)
      else
        match root.kind with
        | .Done => ok (.Err .Root, meter)
        | .Call selected _ =>
          match selected with
          | .Original =>
            let level ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Level) source.levels 0#usize
            let (result, after) ← dependent_occurrence_shared.assoc_parts level meter
            match result with
            | .Ok _ => ok (.Ok (), after)
            | .Err error =>
              match error with
              | .Scope => ok (.Err .Root, after)
              | .Path => ok (.Err .Root, after)
              | .Capacity => ok (.Err .Root, after)
              | .Overflow => ok (.Err .Root, after)
              | .Resource => ok (.Err .Resource, after)
              | .Restriction => ok (.Err .Root, after)
              | .Invariant => ok (.Err .Root, after)
          | .HeadAssoc => ok (.Err .Root, meter)
          | .SwapCapturedPair => ok (.Err .Root, meter)
    else ok (.Err .Root, meter)

private theorem root_checks_accounted (raw : Source) (before : Meter) (valid : Cost.Valid before) :
    ∃ result after, root_checks raw before = ok (result, after) ∧
      Cost.Valid after ∧ after.remaining.val ≤ before.remaining.val ∧
      after.work.spent.val + after.remaining.val = before.work.spent.val + before.remaining.val ∧
      (result = .Ok () → (Maps.source raw).planAt 0 (Maps.source raw).rootPlan ∧
        ((Maps.source raw).levels ≠ [] → ∃ plan level routes,
          (Maps.source raw).plans[(Maps.source raw).rootPlan]? = some plan ∧ plan.level = 0 ∧
            plan.kind = .call .original routes ∧ (Maps.source raw).levels[0]? = some level ∧
            SharedSource.Menu.Valid level .headAssoc)) := by
  let post (result : core.result.Result Unit OccSharedAdmitError) (after : Meter) :=
    Cost.Valid after ∧ after.remaining.val ≤ before.remaining.val ∧
      after.work.spent.val + after.remaining.val = before.work.spent.val + before.remaining.val ∧
      (result = .Ok () → (Maps.source raw).planAt 0 (Maps.source raw).rootPlan ∧
        ((Maps.source raw).levels ≠ [] → ∃ plan level routes,
          (Maps.source raw).plans[(Maps.source raw).rootPlan]? = some plan ∧ plan.level = 0 ∧
            plan.kind = .call .original routes ∧ (Maps.source raw).levels[0]? = some level ∧
            SharedSource.Menu.Valid level .headAssoc))
  change ∃ result after, _ = ok (result, after) ∧ post result after
  have finish (result : core.result.Result Unit OccSharedAdmitError) (after : Meter)
      (afterValid : Cost.Valid after) (bounded : after.remaining.val ≤ before.remaining.val)
      (conserved : after.work.spent.val + after.remaining.val = before.work.spent.val + before.remaining.val)
      (meaning : result = .Ok () → (Maps.source raw).planAt 0 (Maps.source raw).rootPlan ∧
        ((Maps.source raw).levels ≠ [] → ∃ plan level routes,
          (Maps.source raw).plans[(Maps.source raw).rootPlan]? = some plan ∧ plan.level = 0 ∧
            plan.kind = .call .original routes ∧ (Maps.source raw).levels[0]? = some level ∧
            SharedSource.Menu.Valid level .headAssoc))
      (returned : root_checks raw before = ok (result, after)) :
      ∃ result after, root_checks raw before = ok (result, after) ∧ post result after :=
    ⟨result, after, returned, afterValid, bounded, conserved, meaning⟩
  cases rootLookup : raw.plans.val[raw.root_plan.val]? with
  | none =>
      apply finish (.Err .Root) before valid (Nat.le_refl _) rfl (by intro impossible; cases impossible)
      simp [root_checks, alloc.vec.Vec.deref, core.slice.Slice.get, core.slice.index.Usize.get,
        Slice.getElem?_Usize_eq, rootLookup]
  | some root =>
      by_cases zero : root.level = 0#usize
      · have rootValid : (Maps.source raw).planAt 0 (Maps.source raw).rootPlan :=
          ⟨Maps.plan root, by simpa [Maps.source] using congrArg (Option.map Maps.plan) rootLookup,
            congrArg UScalar.val zero⟩
        by_cases empty : alloc.vec.Vec.len raw.levels = 0#usize
        · refine finish (.Ok ()) before valid (Nat.le_refl _) rfl ?_ ?_
          · intro _
            refine ⟨rootValid, ?_⟩
            intro nonempty
            have length : raw.levels.val.length = 0 := congrArg UScalar.val empty
            exact (nonempty (by simp [Maps.source, List.eq_nil_of_length_eq_zero length])).elim
          · simp [root_checks, alloc.vec.Vec.deref, core.slice.Slice.get, core.slice.index.Usize.get,
              Slice.getElem?_Usize_eq, rootLookup, zero, empty]
        · have positive : 0 < raw.levels.val.length := by
            have nonzero : raw.levels.val.length ≠ 0 := by
              intro length
              exact empty (UScalar.eq_of_val_eq length)
            omega
          obtain ⟨level, fetched, levelValue⟩ := spec_imp_exists
            (alloc.vec.Vec.index_usize_spec raw.levels 0#usize (by simpa using positive))
          have levelLookup : raw.levels.val[0]? = some level :=
            List.getElem?_eq_some_iff.mpr ⟨positive, levelValue.symm⟩
          cases kind : root.kind with
          | Done =>
              apply finish (.Err .Root) before valid (Nat.le_refl _) rfl (by intro impossible; cases impossible)
              simp [root_checks, alloc.vec.Vec.deref, core.slice.Slice.get, core.slice.index.Usize.get,
                Slice.getElem?_Usize_eq, rootLookup, zero, empty, kind]
          | Call selected routes =>
              cases selected with
              | HeadAssoc | SwapCapturedPair =>
                  apply finish (.Err .Root) before valid (Nat.le_refl _) rfl (by intro impossible; cases impossible)
                  simp [root_checks, alloc.vec.Vec.deref, core.slice.Slice.get, core.slice.index.Usize.get,
                    Slice.getElem?_Usize_eq, rootLookup, zero, empty, kind]
              | Original =>
                  obtain ⟨partsResult, after, checked, afterValid, afterBound, afterCost, partsMeaning⟩ :=
                    Navigation.assoc_parts_total level before valid
                  cases partsResult with
                  | Err error =>
                      apply finish (.Err (refusal_error .Root error)) after afterValid afterBound afterCost
                        (by intro impossible; cases impossible)
                      cases error <;>
                        simp [root_checks, alloc.vec.Vec.deref, core.slice.Slice.get, core.slice.index.Usize.get,
                          Slice.getElem?_Usize_eq, rootLookup, zero, empty, kind,
                          alloc.vec.Vec.index_slice_index, fetched, checked, refusal_error]
                  | Ok parts =>
                      refine finish (.Ok ()) after afterValid afterBound afterCost ?_ ?_
                      · intro _
                        refine ⟨rootValid, ?_⟩
                        intro _
                        exact ⟨Maps.plan root, Maps.level level, routes.val.map (·.val),
                          by simpa [Maps.source] using congrArg (Option.map Maps.plan) rootLookup,
                          congrArg UScalar.val zero, by simp [Maps.plan, kind, Maps.planKind, Maps.menu],
                          by simpa [Maps.source] using congrArg (Option.map Maps.level) levelLookup,
                          assoc_menu_valid level parts (partsMeaning parts rfl)⟩
                      · simp [root_checks, alloc.vec.Vec.deref, core.slice.Slice.get, core.slice.index.Usize.get,
                          Slice.getElem?_Usize_eq, rootLookup, zero, empty, kind,
                          alloc.vec.Vec.index_slice_index, fetched, checked]
      · apply finish (.Err .Root) before valid (Nat.le_refl _) rfl (by intro impossible; cases impossible)
        simp [root_checks, alloc.vec.Vec.deref, core.slice.Slice.get, core.slice.index.Usize.get,
          Slice.getElem?_Usize_eq, rootLookup, zero]

theorem validate_accounted (raw : Source) (before : Meter) (valid : Cost.Valid before) :
    ∃ result after, dependent_occurrence_shared.validate raw before = ok (result, after) ∧
      Cost.Valid after ∧ after.remaining.val ≤ before.remaining.val ∧
      after.work.spent.val + after.remaining.val = before.work.spent.val + before.remaining.val ∧
      (result = .Ok () → (Maps.source raw).Valid) := by
  let post (result : core.result.Result Unit OccSharedAdmitError) (after : Meter) :=
    Cost.Valid after ∧ after.remaining.val ≤ before.remaining.val ∧
      after.work.spent.val + after.remaining.val = before.work.spent.val + before.remaining.val ∧
      (result = .Ok () → (Maps.source raw).Valid)
  change ∃ result after, _ = ok (result, after) ∧ post result after
  have finish (result : core.result.Result Unit OccSharedAdmitError) (after : Meter)
      (afterValid : Cost.Valid after) (bounded : after.remaining.val ≤ before.remaining.val)
      (conserved : after.work.spent.val + after.remaining.val = before.work.spent.val + before.remaining.val)
      (meaning : result = .Ok () → (Maps.source raw).Valid)
      (returned : dependent_occurrence_shared.validate raw before = ok (result, after)) :
      ∃ result after, dependent_occurrence_shared.validate raw before = ok (result, after) ∧ post result after :=
    ⟨result, after, returned, afterValid, bounded, conserved, meaning⟩
  obtain ⟨tickResult, first, charged, firstValid, firstBound, firstCost, _⟩ := admission_tick_accounted before valid
  cases tickResult with
  | Err error =>
      apply finish (.Err error) first firstValid firstBound firstCost (by intro impossible; cases impossible)
      simp [dependent_occurrence_shared.validate, charged, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  | Ok value =>
      cases value
      by_cases seedValid : (Maps.seed raw.seed).Valid
      · have seedTest : dependent_occurrence_shared.shared_seed.seed_valid raw.seed = ok true := by
          simpa [seedValid] using Evaluation.seed_valid_exact raw.seed
        obtain ⟨levelResult, second, levelsRun, secondValid, secondBound, secondCost, levelsValid⟩ :=
          validate_levels_accounted raw first firstValid
        cases levelResult with
        | Err error =>
            apply finish (.Err error) second secondValid (by omega) (secondCost.trans firstCost)
              (by intro impossible; cases impossible)
            simp [dependent_occurrence_shared.validate, charged, seedTest, levelsRun,
              core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
        | Ok value =>
            cases value
            have rawLevels : ∀ index level, raw.levels.val[index]? = some level →
                (Maps.level level).Valid ((Maps.source raw).contextAt index) := by
              intro index level located
              exact levelsValid rfl index (Maps.level level)
                (by simpa [Maps.source] using congrArg (Option.map Maps.level) located)
            obtain ⟨planResult, third, plansRun, thirdValid, thirdBound, thirdCost, plansValid⟩ :=
              validate_plans_accounted raw second secondValid
            cases planResult with
            | Err error =>
                apply finish (.Err error) third thirdValid (by omega)
                  (thirdCost.trans (secondCost.trans firstCost)) (by intro impossible; cases impossible)
                simp [dependent_occurrence_shared.validate, charged, seedTest, levelsRun, plansRun,
                  core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
            | Ok value =>
                cases value
                obtain ⟨routeResult, fourth, routesRun, fourthValid, fourthBound, fourthCost, routesValid⟩ :=
                  validate_routes_accounted raw rawLevels third thirdValid
                cases routeResult with
                | Err error =>
                    apply finish (.Err error) fourth fourthValid (by omega)
                      (fourthCost.trans (thirdCost.trans (secondCost.trans firstCost)))
                      (by intro impossible; cases impossible)
                    simp [dependent_occurrence_shared.validate, charged, seedTest, levelsRun, plansRun, routesRun,
                      core.result.Result.Insts.CoreOpsTry.branch,
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
                | Ok value =>
                    cases value
                    obtain ⟨result, after, rootRun, afterValid, afterBound, afterCost, rootValid⟩ :=
                      root_checks_accounted raw fourth fourthValid
                    refine finish result after afterValid (by omega)
                      (afterCost.trans (fourthCost.trans (thirdCost.trans (secondCost.trans firstCost)))) ?_ ?_
                    · intro success
                      obtain ⟨root, head⟩ := rootValid success
                      exact ⟨seedValid, levelsValid rfl, plansValid rfl, routesValid rfl, root, head⟩
                    · simp [dependent_occurrence_shared.validate, charged, seedTest,
                        core.result.Result.Insts.CoreOpsTry.branch, levelsRun, plansRun, routesRun]
                      simp [root_checks] at rootRun
                      convert rootRun using 1
                      rfl
      · have seedTest : dependent_occurrence_shared.shared_seed.seed_valid raw.seed = ok false := by
          simpa [seedValid] using Evaluation.seed_valid_exact raw.seed
        apply finish (.Err .Seed) first firstValid firstBound firstCost (by intro impossible; cases impossible)
        simp [dependent_occurrence_shared.validate, charged, seedTest, core.result.Result.Insts.CoreOpsTry.branch]

theorem validate_sound (raw : Source) (before after : Meter) (valid : Cost.Valid before)
    (returned : dependent_occurrence_shared.validate raw before = ok (.Ok (), after)) :
    (Maps.source raw).Valid := by
  obtain ⟨result, actual, executed, _, _, _, sound⟩ := validate_accounted raw before valid
  have same := Result.ok.inj (returned.symm.trans executed)
  have success : result = .Ok () := (congrArg Prod.fst same).symm
  exact sound success

theorem admit_sound (raw : Source) (budget : Usize) (admission : Admission)
    (returned : dependent_occurrence_shared.admit raw budget = ok (.Ok admission)) :
    Checked admission.checked := by
  have retained := admit_retains_source raw budget admission returned
  obtain ⟨initial, initialized⟩ : ∃ work, dependent_occurrence_shared.empty_work = ok work := ⟨_, rfl⟩
  obtain ⟨result, after, validated, _, _, _, sound⟩ :=
    validate_accounted raw ⟨initial, budget⟩ (Cost.initial_valid initial budget initialized)
  rw [dependent_occurrence_shared.admit, initialized, bind_tc_ok, validated, bind_tc_ok] at returned
  cases result with
  | Err error => simp at returned
  | Ok value =>
      cases value
      rw [Checked, retained]
      exact sound rfl

theorem validate_captures_bounded (level : Level) (call : Usize) (before : Meter)
    (valid : Cost.Valid before) :
    ∃ result after, dependent_occurrence_shared.validate_captures level call before = ok (result, after) ∧
      Cost.Valid after ∧ after.work.spent.val ≤ before.work.spent.val + level.captures.val.length ∧
      ((∀ capture ∈ level.captures.val, capture.child.val < level.nodes.val.length) →
        result = .Ok () ∨ result = .Err .Resource ∧ after.remaining.val = 0) := by
  have specification : dependent_occurrence_shared.validate_captures level call before ⦃ fun result =>
      Cost.Valid result.2 ∧
        result.2.work.spent.val ≤ before.work.spent.val + level.captures.val.length ∧
        ((∀ capture ∈ level.captures.val, capture.child.val < level.nodes.val.length) →
          result.1 = .Ok () ∨ result.1 = .Err .Resource ∧ result.2.remaining.val = 0) ⦄ := by
    unfold dependent_occurrence_shared.validate_captures dependent_occurrence_shared.validate_captures_loop
    apply loop.spec_decr_nat
      (inv := fun (current, position) => Cost.Valid current ∧
        current.work.spent.val ≤ before.work.spent.val + position.val ∧
        position.val ≤ level.captures.val.length)
      (measure := fun (_, position) => level.captures.val.length - position.val)
    · rintro ⟨current, position⟩ ⟨currentValid, currentWork, positionBound⟩
      dsimp only
      unfold dependent_occurrence_shared.validate_captures_loop.body
      by_cases inside : position.val < level.captures.val.length
      · have notEnded : ¬ position >= alloc.vec.Vec.len level.captures := by simpa using inside
        rw [if_neg notEnded]
        obtain ⟨result, after, charged, afterValid, _, _, spent, refused⟩ :=
          admission_tick_refined current currentValid
        rw [charged, bind_tc_ok]
        dsimp only
        cases result with
        | Err error =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              bind_tc_ok]
            change Cost.Valid after ∧ after.work.spent.val ≤ before.work.spent.val + _ ∧ _
            exact ⟨afterValid, by omega, fun _ => Or.inr ⟨congrArg core.result.Result.Err (refused error rfl).1,
              (refused error rfl).2⟩⟩
        | Ok value =>
            cases value
            obtain ⟨capture, fetched, selected⟩ := spec_imp_exists
              (alloc.vec.Vec.index_usize_spec level.captures position inside)
            subst capture
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
              alloc.vec.Vec.index_slice_index, fetched]
            change (if level.captures.val[position.val].child >= alloc.vec.Vec.len level.nodes then
                ok (ControlFlow.done ((.Err (.Capture call position) :
                  core.result.Result Unit OccSharedAdmitError), after))
              else do let next ← position + 1#usize; ok (ControlFlow.cont (after, next))) ⦃ _ ⦄
            by_cases bad : level.captures.val[position.val].child >= alloc.vec.Vec.len level.nodes
            · simp only [if_pos bad, spec_ok]
              refine ⟨afterValid, by omega, ?_⟩
              intro formed
              have bounded := formed level.captures.val[position.val] (List.getElem_mem inside)
              exact False.elim (by simpa using (Nat.not_le_of_lt bounded) bad)
            · obtain ⟨next, advanced, nextValue⟩ := spec_imp_exists
                (Usize.add_spec (x := position) (y := 1#usize)
                  (by have := level.captures.property; scalar_tac))
              have nextVal : next.val = position.val + 1 := by simpa using nextValue
              rw [if_neg bad, advanced, bind_tc_ok]
              simp only [spec_ok]
              exact ⟨⟨afterValid, by omega, by omega⟩, by omega⟩
      · have ended : position >= alloc.vec.Vec.len level.captures := by simpa using Nat.le_of_not_gt inside
        rw [if_pos ended]
        simp only [spec_ok]
        exact ⟨currentValid, by omega, by simp⟩
    · exact ⟨valid, by simp, by simp⟩
  obtain ⟨⟨result, after⟩, returned, checked⟩ := spec_imp_exists specification
  exact ⟨result, after, returned, checked⟩

theorem validate_entries_bounded (level : Level) (call node : Usize)
    (entries : alloc.vec.Vec Usize) (before : Meter) (valid : Cost.Valid before) :
    ∃ result after, dependent_occurrence_shared.validate_entries level call node entries before =
      ok (result, after) ∧ Cost.Valid after ∧
      after.work.spent.val ≤ before.work.spent.val + entries.val.length ∧
      ((∀ entry ∈ entries.val, ∃ capture,
          level.captures.val[entry.val]? = some capture ∧ capture.child.val < node.val) →
        result = .Ok () ∨ result = .Err .Resource ∧ after.remaining.val = 0) := by
  have specification : dependent_occurrence_shared.validate_entries level call node entries before
      ⦃ fun result => Cost.Valid result.2 ∧
        result.2.work.spent.val ≤ before.work.spent.val + entries.val.length ∧
        ((∀ entry ∈ entries.val, ∃ capture,
            level.captures.val[entry.val]? = some capture ∧ capture.child.val < node.val) →
          result.1 = .Ok () ∨ result.1 = .Err .Resource ∧ result.2.remaining.val = 0) ⦄ := by
    unfold dependent_occurrence_shared.validate_entries dependent_occurrence_shared.validate_entries_loop
    apply loop.spec_decr_nat
      (inv := fun (current, position) => Cost.Valid current ∧
        current.work.spent.val ≤ before.work.spent.val + position.val ∧ position.val ≤ entries.val.length)
      (measure := fun (_, position) => entries.val.length - position.val)
    · rintro ⟨current, position⟩ ⟨currentValid, currentWork, positionBound⟩
      dsimp only
      unfold dependent_occurrence_shared.validate_entries_loop.body
      by_cases inside : position.val < entries.val.length
      · have notEnded : ¬ position >= alloc.vec.Vec.len entries := by simpa using inside
        rw [if_neg notEnded]
        obtain ⟨result, after, charged, afterValid, _, _, spent, refused⟩ :=
          admission_tick_refined current currentValid
        rw [charged, bind_tc_ok]
        dsimp only
        cases result with
        | Err error =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              bind_tc_ok]
            change Cost.Valid after ∧ after.work.spent.val ≤ before.work.spent.val + _ ∧ _
            exact ⟨afterValid, by omega, fun _ => Or.inr ⟨congrArg core.result.Result.Err (refused error rfl).1,
              (refused error rfl).2⟩⟩
        | Ok value =>
            cases value
            obtain ⟨entry, fetched, selected⟩ := spec_imp_exists
              (alloc.vec.Vec.index_usize_spec entries position inside)
            subst entry
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
              alloc.vec.Vec.index_slice_index, fetched, alloc.vec.Vec.deref,
              core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq]
            change (match level.captures.val[entries.val[position.val].val]? with
              | none => ok (ControlFlow.done ((.Err (.Node call node) :
                  core.result.Result Unit OccSharedAdmitError), after))
              | some capture => if capture.child >= node then ok (ControlFlow.done
                  (.Err (.Node call node), after))
                else do let next ← position + 1#usize; ok (ControlFlow.cont (after, next))) ⦃ _ ⦄
            cases located : level.captures.val[entries.val[position.val].val]? with
            | none =>
                simp only [spec_ok]
                refine ⟨afterValid, by omega, ?_⟩
                intro formed
                obtain ⟨capture, retained, _⟩ := formed entries.val[position.val] (List.getElem_mem inside)
                simp [located] at retained
            | some capture =>
                change (if capture.child >= node then ok (ControlFlow.done
                    ((.Err (.Node call node) : core.result.Result Unit OccSharedAdmitError), after))
                  else do let next ← position + 1#usize; ok (ControlFlow.cont (after, next))) ⦃ _ ⦄
                by_cases bad : capture.child >= node
                · simp only [if_pos bad, spec_ok]
                  refine ⟨afterValid, by omega, ?_⟩
                  intro formed
                  obtain ⟨stored, retained, smaller⟩ :=
                    formed entries.val[position.val] (List.getElem_mem inside)
                  have same : stored = capture := by simpa [located] using retained.symm
                  subst stored
                  exact False.elim (by scalar_tac)
                · obtain ⟨next, advanced, nextValue⟩ := spec_imp_exists
                    (Usize.add_spec (x := position) (y := 1#usize)
                      (by have := entries.property; scalar_tac))
                  have nextVal : next.val = position.val + 1 := by simpa using nextValue
                  rw [if_neg bad, advanced, bind_tc_ok]
                  simp only [spec_ok]
                  exact ⟨⟨afterValid, by omega, by omega⟩, by omega⟩
      · have ended : position >= alloc.vec.Vec.len entries := by simpa using Nat.le_of_not_gt inside
        rw [if_pos ended]
        simp only [spec_ok]
        exact ⟨currentValid, by omega, by simp⟩
    · exact ⟨valid, by simp, by simp⟩
  obtain ⟨⟨result, after⟩, returned, checked⟩ := spec_imp_exists specification
  exact ⟨result, after, returned, checked⟩

theorem validate_node_bounded (level : Level) (call node : Usize) (before : Meter)
    (inside : node.val < level.nodes.val.length) (valid : Cost.Valid before) :
    ∃ result after, dependent_occurrence_shared.validate_node level call node before = ok (result, after) ∧
      Cost.Valid after ∧ after.work.spent.val ≤ before.work.spent.val +
        (Maps.node level.nodes.val[node.val]).cells ∧
      ((Maps.node level.nodes.val[node.val]).Valid (Maps.level level) node.val →
        result = .Ok () ∨ result = .Err .Resource ∧ after.remaining.val = 0) := by
  obtain ⟨result, after, charged, afterValid, _, _, spent, refused⟩ :=
    admission_tick_refined before valid
  rw [dependent_occurrence_shared.validate_node, charged, bind_tc_ok]
  dsimp only
  cases result with
  | Err error =>
      refine ⟨.Err error, after, ?_, afterValid, ?_, ?_⟩
      · simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
      · have positive : 1 ≤ (Maps.node level.nodes.val[node.val]).cells := by
          cases level.nodes.val[node.val] <;> simp [Maps.node, SharedSource.Node.cells]
        omega
      · exact fun _ => Or.inr ⟨congrArg core.result.Result.Err (refused error rfl).1,
          (refused error rfl).2⟩
  | Ok value =>
      cases value
      obtain ⟨selected, fetched, selectedValue⟩ := spec_imp_exists
        (alloc.vec.Vec.index_usize_spec level.nodes node inside)
      subst selected
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
        alloc.vec.Vec.index_slice_index, fetched]
      cases chosen : level.nodes.val[node.val] with
      | Empty =>
          exact ⟨.Ok (), after, rfl, afterValid, by simpa [Maps.node, SharedSource.Node.cells] using spent,
            fun _ => Or.inl rfl⟩
      | Emit release slot =>
          by_cases bounded : slot < alloc.vec.Vec.len level.emissions
          · exact ⟨.Ok (), after, by simp [bounded], afterValid,
              by simpa [Maps.node, SharedSource.Node.cells] using spent, fun _ => Or.inl rfl⟩
          · refine ⟨.Err (.Node call node), after, by simp [bounded], afterValid,
              by simpa [Maps.node, SharedSource.Node.cells] using spent, ?_⟩
            intro formed
            exact False.elim (bounded (by simpa [Maps.node, Maps.level, SharedSource.Node.Valid] using formed))
      | Choice left right =>
          by_cases leftBad : left >= node
          · refine ⟨.Err (.Node call node), after, by simp [leftBad], afterValid,
              by simpa [Maps.node, SharedSource.Node.cells] using spent, ?_⟩
            intro formed
            simp only [Maps.node, SharedSource.Node.Valid] at formed
            exact False.elim (by scalar_tac)
          · by_cases rightBad : right >= node
            · refine ⟨.Err (.Node call node), after, by simp [leftBad, rightBad], afterValid,
                by simpa [Maps.node, SharedSource.Node.cells] using spent, ?_⟩
              intro formed
              simp only [Maps.node, SharedSource.Node.Valid] at formed
              exact False.elim (by scalar_tac)
            · exact ⟨.Ok (), after, by simp [leftBad, rightBad], afterValid,
                by simpa [Maps.node, SharedSource.Node.cells] using spent, fun _ => Or.inl rfl⟩
      | Gate release child =>
          by_cases bounded : child < node
          · exact ⟨.Ok (), after, by simp [bounded], afterValid,
              by simpa [Maps.node, SharedSource.Node.cells] using spent, fun _ => Or.inl rfl⟩
          · refine ⟨.Err (.Node call node), after, by simp [bounded], afterValid,
              by simpa [Maps.node, SharedSource.Node.cells] using spent, ?_⟩
            intro formed
            exact False.elim (bounded (by simpa [Maps.node, SharedSource.Node.Valid] using formed))
      | Captured entries =>
          obtain ⟨result, final, checked, finalValid, finalWork, complete⟩ :=
            validate_entries_bounded level call node entries after afterValid
          refine ⟨result, final, checked, finalValid, ?_, ?_⟩
          · simp only [Maps.node, SharedSource.Node.cells, List.length_map]
            omega
          · intro formed
            apply complete
            intro entry member
            obtain ⟨capture, located, smaller⟩ := formed entry.val (List.mem_map.mpr ⟨entry, member, rfl⟩)
            obtain ⟨stored, retained, mapped⟩ : ∃ stored,
                level.captures.val[entry.val]? = some stored ∧ Maps.capture stored = capture := by
              simpa [Maps.level] using located
            exact ⟨stored, retained, by simpa [← mapped, Maps.capture] using smaller⟩

theorem validate_emissions_bounded (raw : Source) (call : Usize) (level : Level)
    (located : raw.levels.val[call.val]? = some level) (before : Meter)
    (formed : (Maps.decl level.declaration).Valid ((Maps.source raw).contextAt call.val))
    (valid : Cost.Valid before) :
    ∃ result after, dependent_occurrence_shared.validate_emissions raw call before = ok (result, after) ∧
      Cost.Valid after ∧ after.work.spent.val ≤ before.work.spent.val + level.emissions.val.length ∧
      ((∀ term ∈ level.emissions.val,
          (Maps.term term).Valid ((Maps.source raw).contextAt call.val) (Maps.decl level.declaration)) →
        result = .Ok () ∨ result = .Err .Resource ∧ after.remaining.val = 0) := by
  have specification : dependent_occurrence_shared.validate_emissions raw call before ⦃ fun result =>
      Cost.Valid result.2 ∧ result.2.work.spent.val ≤ before.work.spent.val + level.emissions.val.length ∧
        ((∀ term ∈ level.emissions.val,
            (Maps.term term).Valid ((Maps.source raw).contextAt call.val) (Maps.decl level.declaration)) →
          result.1 = .Ok () ∨ result.1 = .Err .Resource ∧ result.2.remaining.val = 0) ⦄ := by
    obtain ⟨inside, levelValue⟩ := List.getElem?_eq_some_iff.mp located
    obtain ⟨selected, fetched, selectedValue⟩ := spec_imp_exists
      (alloc.vec.Vec.index_usize_spec raw.levels call inside)
    subst selected
    rw [levelValue] at fetched
    unfold dependent_occurrence_shared.validate_emissions
    rw [alloc.vec.Vec.index_slice_index, fetched, bind_tc_ok]
    unfold dependent_occurrence_shared.validate_emissions_loop
    apply loop.spec_decr_nat
      (inv := fun (current, position) => Cost.Valid current ∧
        current.work.spent.val ≤ before.work.spent.val + position.val ∧
        position.val ≤ level.emissions.val.length)
      (measure := fun (_, position) => level.emissions.val.length - position.val)
    · rintro ⟨current, position⟩ ⟨currentValid, currentWork, positionBound⟩
      dsimp only
      unfold dependent_occurrence_shared.validate_emissions_loop.body
      by_cases inside : position.val < level.emissions.val.length
      · have notEnded : ¬ position >= alloc.vec.Vec.len level.emissions := by simpa using inside
        rw [if_neg notEnded]
        obtain ⟨result, after, charged, afterValid, _, _, spent, refused⟩ :=
          admission_tick_refined current currentValid
        rw [charged, bind_tc_ok]
        cases result with
        | Err error =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              bind_tc_ok]
            change Cost.Valid after ∧ after.work.spent.val ≤ before.work.spent.val + _ ∧ _
            exact ⟨afterValid, by omega, fun _ => Or.inr ⟨congrArg core.result.Result.Err (refused error rfl).1,
              (refused error rfl).2⟩⟩
        | Ok value =>
            cases value
            obtain ⟨term, fetched, selected⟩ := spec_imp_exists
              (alloc.vec.Vec.index_usize_spec level.emissions position inside)
            subst term
            obtain ⟨answer, tested, observed⟩ :=
              term_valid_observes raw call level.declaration level.emissions.val[position.val] formed
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
              alloc.vec.Vec.index_slice_index, fetched]
            change (do
              let answer ← dependent_occurrence_shared.term_valid raw call level.declaration
                level.emissions.val[position.val]
              if answer then do let next ← position + 1#usize; ok (ControlFlow.cont (after, next))
              else ok (ControlFlow.done ((.Err (.Term call position) :
                core.result.Result Unit OccSharedAdmitError), after))) ⦃ _ ⦄
            rw [tested, bind_tc_ok]
            cases answer with
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
                refine ⟨afterValid, by omega, ?_⟩
                intro terms
                have impossible := observed.mpr (terms _ (List.getElem_mem inside))
                cases impossible
            | true =>
                obtain ⟨next, advanced, nextValue⟩ := spec_imp_exists
                  (Usize.add_spec (x := position) (y := 1#usize)
                    (by have := level.emissions.property; scalar_tac))
                have nextVal : next.val = position.val + 1 := by simpa using nextValue
                simp only [↓reduceIte, advanced, bind_tc_ok, spec_ok]
                exact ⟨⟨afterValid, by omega, by omega⟩, by omega⟩
      · have ended : position >= alloc.vec.Vec.len level.emissions := by simpa using Nat.le_of_not_gt inside
        rw [if_pos ended]
        simp only [spec_ok]
        exact ⟨currentValid, by omega, by simp⟩
    · exact ⟨valid, by simp, by simp⟩
  obtain ⟨⟨result, after⟩, returned, checked⟩ := spec_imp_exists specification
  exact ⟨result, after, returned, checked⟩

private theorem validate_table_bounded (length : Usize)
    (check : Usize → Meter → Result ((core.result.Result Unit OccSharedAdmitError) × Meter))
    (property : Usize → Prop) (charge : Nat)
    (checks : ∀ index current, index.val < length.val → Cost.Valid current →
      ∃ result after, check index current = ok (result, after) ∧ Cost.Valid after ∧
        after.work.spent.val ≤ current.work.spent.val + charge ∧
        (property index → result = .Ok () ∨ result = .Err .Resource ∧ after.remaining.val = 0))
    (before : Meter) (valid : Cost.Valid before) :
    ∃ result after, validate_table length check before = ok (result, after) ∧ Cost.Valid after ∧
      after.work.spent.val ≤ before.work.spent.val + length.val * charge ∧
      ((∀ index, index.val < length.val → property index) →
        result = .Ok () ∨ result = .Err .Resource ∧ after.remaining.val = 0) := by
  have specification : validate_table length check before ⦃ fun result =>
      Cost.Valid result.2 ∧ result.2.work.spent.val ≤ before.work.spent.val + length.val * charge ∧
        ((∀ index, index.val < length.val → property index) →
          result.1 = .Ok () ∨ result.1 = .Err .Resource ∧ result.2.remaining.val = 0) ⦄ := by
    unfold validate_table
    apply loop.spec_decr_nat
      (inv := fun (current, position) => Cost.Valid current ∧
        current.work.spent.val ≤ before.work.spent.val + position.val * charge ∧
        position.val ≤ length.val)
      (measure := fun (_, position) => length.val - position.val)
    · rintro ⟨current, position⟩ ⟨currentValid, currentWork, positionBound⟩
      dsimp only
      by_cases inside : position.val < length.val
      · have notEnded : ¬ position >= length := by scalar_tac
        rw [if_neg notEnded]
        obtain ⟨result, after, checked, afterValid, spent, complete⟩ :=
          checks position current inside currentValid
        have stepWork : after.work.spent.val ≤ before.work.spent.val + (position.val + 1) * charge := by
          rw [Nat.add_mul]
          simp only [Nat.one_mul]
          omega
        have totalWork : after.work.spent.val ≤ before.work.spent.val + length.val * charge :=
          le_trans stepWork (Nat.add_le_add_left (Nat.mul_le_mul_right charge (by omega)) _)
        rw [checked, bind_tc_ok]
        try dsimp only
        cases result with
        | Err error =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              bind_tc_ok]
            change Cost.Valid after ∧ after.work.spent.val ≤ before.work.spent.val + length.val * charge ∧ _
            exact ⟨afterValid, totalWork, fun properties => complete (properties position inside)⟩
        | Ok value =>
            cases value
            obtain ⟨next, advanced, nextValue⟩ := spec_imp_exists
              (Usize.add_spec (x := position) (y := 1#usize) (by scalar_tac))
            have nextVal : next.val = position.val + 1 := by simpa using nextValue
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, advanced]
            change (Cost.Valid after ∧ after.work.spent.val ≤ before.work.spent.val + next.val * charge ∧
                next.val ≤ length.val) ∧ length.val - next.val < length.val - position.val
            exact ⟨⟨afterValid, by simpa [nextVal] using stepWork, by omega⟩, by omega⟩
      · have ended : position >= length := by scalar_tac
        rw [if_pos ended]
        simp only [spec_ok]
        exact ⟨currentValid,
          le_trans currentWork (Nat.add_le_add_left (Nat.mul_le_mul_right charge positionBound) _), by simp⟩
    · exact ⟨valid, by simp, by simp⟩
  obtain ⟨⟨result, after⟩, returned, checked⟩ := spec_imp_exists specification
  exact ⟨result, after, returned, checked⟩

private theorem member_weight_le_sum {α : Type} (weight : α → Nat) {items : List α} {item : α}
    (member : item ∈ items) : weight item ≤ (items.map weight).sum := by
  induction items with
  | nil => cases member
  | cons head tail ih =>
      simp only [List.mem_cons] at member
      simp only [List.map_cons, List.sum_cons]
      rcases member with rfl | member
      · omega
      · have := ih member
        omega

theorem validate_nodes_bounded (level : Level) (call : Usize) (before : Meter) (valid : Cost.Valid before) :
    ∃ result after, dependent_occurrence_shared.validate_level_loop0 call before level.emissions
      level.nodes level.captures level.base 0#usize = ok (result, after) ∧ Cost.Valid after ∧
      after.work.spent.val ≤ before.work.spent.val + level.nodes.val.length *
        (level.nodes.val.map fun node => (Maps.node node).cells).sum ∧
      ((∀ index rawNode, level.nodes.val[index]? = some rawNode →
          (Maps.node rawNode).Valid (Maps.level level) index) →
        result = .Ok () ∨ result = .Err .Resource ∧ after.remaining.val = 0) := by
  obtain ⟨result, after, executed, afterValid, work, complete⟩ :=
    validate_table_bounded (alloc.vec.Vec.len level.nodes)
      (fun index current => dependent_occurrence_shared.validate_node
        { level with declaration := .OrdinalRoot } call index current)
      (fun index => ∀ rawNode, level.nodes.val[index.val]? = some rawNode →
        (Maps.node rawNode).Valid (Maps.level level) index.val)
      (level.nodes.val.map fun node => (Maps.node node).cells).sum
      (by
        intro index current inside currentValid
        obtain ⟨result, after, checked, afterValid, work, complete⟩ :=
          validate_node_bounded { level with declaration := .OrdinalRoot } call index current inside currentValid
        refine ⟨result, after, checked, afterValid, ?_, ?_⟩
        · have bounded := member_weight_le_sum (fun node => (Maps.node node).cells) (List.getElem_mem inside)
          exact le_trans work (Nat.add_le_add_left bounded _)
        · intro formed
          apply complete
          exact formed _ (by simp)) before valid
  refine ⟨result, after, ?_, afterValid, work, ?_⟩
  · convert executed using 1
    rfl
  · intro formed
    exact complete (fun index _ => formed index.val)

private theorem raw_nodes_length_le_cells (nodes : List dependent_occurrence_shared.Node) :
    nodes.length ≤ (nodes.map fun node => (Maps.node node).cells).sum := by
  induction nodes with
  | nil => simp
  | cons head tail ih =>
      have positive : 1 ≤ (Maps.node head).cells := by
        cases head <;> simp [Maps.node, SharedSource.Node.cells]
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega

private theorem level_cell_bounds (level : Level) :
    level.nodes.val.length ≤ (Maps.level level).cells ∧
      (level.nodes.val.map fun node => (Maps.node node).cells).sum ≤ (Maps.level level).cells ∧
      1 + level.emissions.val.length + level.captures.val.length ≤ (Maps.level level).cells := by
  have := raw_nodes_length_le_cells level.nodes.val
  simp only [Maps.level, SharedSource.Level.cells, List.length_map, List.map_map, Function.comp_def]
  omega

private def level_tail (raw : Source) (call : Usize) (level : Level) (before : Meter) :
    Result ((core.result.Result Unit OccSharedAdmitError) × Meter) := do
  let (emissions, middle) ← dependent_occurrence_shared.validate_emissions raw call before
  let control ← core.result.Result.Insts.CoreOpsTry.branch emissions
  match control with
  | .Continue _ =>
    let (captures, next) ← dependent_occurrence_shared.validate_captures level call middle
    let control ← core.result.Result.Insts.CoreOpsTry.branch captures
    match control with
    | .Continue _ =>
      if level.base >= alloc.vec.Vec.len level.nodes then ok (.Err (.Node call level.base), next)
      else
        dependent_occurrence_shared.validate_level_loop0 call next level.emissions level.nodes
          level.captures level.base 0#usize
    | .Break residual =>
      let refused ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame OccSharedAdmitError) residual
      ok (refused, next)
  | .Break residual =>
    let refused ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Unit (core.convert.FromSame OccSharedAdmitError) residual
    ok (refused, middle)

private theorem level_tail_bounded (raw : Source) (call : Usize) (level : Level)
    (located : raw.levels.val[call.val]? = some level) (before : Meter)
    (formed : (Maps.decl level.declaration).Valid ((Maps.source raw).contextAt call.val))
    (valid : Cost.Valid before) :
    ∃ result after, level_tail raw call level before = ok (result, after) ∧ Cost.Valid after ∧
      after.work.spent.val ≤ before.work.spent.val + (Maps.level level).cells * ((Maps.level level).cells + 1) ∧
      ((Maps.level level).Valid ((Maps.source raw).contextAt call.val) →
        result = .Ok () ∨ result = .Err .Resource ∧ after.remaining.val = 0) := by
  have bounds := level_cell_bounds level
  have productBound := Nat.mul_le_mul bounds.1 bounds.2.1
  have allowance : level.emissions.val.length + level.captures.val.length + level.nodes.val.length *
      (level.nodes.val.map fun node => (Maps.node node).cells).sum ≤
      (Maps.level level).cells * ((Maps.level level).cells + 1) := by nlinarith [bounds.2.2]
  obtain ⟨emissions, middle, checkedEmissions, middleValid, middleWork, emissionsComplete⟩ :=
    validate_emissions_bounded raw call level located before formed valid
  cases emissions with
  | Err error =>
      refine ⟨.Err error, middle, ?_, middleValid, by omega, ?_⟩
      · simp [level_tail, checkedEmissions, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
      · intro formation
        apply emissionsComplete
        intro term member
        exact formation.emissions _ (List.mem_map.mpr ⟨term, member, rfl⟩)
  | Ok value =>
      cases value
      obtain ⟨captures, next, checkedCaptures, nextValid, nextWork, capturesComplete⟩ :=
        validate_captures_bounded level call middle middleValid
      cases captures with
      | Err error =>
          refine ⟨.Err error, next, ?_, nextValid, by omega, ?_⟩
          · simp [level_tail, checkedEmissions, checkedCaptures, core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
          · intro formation
            apply capturesComplete
            intro capture member
            simpa [Maps.level, Maps.capture] using
              formation.captures _ (List.mem_map.mpr ⟨capture, member, rfl⟩)
      | Ok value =>
          cases value
          by_cases bad : level.base >= alloc.vec.Vec.len level.nodes
          · refine ⟨.Err (.Node call level.base), next, ?_, nextValid, by omega, ?_⟩
            · simp [level_tail, checkedEmissions, checkedCaptures, bad,
                core.result.Result.Insts.CoreOpsTry.branch]
            · intro formation
              have bounded := formation.base
              simp only [Maps.level, List.length_map] at bounded
              exact False.elim (by scalar_tac)
          · obtain ⟨result, after, checkedNodes, afterValid, afterWork, nodesComplete⟩ :=
              validate_nodes_bounded level call next nextValid
            refine ⟨result, after, ?_, afterValid, by omega, ?_⟩
            · simpa [level_tail, checkedEmissions, checkedCaptures, bad,
                core.result.Result.Insts.CoreOpsTry.branch] using checkedNodes
            · intro formation
              apply nodesComplete
              intro index node located
              exact formation.nodes index (Maps.node node)
                (by simpa [Maps.level] using congrArg (Option.map Maps.node) located)

theorem validate_level_bounded (raw : Source) (call : Usize) (before : Meter)
    (inside : call.val < raw.levels.val.length) (valid : Cost.Valid before) :
    ∃ result after, dependent_occurrence_shared.validate_level raw call before = ok (result, after) ∧
      Cost.Valid after ∧ after.work.spent.val ≤ before.work.spent.val + 1 +
        (Maps.level raw.levels.val[call.val]).cells * ((Maps.level raw.levels.val[call.val]).cells + 1) ∧
      ((Maps.level raw.levels.val[call.val]).Valid ((Maps.source raw).contextAt call.val) →
        result = .Ok () ∨ result = .Err .Resource ∧ after.remaining.val = 0) := by
  obtain ⟨result, first, charged, firstValid, _, _, firstWork, refused⟩ :=
    admission_tick_refined before valid
  cases result with
  | Err error =>
      refine ⟨.Err error, first, ?_, firstValid, by omega, fun _ =>
        Or.inr ⟨congrArg core.result.Result.Err (refused error rfl).1, (refused error rfl).2⟩⟩
      simp [dependent_occurrence_shared.validate_level, charged, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  | Ok value =>
      cases value
      obtain ⟨level, fetched, selected⟩ := spec_imp_exists
        (alloc.vec.Vec.index_usize_spec raw.levels call inside)
      subst level
      have located : raw.levels.val[call.val]? = some raw.levels.val[call.val] := by simp [inside]
      cases declaration : raw.levels.val[call.val].declaration with
      | OrdinalRoot =>
          have formed : (Maps.decl raw.levels.val[call.val].declaration).Valid
              ((Maps.source raw).contextAt call.val) := by
            simp [declaration, Maps.decl, SharedSource.Decl.Valid]
          obtain ⟨result, after, checked, afterValid, work, complete⟩ :=
            level_tail_bounded raw call raw.levels.val[call.val] located first formed firstValid
          refine ⟨result, after, ?_, afterValid, by omega, complete⟩
          simp only [dependent_occurrence_shared.validate_level, charged, bind_tc_ok,
            core.result.Result.Insts.CoreOpsTry.branch, alloc.vec.Vec.index_slice_index, fetched, declaration]
          convert checked using 1
          rfl
      | BitsAt ordinal =>
          obtain ⟨answer, tested, observed⟩ := ordinal_field_observes raw call ordinal
          cases answer with
          | false =>
              refine ⟨.Err (.Declaration call), first, ?_, firstValid, by omega, ?_⟩
              · simp [dependent_occurrence_shared.validate_level, charged, alloc.vec.Vec.index_slice_index,
                  fetched, declaration, tested, core.result.Result.Insts.CoreOpsTry.branch]
              · intro formation
                have declarationValid := formation.declaration
                have impossible := observed.mpr (by
                  simpa [Maps.level, declaration, Maps.decl, SharedSource.Decl.Valid] using declarationValid)
                cases impossible
          | true =>
              have formed : (Maps.decl raw.levels.val[call.val].declaration).Valid
                  ((Maps.source raw).contextAt call.val) := by
                simpa [declaration, Maps.decl, SharedSource.Decl.Valid] using observed.mp rfl
              obtain ⟨result, after, checked, afterValid, work, complete⟩ :=
                level_tail_bounded raw call raw.levels.val[call.val] located first formed firstValid
              refine ⟨result, after, ?_, afterValid, by omega, complete⟩
              simp only [dependent_occurrence_shared.validate_level, charged, bind_tc_ok,
                core.result.Result.Insts.CoreOpsTry.branch, alloc.vec.Vec.index_slice_index, fetched,
                declaration, tested, ↓reduceIte, validate_bits_nodes_eq]
              convert checked using 1
              rfl

private theorem length_le_weight_sum {α : Type} (weight : α → Nat)
    (positive : ∀ item, 1 ≤ weight item) (items : List α) :
    items.length ≤ (items.map weight).sum := by
  induction items with
  | nil => simp
  | cons head tail ih =>
      have := positive head
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega

private theorem source_level_cell_le (raw : Source) (level : Level) (member : level ∈ raw.levels.val) :
    (Maps.level level).cells ≤ (Maps.source raw).cells := by
  have := member_weight_le_sum (fun level => (Maps.level level).cells) member
  simp only [Maps.source, SharedSource.Source.cells, List.map_map, Function.comp_def]
  omega

private theorem source_levels_length_le (raw : Source) : raw.levels.val.length ≤ (Maps.source raw).cells := by
  have := length_le_weight_sum (fun level => (Maps.level level).cells)
    (by intro level; have := (level_cell_bounds level).2.2; omega) raw.levels.val
  simp only [Maps.source, SharedSource.Source.cells, List.map_map, Function.comp_def]
  omega

theorem validate_levels_bounded (raw : Source) (before : Meter) (valid : Cost.Valid before) :
    ∃ result after, dependent_occurrence_shared.validate_levels raw before = ok (result, after) ∧
      Cost.Valid after ∧ after.work.spent.val ≤ before.work.spent.val +
        (Maps.source raw).cells * (1 + (Maps.source raw).cells * ((Maps.source raw).cells + 1)) ∧
      ((∀ index (level : SharedSource.Level), (Maps.source raw).levels[index]? = some level →
          level.Valid ((Maps.source raw).contextAt index)) →
        result = .Ok () ∨ result = .Err .Resource ∧ after.remaining.val = 0) := by
  obtain ⟨result, after, executed, afterValid, work, complete⟩ :=
    validate_table_bounded (alloc.vec.Vec.len raw.levels)
      (fun index current => dependent_occurrence_shared.validate_level raw index current)
      (fun index => ∀ level, raw.levels.val[index.val]? = some level →
        (Maps.level level).Valid ((Maps.source raw).contextAt index.val))
      (1 + (Maps.source raw).cells * ((Maps.source raw).cells + 1))
      (by
        intro index current inside currentValid
        obtain ⟨result, after, executed, afterValid, work, complete⟩ :=
          validate_level_bounded raw index current inside currentValid
        have cellBound := source_level_cell_le raw raw.levels.val[index.val] (List.getElem_mem inside)
        have productBound := Nat.mul_le_mul cellBound (Nat.add_le_add_right cellBound 1)
        refine ⟨result, after, executed, afterValid, by omega, ?_⟩
        intro formation
        apply complete
        exact formation _ (by simp)) before valid
  refine ⟨result, after, ?_, afterValid, ?_, ?_⟩
  · convert executed using 1
    rfl
  · exact le_trans work (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (source_levels_length_le raw)) _)
  · intro formation
    apply complete
    intro index _ level located
    exact formation index.val (Maps.level level)
      (by simpa [Maps.source] using congrArg (Option.map Maps.level) located)

theorem validate_plan_routes_bounded (raw : Source) (planId : Usize) (plan : Plan)
    (located : raw.plans.val[planId.val]? = some plan) (routes : alloc.vec.Vec Usize)
    (before : Meter) (valid : Cost.Valid before) :
    ∃ result after, dependent_occurrence_shared.validate_plan_routes raw planId routes before =
      ok (result, after) ∧ Cost.Valid after ∧ after.work.spent.val ≤ before.work.spent.val + routes.val.length ∧
      ((∀ routeId ∈ routes.val, ∃ route,
          raw.routes.val[routeId.val]? = some route ∧ route.owner_call = plan.level) →
        result = .Ok () ∨ result = .Err .Resource ∧ after.remaining.val = 0) := by
  obtain ⟨planBound, planValue⟩ := List.getElem?_eq_some_iff.mp located
  obtain ⟨selected, fetchedPlan, selectedValue⟩ := spec_imp_exists
    (alloc.vec.Vec.index_usize_spec raw.plans planId planBound)
  subst selected
  rw [planValue] at fetchedPlan
  have specification : dependent_occurrence_shared.validate_plan_routes raw planId routes before
      ⦃ fun result => Cost.Valid result.2 ∧ result.2.work.spent.val ≤ before.work.spent.val + routes.val.length ∧
        ((∀ routeId ∈ routes.val, ∃ route,
            raw.routes.val[routeId.val]? = some route ∧ route.owner_call = plan.level) →
          result.1 = .Ok () ∨ result.1 = .Err .Resource ∧ result.2.remaining.val = 0) ⦄ := by
    unfold dependent_occurrence_shared.validate_plan_routes dependent_occurrence_shared.validate_plan_routes_loop
    apply loop.spec_decr_nat
      (inv := fun (current, position) => Cost.Valid current ∧
        current.work.spent.val ≤ before.work.spent.val + position.val ∧ position.val ≤ routes.val.length)
      (measure := fun (_, position) => routes.val.length - position.val)
    · rintro ⟨current, position⟩ ⟨currentValid, currentWork, positionBound⟩
      dsimp only
      unfold dependent_occurrence_shared.validate_plan_routes_loop.body
      by_cases inside : position.val < routes.val.length
      · have notEnded : ¬ position >= alloc.vec.Vec.len routes := by simpa using inside
        rw [if_neg notEnded]
        obtain ⟨result, after, charged, afterValid, _, _, spent, refused⟩ :=
          admission_tick_refined current currentValid
        rw [charged, bind_tc_ok]
        dsimp only
        cases result with
        | Err error =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              bind_tc_ok]
            change Cost.Valid after ∧ after.work.spent.val ≤ before.work.spent.val + _ ∧ _
            exact ⟨afterValid, by omega, fun _ => Or.inr ⟨congrArg core.result.Result.Err (refused error rfl).1,
              (refused error rfl).2⟩⟩
        | Ok value =>
            cases value
            obtain ⟨identifier, fetched, selected⟩ := spec_imp_exists
              (alloc.vec.Vec.index_usize_spec routes position inside)
            subst identifier
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
              alloc.vec.Vec.index_slice_index, fetched, alloc.vec.Vec.deref,
              core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq]
            change (match raw.routes.val[routes.val[position.val].val]? with
              | none => ok (ControlFlow.done ((.Err (.Plan planId) : core.result.Result Unit OccSharedAdmitError), after))
              | some route => do
                let selected ← alloc.vec.Vec.index_usize raw.plans planId
                if route.owner_call = selected.level then do
                  let next ← position + 1#usize
                  ok (ControlFlow.cont (after, next))
                else ok (ControlFlow.done ((.Err (.Plan planId) : core.result.Result Unit OccSharedAdmitError), after))) ⦃ _ ⦄
            cases routeLookup : raw.routes.val[routes.val[position.val].val]? with
            | none =>
                simp only [spec_ok]
                refine ⟨afterValid, by omega, ?_⟩
                intro formed
                obtain ⟨route, retained, _⟩ := formed routes.val[position.val] (List.getElem_mem inside)
                simp [routeLookup] at retained
            | some route =>
                rw [fetchedPlan]
                change (if route.owner_call = plan.level then do
                    let next ← position + 1#usize
                    ok (ControlFlow.cont (after, next))
                  else ok (ControlFlow.done ((.Err (.Plan planId) : core.result.Result Unit OccSharedAdmitError), after))) ⦃ _ ⦄
                by_cases sameOwner : route.owner_call = plan.level
                · obtain ⟨next, advanced, nextValue⟩ := spec_imp_exists
                    (Usize.add_spec (x := position) (y := 1#usize)
                      (by have := routes.property; scalar_tac))
                  have nextVal : next.val = position.val + 1 := by simpa using nextValue
                  rw [if_pos sameOwner, advanced, bind_tc_ok]
                  simp only [spec_ok]
                  exact ⟨⟨afterValid, by omega, by omega⟩, by omega⟩
                · rw [if_neg sameOwner]
                  simp only [spec_ok]
                  refine ⟨afterValid, by omega, ?_⟩
                  intro formed
                  obtain ⟨stored, retained, owner⟩ := formed routes.val[position.val] (List.getElem_mem inside)
                  have same : stored = route := by simpa [routeLookup] using retained.symm
                  subst stored
                  exact False.elim (sameOwner owner)
      · have ended : position >= alloc.vec.Vec.len routes := by simpa using Nat.le_of_not_gt inside
        rw [if_pos ended]
        simp only [spec_ok]
        exact ⟨currentValid, by omega, by simp⟩
    · exact ⟨valid, by simp, by simp⟩
  obtain ⟨⟨result, after⟩, returned, checked⟩ := spec_imp_exists specification
  exact ⟨result, after, returned, checked⟩

private theorem call_valid_parts (raw : Source) (plan : Plan) (selected : Menu)
    (routes : alloc.vec.Vec Usize) (kind : plan.kind = .Call selected routes)
    (formed : (Maps.plan plan).Valid (Maps.source raw)) :
    ∃ level, raw.levels.val[plan.level.val]? = some level ∧
      (Maps.menu selected).Valid (Maps.level level) ∧
      routes.val.length = level.emissions.val.length ∧
      ∀ routeId ∈ routes.val, ∃ route,
        raw.routes.val[routeId.val]? = some route ∧ route.owner_call = plan.level := by
  simp only [Maps.plan, kind, Maps.planKind, SharedSource.Plan.Valid] at formed
  obtain ⟨mappedLevel, levelLookup, menuValid, count, routesValid⟩ := formed
  obtain ⟨level, retained, mapped⟩ : ∃ level,
      raw.levels.val[plan.level.val]? = some level ∧ Maps.level level = mappedLevel := by
    simpa [Maps.source] using levelLookup
  subst mappedLevel
  refine ⟨level, retained, menuValid, by simpa [Maps.level] using count, ?_⟩
  intro routeId member
  obtain ⟨mappedRoute, routeLookup, owner⟩ := routesValid routeId.val (List.mem_map.mpr ⟨routeId, member, rfl⟩)
  obtain ⟨route, retained, mapped⟩ : ∃ route,
      raw.routes.val[routeId.val]? = some route ∧ Maps.route route = mappedRoute := by
    simpa [Maps.source] using routeLookup
  subst mappedRoute
  exact ⟨route, retained, UScalar.eq_of_val_eq (by simpa [Maps.route] using owner)⟩

private theorem assoc_parts_complete (level : Level) (before : Meter) (valid : Cost.Valid before)
    (formed : SharedSource.Menu.Valid (Maps.level level) .headAssoc) :
    ∃ result after, dependent_occurrence_shared.assoc_parts level before = ok (result, after) ∧
      ((∃ parts, result = .Ok parts) ∨ result = .Err .Resource ∧ after.remaining.val = 0) := by
  obtain ⟨first, second, third, inner, outer, inside⟩ := Navigation.assoc_raw_shape level formed
  obtain ⟨result, middle, charged, middleValid, _, _, _, refused, _⟩ := tick_refined before .Table valid
  cases result with
  | Err error =>
      refine ⟨.Err error, middle, ?_, Or.inr ⟨congrArg core.result.Result.Err (refused error rfl).1,
        (refused error rfl).2⟩⟩
      simp [dependent_occurrence_shared.assoc_parts, charged, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  | Ok value =>
      cases value
      obtain ⟨result, after, secondTick, _, _, _, _, refused, _⟩ := tick_refined middle .Table middleValid
      cases result with
      | Err error =>
          refine ⟨.Err error, after, ?_, Or.inr ⟨congrArg core.result.Result.Err (refused error rfl).1,
            (refused error rfl).2⟩⟩
          simp [dependent_occurrence_shared.assoc_parts, charged, secondTick, alloc.vec.Vec.deref,
            core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq, outer,
            core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
      | Ok value =>
          cases value
          refine ⟨.Ok (first, second, third), after, ?_, Or.inl ⟨_, rfl⟩⟩
          simp [dependent_occurrence_shared.assoc_parts, charged, secondTick, alloc.vec.Vec.deref,
            core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq, outer, inside,
            core.result.Result.Insts.CoreOpsTry.branch]

private def plan_route_tail (raw : Source) (planId : Usize) (routes : alloc.vec.Vec Usize) (before : Meter) :
    Result ((core.result.Result Unit OccSharedAdmitError) × Meter) := do
  let (result, after) ← dependent_occurrence_shared.validate_plan_routes raw planId routes before
  let control ← core.result.Result.Insts.CoreOpsTry.branch result
  match control with
  | .Continue _ => ok (.Ok (), after)
  | .Break residual =>
    let refused ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Unit (core.convert.FromSame OccSharedAdmitError) residual
    ok (refused, after)

private theorem plan_route_tail_bounded (raw : Source) (planId : Usize) (plan : Plan)
    (located : raw.plans.val[planId.val]? = some plan) (routes : alloc.vec.Vec Usize)
    (before : Meter) (valid : Cost.Valid before) :
    ∃ result after, plan_route_tail raw planId routes before = ok (result, after) ∧ Cost.Valid after ∧
      after.work.spent.val ≤ before.work.spent.val + routes.val.length ∧
      ((∀ routeId ∈ routes.val, ∃ route,
          raw.routes.val[routeId.val]? = some route ∧ route.owner_call = plan.level) →
        result = .Ok () ∨ result = .Err .Resource ∧ after.remaining.val = 0) := by
  obtain ⟨result, after, checked, afterValid, work, complete⟩ :=
    validate_plan_routes_bounded raw planId plan located routes before valid
  refine ⟨result, after, ?_, afterValid, work, complete⟩
  cases result with
  | Err error =>
      simp [plan_route_tail, checked, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  | Ok value =>
      cases value
      simp [plan_route_tail, checked, core.result.Result.Insts.CoreOpsTry.branch]

private def plan_menu (raw : Source) (planId : Usize) (level : Level) (selected : Menu)
    (routes : alloc.vec.Vec Usize) (before : Meter) :
    Result ((core.result.Result Unit OccSharedAdmitError) × Meter) := do
  match selected with
  | .Original => plan_route_tail raw planId routes before
  | .HeadAssoc =>
    let (parts, middle) ← dependent_occurrence_shared.assoc_parts level before
    match parts with
    | .Ok _ => plan_route_tail raw planId routes middle
    | .Err error =>
      match error with
      | .Scope => ok (.Err (.Plan planId), middle)
      | .Path => ok (.Err (.Plan planId), middle)
      | .Capacity => ok (.Err (.Plan planId), middle)
      | .Overflow => ok (.Err (.Plan planId), middle)
      | .Resource => ok (.Err .Resource, middle)
      | .Restriction => ok (.Err (.Plan planId), middle)
      | .Invariant => ok (.Err (.Plan planId), middle)
  | .SwapCapturedPair =>
    match level.nodes.val[level.base.val]? with
    | none => ok (.Err (.Plan planId), before)
    | some node =>
      match node with
      | .Empty => ok (.Err (.Plan planId), before)
      | .Emit _ _ => ok (.Err (.Plan planId), before)
      | .Choice _ _ => ok (.Err (.Plan planId), before)
      | .Gate _ _ => ok (.Err (.Plan planId), before)
      | .Captured entries =>
        if alloc.vec.Vec.len entries = 2#usize then plan_route_tail raw planId routes before
        else ok (.Err (.Plan planId), before)

private theorem plan_menu_bounded (raw : Source) (planId : Usize) (plan : Plan)
    (located : raw.plans.val[planId.val]? = some plan) (level : Level) (selected : Menu)
    (routes : alloc.vec.Vec Usize) (before : Meter) (valid : Cost.Valid before) :
    ∃ result after, plan_menu raw planId level selected routes before = ok (result, after) ∧ Cost.Valid after ∧
      after.work.spent.val ≤ before.work.spent.val + 2 + routes.val.length ∧
      ((Maps.menu selected).Valid (Maps.level level) ∧
          (∀ routeId ∈ routes.val, ∃ route,
            raw.routes.val[routeId.val]? = some route ∧ route.owner_call = plan.level) →
        result = .Ok () ∨ result = .Err .Resource ∧ after.remaining.val = 0) := by
  cases selected with
  | Original =>
      obtain ⟨result, after, checked, afterValid, work, complete⟩ :=
        plan_route_tail_bounded raw planId plan located routes before valid
      exact ⟨result, after, checked, afterValid, by omega, fun formed => complete formed.2⟩
  | HeadAssoc =>
      obtain ⟨parts, middle, partsRun, middleValid, _, _, middleWork⟩ :=
        Navigation.assoc_parts_accounted level before valid
      cases parts with
      | Err error =>
          refine ⟨.Err (refusal_error (.Plan planId) error), middle, ?_, middleValid, by omega, ?_⟩
          · cases error <;> simp [plan_menu, partsRun, refusal_error]
          · intro formed
            obtain ⟨classified, after, actual, meaning⟩ := assoc_parts_complete level before valid formed.1
            have same := Result.ok.inj (partsRun.symm.trans actual)
            cases same
            rcases meaning with ⟨parts, impossible⟩ | ⟨resource, exhausted⟩
            · cases impossible
            · have same : error = .Resource := core.result.Result.Err.inj resource
              subst error
              exact Or.inr ⟨rfl, exhausted⟩
      | Ok parts =>
          obtain ⟨result, after, checked, afterValid, work, complete⟩ :=
            plan_route_tail_bounded raw planId plan located routes middle middleValid
          exact ⟨result, after, by simpa [plan_menu, partsRun] using checked,
            afterValid, by omega, fun formed => complete formed.2⟩
  | SwapCapturedPair =>
      cases nodeLookup : level.nodes.val[level.base.val]? with
      | none =>
          refine ⟨.Err (.Plan planId), before, by simp [plan_menu, nodeLookup], valid, by omega, ?_⟩
          intro formed
          obtain ⟨entries, retained, _⟩ := Navigation.swap_raw_shape level formed.1
          simp [nodeLookup] at retained
      | some node =>
          cases node with
          | Empty | Emit _ _ | Choice _ _ | Gate _ _ =>
              refine ⟨.Err (.Plan planId), before, by simp [plan_menu, nodeLookup], valid, by omega, ?_⟩
              intro formed
              obtain ⟨entries, retained, _⟩ := Navigation.swap_raw_shape level formed.1
              simp [nodeLookup] at retained
          | Captured entries =>
              by_cases pair : entries.val.length = 2
              · obtain ⟨result, after, checked, afterValid, work, complete⟩ :=
                  plan_route_tail_bounded raw planId plan located routes before valid
                have pairRaw : alloc.vec.Vec.len entries = 2#usize := UScalar.eq_of_val_eq (by simpa using pair)
                exact ⟨result, after, by simpa only [plan_menu, nodeLookup, if_pos pairRaw] using checked,
                  afterValid, by omega, fun formed => complete formed.2⟩
              · refine ⟨.Err (.Plan planId), before, by simp [plan_menu, nodeLookup, pair], valid, by omega, ?_⟩
                intro formed
                obtain ⟨stored, retained, count⟩ := Navigation.swap_raw_shape level formed.1
                have same : stored = entries := by simpa [nodeLookup] using retained.symm
                subst stored
                exact False.elim (pair count)

theorem validate_plan_bounded (raw : Source) (planId : Usize) (plan : Plan)
    (located : raw.plans.val[planId.val]? = some plan) (before : Meter) (valid : Cost.Valid before) :
    ∃ result after, dependent_occurrence_shared.validate_plan raw planId before = ok (result, after) ∧
      Cost.Valid after ∧ after.work.spent.val ≤ before.work.spent.val + 2 + (Maps.plan plan).cells ∧
      ((Maps.plan plan).Valid (Maps.source raw) →
        result = .Ok () ∨ result = .Err .Resource ∧ after.remaining.val = 0) := by
  have positive : 1 ≤ (Maps.plan plan).cells := by
    cases kind : plan.kind <;> simp [Maps.plan, kind, Maps.planKind, SharedSource.Plan.cells]
  obtain ⟨result, first, charged, firstValid, _, _, firstWork, refused⟩ :=
    admission_tick_refined before valid
  cases result with
  | Err error =>
      refine ⟨.Err error, first, ?_, firstValid, by omega, fun _ =>
        Or.inr ⟨congrArg core.result.Result.Err (refused error rfl).1, (refused error rfl).2⟩⟩
      simp [dependent_occurrence_shared.validate_plan, charged, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  | Ok value =>
      cases value
      obtain ⟨planBound, planValue⟩ := List.getElem?_eq_some_iff.mp located
      obtain ⟨selectedPlan, fetched, selectedValue⟩ := spec_imp_exists
        (alloc.vec.Vec.index_usize_spec raw.plans planId planBound)
      subst selectedPlan
      rw [planValue] at fetched
      cases kind : plan.kind with
      | Done =>
          by_cases same : plan.level.val = raw.levels.val.length
          · refine ⟨.Ok (), first, ?_, firstValid, by omega, fun _ => Or.inl rfl⟩
            simp [dependent_occurrence_shared.validate_plan, charged, alloc.vec.Vec.index_slice_index,
              fetched, kind, same, core.result.Result.Insts.CoreOpsTry.branch]
          · refine ⟨.Err (.Plan planId), first, ?_, firstValid, by omega, ?_⟩
            · simp [dependent_occurrence_shared.validate_plan, charged, alloc.vec.Vec.index_slice_index,
                fetched, kind, same, core.result.Result.Insts.CoreOpsTry.branch]
            · intro formed
              exact False.elim (same (by
                simpa [Maps.plan, kind, Maps.planKind, SharedSource.Plan.Valid, Maps.source] using formed))
      | Call selected routes =>
          cases levelLookup : raw.levels.val[plan.level.val]? with
          | none =>
              refine ⟨.Err (.Plan planId), first, ?_, firstValid, by omega, ?_⟩
              · simp [dependent_occurrence_shared.validate_plan, charged, alloc.vec.Vec.index_slice_index,
                  fetched, kind, alloc.vec.Vec.deref, core.slice.Slice.get, core.slice.index.Usize.get,
                  Slice.getElem?_Usize_eq, levelLookup, core.result.Result.Insts.CoreOpsTry.branch]
              · intro formed
                obtain ⟨level, retained, _⟩ := call_valid_parts raw plan selected routes kind formed
                simp [levelLookup] at retained
          | some level =>
              by_cases count : routes.val.length = level.emissions.val.length
              · obtain ⟨result, after, checked, afterValid, menuWork, complete⟩ :=
                  plan_menu_bounded raw planId plan located level selected routes first firstValid
                refine ⟨result, after, ?_, afterValid, ?_, ?_⟩
                · simp [dependent_occurrence_shared.validate_plan, charged, bind_tc_ok,
                    core.result.Result.Insts.CoreOpsTry.branch, alloc.vec.Vec.index_slice_index,
                    fetched, kind, alloc.vec.Vec.deref, core.slice.Slice.get, core.slice.index.Usize.get,
                    Slice.getElem?_Usize_eq, levelLookup, count]
                  convert checked using 1
                  cases selected <;> rfl
                · simp only [Maps.plan, kind, Maps.planKind, SharedSource.Plan.cells, List.length_map]
                  omega
                · intro formed
                  obtain ⟨stored, retained, menuValid, _, refs⟩ := call_valid_parts raw plan selected routes kind formed
                  have same : stored = level := by simpa [levelLookup] using retained.symm
                  subst stored
                  exact complete ⟨menuValid, refs⟩
              · refine ⟨.Err (.Plan planId), first, ?_, firstValid, by omega, ?_⟩
                · simp [dependent_occurrence_shared.validate_plan, charged, alloc.vec.Vec.index_slice_index,
                    fetched, kind, alloc.vec.Vec.deref, core.slice.Slice.get, core.slice.index.Usize.get,
                    Slice.getElem?_Usize_eq, levelLookup, count, core.result.Result.Insts.CoreOpsTry.branch]
                · intro formed
                  obtain ⟨stored, retained, _, arity, _⟩ := call_valid_parts raw plan selected routes kind formed
                  have same : stored = level := by simpa [levelLookup] using retained.symm
                  subst stored
                  exact False.elim (count arity)

private theorem source_plan_cell_le (raw : Source) (plan : Plan) (member : plan ∈ raw.plans.val) :
    (Maps.plan plan).cells ≤ (Maps.source raw).cells := by
  have := member_weight_le_sum (fun plan => (Maps.plan plan).cells) member
  simp only [Maps.source, SharedSource.Source.cells, List.map_map, Function.comp_def]
  omega

private theorem source_plans_length_le (raw : Source) : raw.plans.val.length ≤ (Maps.source raw).cells := by
  have := length_le_weight_sum (fun plan => (Maps.plan plan).cells)
    (by intro plan; cases kind : plan.kind <;> simp [Maps.plan, kind, Maps.planKind, SharedSource.Plan.cells])
    raw.plans.val
  simp only [Maps.source, SharedSource.Source.cells, List.map_map, Function.comp_def]
  omega

theorem validate_plans_bounded (raw : Source) (before : Meter) (valid : Cost.Valid before) :
    ∃ result after, dependent_occurrence_shared.validate_plans raw before = ok (result, after) ∧
      Cost.Valid after ∧ after.work.spent.val ≤ before.work.spent.val +
        (Maps.source raw).cells * (2 + (Maps.source raw).cells) ∧
      ((∀ plan ∈ (Maps.source raw).plans, plan.Valid (Maps.source raw)) →
        result = .Ok () ∨ result = .Err .Resource ∧ after.remaining.val = 0) := by
  obtain ⟨result, after, executed, afterValid, work, complete⟩ :=
    validate_table_bounded (alloc.vec.Vec.len raw.plans)
      (fun index current => dependent_occurrence_shared.validate_plan raw index current)
      (fun index => ∀ plan, raw.plans.val[index.val]? = some plan → (Maps.plan plan).Valid (Maps.source raw))
      (2 + (Maps.source raw).cells)
      (by
        intro index current inside currentValid
        have located : raw.plans.val[index.val]? = some raw.plans.val[index.val] := by simp
        obtain ⟨result, after, executed, afterValid, work, complete⟩ :=
          validate_plan_bounded raw index raw.plans.val[index.val] located current currentValid
        have cellBound := source_plan_cell_le raw raw.plans.val[index.val] (List.getElem_mem inside)
        refine ⟨result, after, executed, afterValid, by omega, ?_⟩
        intro formed
        exact complete (formed _ located)) before valid
  refine ⟨result, after, ?_, afterValid, ?_, ?_⟩
  · convert executed using 1
    rfl
  · exact le_trans work (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (source_plans_length_le raw)) _)
  · intro formed
    apply complete
    intro index _ plan located
    exact formed _ (List.mem_map.mpr ⟨plan, List.mem_of_getElem? located, rfl⟩)

theorem validate_case_bounded (raw : Source) (routeId : Usize) (route : Route)
    (routeLookup : raw.routes.val[routeId.val]? = some route)
    (ownerBound : route.owner_call.val < raw.levels.val.length) (prior : Usize)
    (cases : alloc.vec.Vec SiteCase) (index : Usize) (arm : SiteCase)
    (armLookup : cases.val[index.val]? = some arm)
    (levels : ∀ index level, raw.levels.val[index]? = some level →
      (Maps.level level).Valid ((Maps.source raw).contextAt index))
    (before : Meter) (valid : Cost.Valid before) :
    ∃ result after, dependent_occurrence_shared.validate_case raw routeId prior cases index before = ok (result, after) ∧
      Cost.Valid after ∧ after.work.spent.val ≤ before.work.spent.val + 7 + 4 * (Maps.source raw).cells +
        index.val * (arm.key.word.val.length + 1) := by
  let post (after : Meter) := Cost.Valid after ∧
    after.work.spent.val ≤ before.work.spent.val + 7 + 4 * (Maps.source raw).cells +
      index.val * (arm.key.word.val.length + 1)
  change ∃ result after, _ = ok (result, after) ∧ post after
  have finish (result : core.result.Result Unit OccSharedAdmitError) (after : Meter)
      (afterValid : Cost.Valid after)
      (work : after.work.spent.val ≤ before.work.spent.val + 7 + 4 * (Maps.source raw).cells +
        index.val * (arm.key.word.val.length + 1))
      (returned : dependent_occurrence_shared.validate_case raw routeId prior cases index before = ok (result, after)) :
      ∃ result after, dependent_occurrence_shared.validate_case raw routeId prior cases index before = ok (result, after) ∧
        post after := ⟨result, after, returned, afterValid, work⟩
  obtain ⟨armBound, armValue⟩ := List.getElem?_eq_some_iff.mp armLookup
  obtain ⟨selectedArm, fetchedArm, selectedArmValue⟩ := spec_imp_exists
    (alloc.vec.Vec.index_usize_spec cases index armBound)
  subst selectedArm
  rw [armValue] at fetchedArm
  obtain ⟨routeBound, routeValue⟩ := List.getElem?_eq_some_iff.mp routeLookup
  obtain ⟨selectedRoute, fetchedRoute, selectedRouteValue⟩ := spec_imp_exists
    (alloc.vec.Vec.index_usize_spec raw.routes routeId routeBound)
  subst selectedRoute
  rw [routeValue] at fetchedRoute
  obtain ⟨nextLevel, advanced, _⟩ := spec_imp_exists
    (Usize.add_spec (x := route.owner_call) (y := 1#usize) (by have := raw.levels.property; scalar_tac))
  obtain ⟨tickResult, first, charged, firstValid, _, _, firstWork, _⟩ := admission_tick_refined before valid
  cases tickResult with
  | Err error =>
      apply finish (.Err error) first firstValid (by omega)
      simp [dependent_occurrence_shared.validate_case, charged, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  | Ok value =>
      cases value
      obtain ⟨targetAnswer, targetTest, _⟩ := target_at_observes raw arm.next nextLevel
      cases targetAnswer with
      | false =>
          apply finish (.Err (.CaseKey routeId index)) first firstValid (by omega)
          simp [dependent_occurrence_shared.validate_case, charged, alloc.vec.Vec.index_slice_index,
            fetchedArm, fetchedRoute, advanced, targetTest, core.result.Result.Insts.CoreOpsTry.branch]
      | true =>
          cases planLookup : raw.plans.val[arm.key.plan.val]? with
          | none =>
              apply finish (.Err (.CaseKey routeId index)) first firstValid (by omega)
              simp [dependent_occurrence_shared.validate_case, charged, alloc.vec.Vec.index_slice_index,
                fetchedArm, fetchedRoute, advanced, targetTest, alloc.vec.Vec.deref, core.slice.Slice.get,
                core.slice.index.Usize.get, Slice.getElem?_Usize_eq, planLookup,
                core.result.Result.Insts.CoreOpsTry.branch]
          | some plan =>
              by_cases same : plan.level.val = prior.val
              · have sameRaw : plan.level = prior := UScalar.eq_of_val_eq same
                cases kind : plan.kind with
                | Done =>
                    apply finish (.Err (.CaseKey routeId index)) first firstValid (by omega)
                    simp [dependent_occurrence_shared.validate_case, charged, alloc.vec.Vec.index_slice_index,
                      fetchedArm, fetchedRoute, advanced, targetTest, alloc.vec.Vec.deref, core.slice.Slice.get,
                      core.slice.index.Usize.get, Slice.getElem?_Usize_eq, planLookup, kind,
                      core.result.Result.Insts.CoreOpsTry.branch]
                | Call selected routes =>
                    cases levelLookup : raw.levels.val[plan.level.val]? with
                    | none =>
                        apply finish (.Err (.CaseKey routeId index)) first firstValid (by omega)
                        simp [dependent_occurrence_shared.validate_case, charged, alloc.vec.Vec.index_slice_index,
                          fetchedArm, fetchedRoute, advanced, targetTest, alloc.vec.Vec.deref, core.slice.Slice.get,
                          core.slice.index.Usize.get, Slice.getElem?_Usize_eq, planLookup, kind, levelLookup,
                          core.result.Result.Insts.CoreOpsTry.branch]
                    | some level =>
                        have nodeBound := Nat.le_trans (level_cell_bounds level).1
                          (source_level_cell_le raw level (List.mem_of_getElem? levelLookup))
                        obtain ⟨walkResult, middle, walked, middleValid, walkWork⟩ :=
                          Navigation.walk_site_bounded level selected (.Word arm.key.word) 0#usize first firstValid
                            (levels _ _ levelLookup)
                        have middleWork : middle.work.spent.val ≤ before.work.spent.val + 7 +
                            4 * (Maps.source raw).cells := by omega
                        cases walkResult with
                        | Err error =>
                            apply finish (.Err (refusal_error (.CaseKey routeId index) error)) middle middleValid (by omega)
                            cases error <;>
                              simp [dependent_occurrence_shared.validate_case, charged, alloc.vec.Vec.index_slice_index,
                                fetchedArm, fetchedRoute, advanced, targetTest, alloc.vec.Vec.deref, core.slice.Slice.get,
                                core.slice.index.Usize.get, Slice.getElem?_Usize_eq, planLookup, if_pos sameRaw, kind, levelLookup,
                                walked, refusal_error, core.result.Result.Insts.CoreOpsTry.branch]
                        | Ok parsed =>
                            by_cases finished : parsed.end.val = arm.key.word.val.length
                            · have finishedRaw : parsed.end = alloc.vec.Vec.len arm.key.word := UScalar.eq_of_val_eq finished
                              obtain ⟨result, after, previousRun, afterValid, _, _, _, previousWork⟩ :=
                                validate_previous_keys_accounted routeId cases index (by omega) arm.key middle middleValid
                              apply finish result after afterValid (by omega)
                              simp [dependent_occurrence_shared.validate_case, charged, alloc.vec.Vec.index_slice_index,
                                fetchedArm, fetchedRoute, advanced, targetTest, alloc.vec.Vec.deref, core.slice.Slice.get,
                                core.slice.index.Usize.get, Slice.getElem?_Usize_eq, planLookup, if_pos sameRaw, kind, levelLookup,
                                walked, if_pos finishedRaw, previousRun, core.result.Result.Insts.CoreOpsTry.branch]
                            · have unfinished : parsed.end ≠ alloc.vec.Vec.len arm.key.word := by
                                intro equal
                                exact finished (congrArg UScalar.val equal)
                              apply finish (.Err (.CaseKey routeId index)) middle middleValid (by omega)
                              simp [dependent_occurrence_shared.validate_case, charged, alloc.vec.Vec.index_slice_index,
                                fetchedArm, fetchedRoute, advanced, targetTest, alloc.vec.Vec.deref, core.slice.Slice.get,
                                core.slice.index.Usize.get, Slice.getElem?_Usize_eq, planLookup, if_pos sameRaw, kind, levelLookup,
                                walked, unfinished, core.result.Result.Insts.CoreOpsTry.branch]
              · have notSame : plan.level ≠ prior := by
                  intro equal
                  exact same (congrArg UScalar.val equal)
                apply finish (.Err (.CaseKey routeId index)) first firstValid (by omega)
                simp [dependent_occurrence_shared.validate_case, charged, alloc.vec.Vec.index_slice_index,
                  fetchedArm, fetchedRoute, advanced, targetTest, alloc.vec.Vec.deref, core.slice.Slice.get,
                  core.slice.index.Usize.get, Slice.getElem?_Usize_eq, planLookup, notSame,
                  core.result.Result.Insts.CoreOpsTry.branch]

private theorem source_route_cell_le (raw : Source) (route : Route) (member : route ∈ raw.routes.val) :
    (Maps.route route).cells ≤ (Maps.source raw).cells := by
  have := member_weight_le_sum (fun route => (Maps.route route).cells) member
  simp only [Maps.source, SharedSource.Source.cells, List.map_map, Function.comp_def]
  omega

private theorem select_cell_bounds (route : Route) (prior : Usize) (cases : alloc.vec.Vec SiteCase)
    (fallback : Usize) (kind : route.kind = .Select prior cases fallback) :
    cases.val.length ≤ (Maps.route route).cells ∧
      ∀ arm ∈ cases.val, arm.key.word.val.length + 1 ≤ (Maps.route route).cells := by
  have mass : (Maps.route route).cells = 1 + (cases.val.map fun arm => 1 + arm.key.word.val.length).sum := by
    simp [Maps.route, kind, Maps.routeKind, SharedSource.Route.cells, List.map_map,
      Function.comp_def, Maps.siteCase, Maps.siteKey]
  rw [mass]
  have := length_le_weight_sum (fun arm : SiteCase => 1 + arm.key.word.val.length)
    (by intro arm; omega) cases.val
  refine ⟨by omega, ?_⟩
  intro arm member
  have := member_weight_le_sum (fun arm : SiteCase => 1 + arm.key.word.val.length) member
  omega

theorem validate_cases_bounded (raw : Source) (routeId : Usize) (route : Route)
    (routeLookup : raw.routes.val[routeId.val]? = some route)
    (ownerBound : route.owner_call.val < raw.levels.val.length) (prior : Usize)
    (cases : alloc.vec.Vec SiteCase) (fallback : Usize) (kind : route.kind = .Select prior cases fallback)
    (levels : ∀ index level, raw.levels.val[index]? = some level →
      (Maps.level level).Valid ((Maps.source raw).contextAt index))
    (before : Meter) (valid : Cost.Valid before) :
    ∃ result after, dependent_occurrence_shared.validate_cases raw routeId prior cases before = ok (result, after) ∧
      Cost.Valid after ∧ after.work.spent.val ≤ before.work.spent.val + (Maps.source raw).cells *
        (7 + 4 * (Maps.source raw).cells + (Maps.source raw).cells * ((Maps.source raw).cells + 1)) := by
  have routeBound := source_route_cell_le raw route (List.mem_of_getElem? routeLookup)
  have stored := select_cell_bounds route prior cases fallback kind
  have countBound : cases.val.length ≤ (Maps.source raw).cells := by omega
  obtain ⟨result, after, executed, afterValid, work, _⟩ :=
    validate_table_bounded (alloc.vec.Vec.len cases)
      (fun index current => dependent_occurrence_shared.validate_case raw routeId prior cases index current)
      (fun _ => False)
      (7 + 4 * (Maps.source raw).cells + (Maps.source raw).cells * ((Maps.source raw).cells + 1))
      (by
        intro index current inside currentValid
        have insideNat : index.val < cases.val.length := by simpa using inside
        have located : cases.val[index.val]? = some cases.val[index.val] := by simp
        obtain ⟨result, after, executed, afterValid, work⟩ :=
          validate_case_bounded raw routeId route routeLookup ownerBound prior cases index
            cases.val[index.val] located levels current currentValid
        have wordBound := stored.2 cases.val[index.val] (List.getElem_mem insideNat)
        have indexBound : index.val ≤ (Maps.source raw).cells := by omega
        have wordBound' : cases.val[index.val].key.word.val.length + 1 ≤ (Maps.source raw).cells + 1 := by omega
        have productBound := Nat.mul_le_mul indexBound wordBound'
        exact ⟨result, after, executed, afterValid, by omega, fun impossible => False.elim impossible⟩) before valid
  refine ⟨result, after, ?_, afterValid, ?_⟩
  · convert executed using 1
    rfl
  · exact le_trans work (Nat.add_le_add_left (Nat.mul_le_mul_right _ countBound) _)

theorem validate_route_bounded (raw : Source) (routeId : Usize) (route : Route)
    (located : raw.routes.val[routeId.val]? = some route)
    (levels : ∀ index level, raw.levels.val[index]? = some level →
      (Maps.level level).Valid ((Maps.source raw).contextAt index))
    (before : Meter) (valid : Cost.Valid before) :
    ∃ result after, dependent_occurrence_shared.validate_route raw routeId before = ok (result, after) ∧
      Cost.Valid after ∧ after.work.spent.val ≤ before.work.spent.val + 1 + (Maps.source raw).cells *
        (7 + 4 * (Maps.source raw).cells + (Maps.source raw).cells * ((Maps.source raw).cells + 1)) := by
  let post (after : Meter) := Cost.Valid after ∧
    after.work.spent.val ≤ before.work.spent.val + 1 + (Maps.source raw).cells *
      (7 + 4 * (Maps.source raw).cells + (Maps.source raw).cells * ((Maps.source raw).cells + 1))
  change ∃ result after, _ = ok (result, after) ∧ post after
  have finish (result : core.result.Result Unit OccSharedAdmitError) (after : Meter)
      (afterValid : Cost.Valid after)
      (work : after.work.spent.val ≤ before.work.spent.val + 1 + (Maps.source raw).cells *
        (7 + 4 * (Maps.source raw).cells + (Maps.source raw).cells * ((Maps.source raw).cells + 1)))
      (returned : dependent_occurrence_shared.validate_route raw routeId before = ok (result, after)) :
      ∃ result after, dependent_occurrence_shared.validate_route raw routeId before = ok (result, after) ∧
        post after := ⟨result, after, returned, afterValid, work⟩
  obtain ⟨tickResult, first, charged, firstValid, _, _, firstWork, _⟩ := admission_tick_refined before valid
  cases tickResult with
  | Err error =>
      apply finish (.Err error) first firstValid (by omega)
      simp [dependent_occurrence_shared.validate_route, charged, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  | Ok value =>
      cases value
      obtain ⟨routeBound, routeValue⟩ := List.getElem?_eq_some_iff.mp located
      obtain ⟨selectedRoute, fetched, selectedValue⟩ := spec_imp_exists
        (alloc.vec.Vec.index_usize_spec raw.routes routeId routeBound)
      subst selectedRoute
      rw [routeValue] at fetched
      by_cases ownerBound : route.owner_call.val < raw.levels.val.length
      · obtain ⟨nextLevel, advanced, _⟩ := spec_imp_exists
          (Usize.add_spec (x := route.owner_call) (y := 1#usize) (by have := raw.levels.property; scalar_tac))
        cases kind : route.kind with
        | Closed target =>
            obtain ⟨answer, tested, _⟩ := target_at_observes raw target nextLevel
            cases answer with
            | false =>
                apply finish (.Err (.Route routeId)) first firstValid (by omega)
                simp [dependent_occurrence_shared.validate_route, charged, alloc.vec.Vec.index_slice_index,
                  fetched, advanced, kind, tested, core.result.Result.Insts.CoreOpsTry.branch]
            | true =>
                apply finish (.Ok ()) first firstValid (by omega)
                simp [dependent_occurrence_shared.validate_route, charged, alloc.vec.Vec.index_slice_index,
                  fetched, Nat.not_le.mpr ownerBound, advanced, kind, tested, core.result.Result.Insts.CoreOpsTry.branch]
        | Select prior cases fallback =>
            by_cases future : route.owner_call.val < prior.val
            · apply finish (.Err (.Route routeId)) first firstValid (by omega)
              simp [dependent_occurrence_shared.validate_route, charged, alloc.vec.Vec.index_slice_index,
                fetched, Nat.not_le.mpr ownerBound, advanced, kind, future, core.result.Result.Insts.CoreOpsTry.branch]
            · have priorTest : prior.val ≤ route.owner_call.val := by omega
              obtain ⟨answer, tested, _⟩ := target_at_observes raw fallback nextLevel
              cases answer with
              | false =>
                  apply finish (.Err (.Route routeId)) first firstValid (by omega)
                  simp [dependent_occurrence_shared.validate_route, charged, alloc.vec.Vec.index_slice_index,
                    fetched, advanced, kind, tested, core.result.Result.Insts.CoreOpsTry.branch]
              | true =>
                  obtain ⟨result, after, checked, afterValid, casesWork⟩ :=
                    validate_cases_bounded raw routeId route located ownerBound prior cases fallback kind levels first firstValid
                  apply finish result after afterValid (by omega)
                  cases result with
                  | Err error =>
                      simp [dependent_occurrence_shared.validate_route, charged, alloc.vec.Vec.index_slice_index,
                        fetched, Nat.not_le.mpr ownerBound, advanced, kind, Nat.not_lt.mpr priorTest, tested, checked,
                        core.result.Result.Insts.CoreOpsTry.branch,
                        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
                  | Ok value =>
                      cases value
                      simp [dependent_occurrence_shared.validate_route, charged, alloc.vec.Vec.index_slice_index,
                        fetched, Nat.not_le.mpr ownerBound, advanced, kind, Nat.not_lt.mpr priorTest, tested, checked,
                        core.result.Result.Insts.CoreOpsTry.branch]
      · have bad : raw.levels.val.length ≤ route.owner_call.val := Nat.le_of_not_gt ownerBound
        apply finish (.Err (.Route routeId)) first firstValid (by omega)
        simp [dependent_occurrence_shared.validate_route, charged, alloc.vec.Vec.index_slice_index,
          fetched, bad, core.result.Result.Insts.CoreOpsTry.branch]

private theorem source_routes_length_le (raw : Source) : raw.routes.val.length ≤ (Maps.source raw).cells := by
  have := length_le_weight_sum (fun route => (Maps.route route).cells)
    (by intro route; cases kind : route.kind <;> simp [Maps.route, kind, Maps.routeKind, SharedSource.Route.cells])
    raw.routes.val
  simp only [Maps.source, SharedSource.Source.cells, List.map_map, Function.comp_def]
  omega

theorem validate_routes_bounded (raw : Source)
    (levels : ∀ index level, raw.levels.val[index]? = some level →
      (Maps.level level).Valid ((Maps.source raw).contextAt index))
    (before : Meter) (valid : Cost.Valid before) :
    ∃ result after, dependent_occurrence_shared.validate_routes raw before = ok (result, after) ∧
      Cost.Valid after ∧ after.work.spent.val ≤ before.work.spent.val + (Maps.source raw).cells *
        (1 + (Maps.source raw).cells *
          (7 + 4 * (Maps.source raw).cells + (Maps.source raw).cells * ((Maps.source raw).cells + 1))) := by
  obtain ⟨result, after, executed, afterValid, work, _⟩ :=
    validate_table_bounded (alloc.vec.Vec.len raw.routes)
      (fun index current => dependent_occurrence_shared.validate_route raw index current)
      (fun _ => False)
      (1 + (Maps.source raw).cells *
        (7 + 4 * (Maps.source raw).cells + (Maps.source raw).cells * ((Maps.source raw).cells + 1)))
      (by
        intro index current inside currentValid
        have located : raw.routes.val[index.val]? = some raw.routes.val[index.val] := by simp
        obtain ⟨result, after, executed, afterValid, work⟩ :=
          validate_route_bounded raw index raw.routes.val[index.val] located levels current currentValid
        exact ⟨result, after, executed, afterValid, by omega, fun impossible => False.elim impossible⟩) before valid
  refine ⟨result, after, ?_, afterValid, ?_⟩
  · convert executed using 1
    rfl
  · exact le_trans work (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (source_routes_length_le raw)) _)

private theorem root_checks_bounded (raw : Source) (before : Meter) (valid : Cost.Valid before) :
    ∃ result after, root_checks raw before = ok (result, after) ∧
      Cost.Valid after ∧ after.work.spent.val ≤ before.work.spent.val + 2 := by
  have finish (result : core.result.Result Unit OccSharedAdmitError) (after : Meter)
      (afterValid : Cost.Valid after) (work : after.work.spent.val ≤ before.work.spent.val + 2)
      (returned : root_checks raw before = ok (result, after)) :
      ∃ result after, root_checks raw before = ok (result, after) ∧ Cost.Valid after ∧
        after.work.spent.val ≤ before.work.spent.val + 2 := ⟨result, after, returned, afterValid, work⟩
  cases rootLookup : raw.plans.val[raw.root_plan.val]? with
  | none =>
      apply finish (.Err .Root) before valid (by omega)
      simp [root_checks, alloc.vec.Vec.deref, core.slice.Slice.get, core.slice.index.Usize.get,
        Slice.getElem?_Usize_eq, rootLookup]
  | some root =>
      by_cases zero : root.level = 0#usize
      · by_cases empty : alloc.vec.Vec.len raw.levels = 0#usize
        · apply finish (.Ok ()) before valid (by omega)
          simp [root_checks, alloc.vec.Vec.deref, core.slice.Slice.get, core.slice.index.Usize.get,
            Slice.getElem?_Usize_eq, rootLookup, zero, empty]
        · have positive : 0 < raw.levels.val.length := by
            have nonzero : raw.levels.val.length ≠ 0 := by
              intro length
              exact empty (UScalar.eq_of_val_eq length)
            omega
          obtain ⟨level, fetched, _⟩ := spec_imp_exists
            (alloc.vec.Vec.index_usize_spec raw.levels 0#usize (by simpa using positive))
          cases kind : root.kind with
          | Done =>
              apply finish (.Err .Root) before valid (by omega)
              simp [root_checks, alloc.vec.Vec.deref, core.slice.Slice.get, core.slice.index.Usize.get,
                Slice.getElem?_Usize_eq, rootLookup, zero, empty, kind]
          | Call selected routes =>
              cases selected with
              | HeadAssoc | SwapCapturedPair =>
                  apply finish (.Err .Root) before valid (by omega)
                  simp [root_checks, alloc.vec.Vec.deref, core.slice.Slice.get, core.slice.index.Usize.get,
                    Slice.getElem?_Usize_eq, rootLookup, zero, empty, kind]
              | Original =>
                  obtain ⟨partsResult, after, checked, afterValid, _, _, work⟩ :=
                    Navigation.assoc_parts_accounted level before valid
                  cases partsResult with
                  | Err error =>
                      apply finish (.Err (refusal_error .Root error)) after afterValid work
                      cases error <;>
                        simp [root_checks, alloc.vec.Vec.deref, core.slice.Slice.get, core.slice.index.Usize.get,
                          Slice.getElem?_Usize_eq, rootLookup, zero, empty, kind,
                          alloc.vec.Vec.index_slice_index, fetched, checked, refusal_error]
                  | Ok parts =>
                      apply finish (.Ok ()) after afterValid work
                      simp [root_checks, alloc.vec.Vec.deref, core.slice.Slice.get, core.slice.index.Usize.get,
                        Slice.getElem?_Usize_eq, rootLookup, zero, empty, kind,
                        alloc.vec.Vec.index_slice_index, fetched, checked]
      · apply finish (.Err .Root) before valid (by omega)
        simp [root_checks, alloc.vec.Vec.deref, core.slice.Slice.get, core.slice.index.Usize.get,
          Slice.getElem?_Usize_eq, rootLookup, zero]

/-- Validation charges stored tables and case-word cells; construction and scratch initialization are separate. -/
def validationBound (cells : Nat) : Nat :=
  3 + cells * (1 + cells * (cells + 1)) + cells * (2 + cells) +
    cells * (1 + cells * (7 + 4 * cells + cells * (cells + 1)))

theorem validationBound_polynomial (cells : Nat) : validationBound cells ≤ 100 * (cells + 1) ^ 4 := by
  unfold validationBound
  ring_nf
  omega

theorem validate_bounded (raw : Source) (before : Meter) (valid : Cost.Valid before) :
    ∃ result after, dependent_occurrence_shared.validate raw before = ok (result, after) ∧ Cost.Valid after ∧
      after.work.spent.val ≤ before.work.spent.val + validationBound (Maps.source raw).cells := by
  let post (after : Meter) := Cost.Valid after ∧
    after.work.spent.val ≤ before.work.spent.val + validationBound (Maps.source raw).cells
  change ∃ result after, _ = ok (result, after) ∧ post after
  have finish (result : core.result.Result Unit OccSharedAdmitError) (after : Meter)
      (afterValid : Cost.Valid after)
      (work : after.work.spent.val ≤ before.work.spent.val + validationBound (Maps.source raw).cells)
      (returned : dependent_occurrence_shared.validate raw before = ok (result, after)) :
      ∃ result after, dependent_occurrence_shared.validate raw before = ok (result, after) ∧ post after :=
    ⟨result, after, returned, afterValid, work⟩
  have overhead : 3 ≤ validationBound (Maps.source raw).cells := by unfold validationBound; omega
  obtain ⟨tickResult, first, charged, firstValid, _, _, firstWork, _⟩ := admission_tick_refined before valid
  cases tickResult with
  | Err error =>
      apply finish (.Err error) first firstValid (by omega)
      simp [dependent_occurrence_shared.validate, charged, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  | Ok value =>
      cases value
      by_cases seedValid : (Maps.seed raw.seed).Valid
      · have seedTest : dependent_occurrence_shared.shared_seed.seed_valid raw.seed = ok true := by
          simpa [seedValid] using Evaluation.seed_valid_exact raw.seed
        obtain ⟨levelResult, second, levelsRun, secondValid, levelsWork, _⟩ :=
          validate_levels_bounded raw first firstValid
        cases levelResult with
        | Err error =>
            apply finish (.Err error) second secondValid (by unfold validationBound; omega)
            simp [dependent_occurrence_shared.validate, charged, seedTest, levelsRun,
              core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
        | Ok value =>
            cases value
            have rawLevels : ∀ index level, raw.levels.val[index]? = some level →
                (Maps.level level).Valid ((Maps.source raw).contextAt index) := by
              obtain ⟨result, after, actual, _, _, _, levelsValid⟩ := validate_levels_accounted raw first firstValid
              have same := Result.ok.inj (levelsRun.symm.trans actual)
              cases same
              intro index level located
              exact levelsValid rfl index (Maps.level level)
                (by simpa [Maps.source] using congrArg (Option.map Maps.level) located)
            obtain ⟨planResult, third, plansRun, thirdValid, plansWork, _⟩ :=
              validate_plans_bounded raw second secondValid
            cases planResult with
            | Err error =>
                apply finish (.Err error) third thirdValid (by unfold validationBound; omega)
                simp [dependent_occurrence_shared.validate, charged, seedTest, levelsRun, plansRun,
                  core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
            | Ok value =>
                cases value
                obtain ⟨routeResult, fourth, routesRun, fourthValid, routesWork⟩ :=
                  validate_routes_bounded raw rawLevels third thirdValid
                cases routeResult with
                | Err error =>
                    apply finish (.Err error) fourth fourthValid (by unfold validationBound; omega)
                    simp [dependent_occurrence_shared.validate, charged, seedTest, levelsRun, plansRun, routesRun,
                      core.result.Result.Insts.CoreOpsTry.branch,
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
                | Ok value =>
                    cases value
                    obtain ⟨result, after, rootRun, afterValid, rootWork⟩ := root_checks_bounded raw fourth fourthValid
                    apply finish result after afterValid (by unfold validationBound; omega)
                    simp [dependent_occurrence_shared.validate, charged, seedTest,
                      core.result.Result.Insts.CoreOpsTry.branch, levelsRun, plansRun, routesRun]
                    simp [root_checks] at rootRun
                    convert rootRun using 1
                    rfl
      · have seedTest : dependent_occurrence_shared.shared_seed.seed_valid raw.seed = ok false := by
          simpa [seedValid] using Evaluation.seed_valid_exact raw.seed
        apply finish (.Err .Seed) first firstValid (by omega)
        simp [dependent_occurrence_shared.validate, charged, seedTest, core.result.Result.Insts.CoreOpsTry.branch]

theorem admit_accounted (raw : Source) (budget : Usize) :
    ∃ result, dependent_occurrence_shared.admit raw budget = ok result ∧
      match result with
      | .Ok admission => Checked admission.checked ∧ admission.checked.source = raw ∧
          Cost.Valid ⟨admission.work, admission.remaining⟩ ∧
          admission.work.spent.val + admission.remaining.val = budget.val
      | .Err refusal => refusal.source = raw ∧ Cost.Valid ⟨refusal.work, refusal.remaining⟩ ∧
          refusal.work.spent.val + refusal.remaining.val = budget.val := by
  obtain ⟨initial, initialized⟩ : ∃ work, dependent_occurrence_shared.empty_work = ok work := ⟨_, rfl⟩
  have zeroSpent : initial.spent.val = 0 := by
    simp only [dependent_occurrence_shared.empty_work, Result.ok.injEq] at initialized
    subst initial
    rfl
  obtain ⟨result, after, validated, afterValid, _, conserved, sound⟩ :=
    validate_accounted raw ⟨initial, budget⟩ (Cost.initial_valid initial budget initialized)
  have budgetConserved : after.work.spent.val + after.remaining.val = budget.val := by
    simpa only [zeroSpent, Nat.zero_add] using conserved
  cases result with
  | Err error =>
      refine ⟨.Err ⟨error, raw, after.work, after.remaining⟩, ?_, rfl, afterValid, budgetConserved⟩
      simp [dependent_occurrence_shared.admit, initialized, validated]
  | Ok value =>
      cases value
      refine ⟨.Ok ⟨⟨raw⟩, after.work, after.remaining⟩, ?_, sound rfl, rfl, afterValid, budgetConserved⟩
      simp [dependent_occurrence_shared.admit, initialized, validated]

theorem admit_bounded (raw : Source) (budget : Usize) :
    ∃ result, dependent_occurrence_shared.admit raw budget = ok result ∧
      match result with
      | .Ok admission => admission.work.spent.val ≤ validationBound (Maps.source raw).cells
      | .Err refusal => refusal.work.spent.val ≤ validationBound (Maps.source raw).cells := by
  obtain ⟨initial, initialized⟩ : ∃ work, dependent_occurrence_shared.empty_work = ok work := ⟨_, rfl⟩
  have zeroSpent : initial.spent.val = 0 := by
    simp only [dependent_occurrence_shared.empty_work, Result.ok.injEq] at initialized
    subst initial
    rfl
  obtain ⟨result, after, validated, _, work⟩ :=
    validate_bounded raw ⟨initial, budget⟩ (Cost.initial_valid initial budget initialized)
  have bounded : after.work.spent.val ≤ validationBound (Maps.source raw).cells := by
    simpa only [zeroSpent, Nat.zero_add] using work
  cases result with
  | Err error =>
      refine ⟨.Err ⟨error, raw, after.work, after.remaining⟩, ?_, bounded⟩
      simp [dependent_occurrence_shared.admit, initialized, validated]
  | Ok value =>
      cases value
      refine ⟨.Ok ⟨⟨raw⟩, after.work, after.remaining⟩, ?_, bounded⟩
      simp [dependent_occurrence_shared.admit, initialized, validated]

theorem admit_polynomial (raw : Source) (budget : Usize) :
    ∃ result, dependent_occurrence_shared.admit raw budget = ok result ∧
      match result with
      | .Ok admission => admission.work.spent.val ≤ 100 * ((Maps.source raw).cells + 1) ^ 4
      | .Err refusal => refusal.work.spent.val ≤ 100 * ((Maps.source raw).cells + 1) ^ 4 := by
  obtain ⟨result, actual, bounded⟩ := admit_bounded raw budget
  refine ⟨result, actual, ?_⟩
  cases result with
  | Err refusal => exact le_trans bounded (validationBound_polynomial _)
  | Ok admission => exact le_trans bounded (validationBound_polynomial _)

private def WordCompleteness : Prop :=
  ∀ (ctx : Context) (level : Level) (selected : Menu) (word : alloc.vec.Vec SiteTag)
    (before : Meter), Cost.Valid before → (Maps.level level).Valid ctx →
    (Maps.menu selected).Valid (Maps.level level) →
    (((Maps.level level).actualShape (Maps.menu selected)).parse (word.val.map Maps.siteTag)).isSome →
    ∃ result after, dependent_occurrence_shared.walk_site level selected (.Word word) 0#usize before = ok (result, after) ∧
      Cost.Valid after ∧ ((∃ parsed, result = .Ok parsed ∧ parsed.end.val = word.val.length) ∨
        result = .Err .Resource ∧ after.remaining.val = 0)

private theorem word_completeness : WordCompleteness := by
  intro ctx level selected word before valid formed menuValid parsed
  obtain ⟨result, after, actual, afterValid, _, _, complete⟩ :=
    Navigation.walk_site_complete level selected (.Word word) 0#usize word.val before valid formed menuValid
      (by intro point; simp [Navigation.inputAt, List.get_eq_getElem]) parsed
  refine ⟨result, after, actual, afterValid, ?_⟩
  rcases complete with ⟨parsed, accepted, ended⟩ | exhausted
  · exact Or.inl ⟨parsed, accepted, by simpa using ended⟩
  · exact Or.inr exhausted

private theorem site_key_raw_parts (raw : Source) (prior : Usize) (key : SiteKey)
    (valid : (Maps.source raw).Valid) (site : (Maps.source raw).siteKeyAt prior.val (Maps.siteKey key)) :
    ∃ plan level selected routes,
      raw.plans.val[key.plan.val]? = some plan ∧ plan.level = prior ∧ plan.kind = .Call selected routes ∧
      raw.levels.val[plan.level.val]? = some level ∧
      (Maps.level level).Valid ((Maps.source raw).contextAt plan.level.val) ∧
      (Maps.menu selected).Valid (Maps.level level) ∧
      (((Maps.level level).actualShape (Maps.menu selected)).parse (key.word.val.map Maps.siteTag)).isSome := by
  obtain ⟨mappedPlan, mappedLevel, mappedMenu, mappedRoutes, planLookup, same, mappedKind, levelLookup, parsed⟩ := site
  obtain ⟨plan, retained, mapped⟩ : ∃ plan,
      raw.plans.val[key.plan.val]? = some plan ∧ Maps.plan plan = mappedPlan := by
    simpa [Maps.source, Maps.siteKey] using planLookup
  subst mappedPlan
  have sameNat : plan.level.val = prior.val := same
  have sameRaw : plan.level = prior := UScalar.eq_of_val_eq sameNat
  have planValid := valid.plans (Maps.plan plan) (List.mem_map.mpr ⟨plan, List.mem_of_getElem? retained, rfl⟩)
  cases kind : plan.kind with
  | Done => simp [Maps.plan, kind, Maps.planKind] at mappedKind
  | Call selected routes =>
      have menuEq : Maps.menu selected = mappedMenu := by
        have sameKinds : SharedSource.PlanKind.call (Maps.menu selected) (routes.val.map (·.val)) =
            .call mappedMenu mappedRoutes := by simpa only [Maps.plan, kind, Maps.planKind] using mappedKind
        exact (SharedSource.PlanKind.call.inj sameKinds).1
      obtain ⟨level, rawLevel, menuValid, _, _⟩ := call_valid_parts raw plan selected routes kind planValid
      have mappedLookup : (Maps.source raw).levels[prior.val]? = some (Maps.level level) := by
        simpa [Maps.source, sameNat] using congrArg (Option.map Maps.level) rawLevel
      have levelEq : Maps.level level = mappedLevel := Option.some.inj (mappedLookup.symm.trans levelLookup)
      refine ⟨plan, level, selected, routes, retained, sameRaw, kind, rawLevel, ?_, menuValid, ?_⟩
      · exact valid.levels _ _ (by simpa [Maps.source] using congrArg (Option.map Maps.level) rawLevel)
      · rw [← levelEq, ← menuEq] at parsed
        simpa only [Maps.siteKey] using parsed

private theorem select_valid_parts (raw : Source) (route : Route) (prior : Usize)
    (cases : alloc.vec.Vec SiteCase) (fallback : Usize) (kind : route.kind = .Select prior cases fallback)
    (valid : (Maps.source raw).Valid) (stored : route ∈ raw.routes.val) :
    route.owner_call.val < raw.levels.val.length ∧ prior.val ≤ route.owner_call.val ∧
      (cases.val.map fun arm => Maps.siteKey arm.key).Nodup ∧
      (Maps.source raw).planAt (route.owner_call.val + 1) fallback.val ∧
      ∀ arm ∈ cases.val, (Maps.source raw).siteKeyAt prior.val (Maps.siteKey arm.key) ∧
        (Maps.source raw).planAt (route.owner_call.val + 1) arm.next.val := by
  have checked := valid.routes (Maps.route route) (List.mem_map.mpr ⟨route, stored, rfl⟩)
  simp only [Maps.route, kind, Maps.routeKind, SharedSource.Route.Valid] at checked
  refine ⟨by simpa [Maps.source] using checked.1, checked.2.1, ?_, checked.2.2.2.1, ?_⟩
  · simpa [Maps.siteCase, Function.comp_def] using checked.2.2.1
  · intro arm member
    exact checked.2.2.2.2 (Maps.siteCase arm) (List.mem_map.mpr ⟨arm, member, rfl⟩)

private theorem previous_keys_distinct (cases : alloc.vec.Vec SiteCase) (index : Usize) (arm : SiteCase)
    (located : cases.val[index.val]? = some arm)
    (distinct : (cases.val.map fun arm => Maps.siteKey arm.key).Nodup) :
    ∀ previous (bound : previous < cases.val.length), previous < index.val →
      Maps.siteKey arm.key ≠ Maps.siteKey cases.val[previous].key := by
  obtain ⟨inside, selected⟩ := List.getElem?_eq_some_iff.mp located
  intro previous bound earlier
  have different := List.pairwise_iff_getElem.mp distinct previous index.val
    (by simpa using bound) (by simpa using inside) earlier
  have kept : Maps.siteKey cases.val[previous].key ≠ Maps.siteKey cases.val[index.val].key := by
    simpa only [List.getElem_map] using different
  rw [selected] at kept
  exact kept.symm

private theorem validate_case_complete_of_word (walkComplete : WordCompleteness)
    (raw : Source) (routeId : Usize) (route : Route)
    (routeLookup : raw.routes.val[routeId.val]? = some route) (prior : Usize)
    (cases : alloc.vec.Vec SiteCase) (fallback : Usize) (kind : route.kind = .Select prior cases fallback)
    (index : Usize) (arm : SiteCase) (armLookup : cases.val[index.val]? = some arm)
    (sourceValid : (Maps.source raw).Valid) (before : Meter) (valid : Cost.Valid before) :
    ∃ result after, dependent_occurrence_shared.validate_case raw routeId prior cases index before = ok (result, after) ∧
      Cost.Valid after ∧ (result = .Ok () ∨ result = .Err .Resource ∧ after.remaining.val = 0) := by
  have routeParts := select_valid_parts raw route prior cases fallback kind sourceValid (List.mem_of_getElem? routeLookup)
  have armValid := routeParts.2.2.2.2 arm (List.mem_of_getElem? armLookup)
  have unique := previous_keys_distinct cases index arm armLookup routeParts.2.2.1
  obtain ⟨plan, level, selected, routes, planLookup, sameRaw, planKind, levelLookup,
    levelFormed, menuValid, parsedWord⟩ := site_key_raw_parts raw prior arm.key sourceValid armValid.1
  obtain ⟨armBound, armValue⟩ := List.getElem?_eq_some_iff.mp armLookup
  obtain ⟨selectedArm, fetchedArm, selectedArmValue⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec cases index armBound)
  subst selectedArm
  rw [armValue] at fetchedArm
  obtain ⟨routeBound, routeValue⟩ := List.getElem?_eq_some_iff.mp routeLookup
  obtain ⟨selectedRoute, fetchedRoute, selectedRouteValue⟩ := spec_imp_exists
    (alloc.vec.Vec.index_usize_spec raw.routes routeId routeBound)
  subst selectedRoute
  rw [routeValue] at fetchedRoute
  have ownerBound := routeParts.1
  obtain ⟨nextLevel, advanced, nextLevelValue⟩ := spec_imp_exists
    (Usize.add_spec (x := route.owner_call) (y := 1#usize) (by have := raw.levels.property; scalar_tac))
  have nextVal : nextLevel.val = route.owner_call.val + 1 := by simpa using nextLevelValue
  obtain ⟨answer, targetTest, targetMeaning⟩ := target_at_observes raw arm.next nextLevel
  have answerTrue : answer = true := targetMeaning.mpr (by simpa only [nextVal] using armValid.2)
  subst answer
  obtain ⟨tickResult, first, charged, firstValid, _, _, _, refused⟩ := admission_tick_refined before valid
  cases tickResult with
  | Err error =>
      refine ⟨.Err error, first, ?_, firstValid,
        Or.inr ⟨congrArg core.result.Result.Err (refused error rfl).1, (refused error rfl).2⟩⟩
      simp [dependent_occurrence_shared.validate_case, charged, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  | Ok value =>
      cases value
      obtain ⟨walkResult, middle, walked, middleValid, walkMeaning⟩ :=
        walkComplete _ level selected arm.key.word first firstValid levelFormed menuValid parsedWord
      rcases walkMeaning with ⟨parsed, walkEq, finished⟩ | ⟨walkEq, exhausted⟩
      · cases walkEq
        have finishedRaw : parsed.end = alloc.vec.Vec.len arm.key.word := UScalar.eq_of_val_eq finished
        obtain ⟨result, after, previousRun, afterValid, _, _, outcome, _⟩ :=
          validate_previous_keys_accounted routeId cases index (by omega) arm.key middle middleValid
        have resultMeaning : result = .Ok () ∨ result = .Err .Resource ∧ after.remaining.val = 0 := by
          rcases outcome with resource | success | ⟨_, previous, bound, earlier, equalKeys⟩
          · exact Or.inr resource
          · exact Or.inl success.1
          · exact False.elim (unique previous bound earlier equalKeys)
        refine ⟨result, after, ?_, afterValid, resultMeaning⟩
        simp [dependent_occurrence_shared.validate_case, charged, alloc.vec.Vec.index_slice_index,
          fetchedArm, fetchedRoute, advanced, targetTest, alloc.vec.Vec.deref, core.slice.Slice.get,
          core.slice.index.Usize.get, Slice.getElem?_Usize_eq, planLookup, if_pos sameRaw, planKind,
          levelLookup, walked, if_pos finishedRaw, previousRun, core.result.Result.Insts.CoreOpsTry.branch]
      · cases walkEq
        refine ⟨.Err .Resource, middle, ?_, middleValid, Or.inr ⟨rfl, exhausted⟩⟩
        simp [dependent_occurrence_shared.validate_case, charged, alloc.vec.Vec.index_slice_index,
          fetchedArm, fetchedRoute, advanced, targetTest, alloc.vec.Vec.deref, core.slice.Slice.get,
          core.slice.index.Usize.get, Slice.getElem?_Usize_eq, planLookup, if_pos sameRaw, planKind,
          levelLookup, walked, core.result.Result.Insts.CoreOpsTry.branch]

private theorem validate_table_complete (length : Usize)
    (check : Usize → Meter → Result ((core.result.Result Unit OccSharedAdmitError) × Meter))
    (checks : ∀ index current, index.val < length.val → Cost.Valid current →
      ∃ result after, check index current = ok (result, after) ∧ Cost.Valid after ∧
        (result = .Ok () ∨ result = .Err .Resource ∧ after.remaining.val = 0))
    (before : Meter) (valid : Cost.Valid before) :
    ∃ result after, validate_table length check before = ok (result, after) ∧ Cost.Valid after ∧
      (result = .Ok () ∨ result = .Err .Resource ∧ after.remaining.val = 0) := by
  have specification : validate_table length check before ⦃ fun result => Cost.Valid result.2 ∧
      (result.1 = .Ok () ∨ result.1 = .Err .Resource ∧ result.2.remaining.val = 0) ⦄ := by
    unfold validate_table
    apply loop.spec_decr_nat
      (inv := fun (current, position) => Cost.Valid current ∧ position.val ≤ length.val)
      (measure := fun (_, position) => length.val - position.val)
    · rintro ⟨current, position⟩ ⟨currentValid, positionBound⟩
      dsimp only
      by_cases inside : position.val < length.val
      · have notEnded : ¬ position >= length := by scalar_tac
        rw [if_neg notEnded]
        obtain ⟨result, after, checked, afterValid, meaning⟩ := checks position current inside currentValid
        rw [checked, bind_tc_ok]
        try dsimp only
        cases result with
        | Err error =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              bind_tc_ok]
            change Cost.Valid after ∧ _
            exact ⟨afterValid, meaning⟩
        | Ok value =>
            cases value
            obtain ⟨next, advanced, nextValue⟩ := spec_imp_exists
              (Usize.add_spec (x := position) (y := 1#usize) (by scalar_tac))
            have nextVal : next.val = position.val + 1 := by simpa using nextValue
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, advanced]
            change (Cost.Valid after ∧ next.val ≤ length.val) ∧ length.val - next.val < length.val - position.val
            exact ⟨⟨afterValid, by omega⟩, by omega⟩
      · have ended : position >= length := by scalar_tac
        rw [if_pos ended]
        simp only [spec_ok]
        exact ⟨currentValid, by simp⟩
    · exact ⟨valid, by simp⟩
  obtain ⟨⟨result, after⟩, returned, checked⟩ := spec_imp_exists specification
  exact ⟨result, after, returned, checked⟩

private theorem validate_cases_complete_of_word (walkComplete : WordCompleteness)
    (raw : Source) (routeId : Usize) (route : Route)
    (routeLookup : raw.routes.val[routeId.val]? = some route) (prior : Usize)
    (cases : alloc.vec.Vec SiteCase) (fallback : Usize) (kind : route.kind = .Select prior cases fallback)
    (sourceValid : (Maps.source raw).Valid) (before : Meter) (valid : Cost.Valid before) :
    ∃ result after, dependent_occurrence_shared.validate_cases raw routeId prior cases before = ok (result, after) ∧
      Cost.Valid after ∧ (result = .Ok () ∨ result = .Err .Resource ∧ after.remaining.val = 0) := by
  obtain ⟨result, after, executed, afterValid, meaning⟩ := validate_table_complete (alloc.vec.Vec.len cases)
    (fun index current => dependent_occurrence_shared.validate_case raw routeId prior cases index current)
    (by
      intro index current inside currentValid
      exact validate_case_complete_of_word walkComplete raw routeId route routeLookup prior cases fallback kind
        index cases.val[index.val] (by simp) sourceValid current currentValid) before valid
  refine ⟨result, after, ?_, afterValid, meaning⟩
  convert executed using 1
  rfl

private theorem validate_route_complete_of_word (walkComplete : WordCompleteness)
    (raw : Source) (routeId : Usize) (route : Route) (located : raw.routes.val[routeId.val]? = some route)
    (sourceValid : (Maps.source raw).Valid) (before : Meter) (valid : Cost.Valid before) :
    ∃ result after, dependent_occurrence_shared.validate_route raw routeId before = ok (result, after) ∧
      Cost.Valid after ∧ (result = .Ok () ∨ result = .Err .Resource ∧ after.remaining.val = 0) := by
  have routeValid := sourceValid.routes (Maps.route route)
    (List.mem_map.mpr ⟨route, List.mem_of_getElem? located, rfl⟩)
  have ownerBound : route.owner_call.val < raw.levels.val.length := by
    simpa [SharedSource.Route.Valid, Maps.route, Maps.source] using routeValid.1
  obtain ⟨routeBound, routeValue⟩ := List.getElem?_eq_some_iff.mp located
  obtain ⟨selectedRoute, fetched, selectedValue⟩ := spec_imp_exists
    (alloc.vec.Vec.index_usize_spec raw.routes routeId routeBound)
  subst selectedRoute
  rw [routeValue] at fetched
  obtain ⟨nextLevel, advanced, nextLevelValue⟩ := spec_imp_exists
    (Usize.add_spec (x := route.owner_call) (y := 1#usize) (by have := raw.levels.property; scalar_tac))
  have nextVal : nextLevel.val = route.owner_call.val + 1 := by simpa using nextLevelValue
  obtain ⟨tickResult, first, charged, firstValid, _, _, _, refused⟩ := admission_tick_refined before valid
  cases tickResult with
  | Err error =>
      refine ⟨.Err error, first, ?_, firstValid,
        Or.inr ⟨congrArg core.result.Result.Err (refused error rfl).1, (refused error rfl).2⟩⟩
      simp [dependent_occurrence_shared.validate_route, charged, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  | Ok value =>
      cases value
      cases kind : route.kind with
      | Closed target =>
          have targetValid : (Maps.source raw).planAt (route.owner_call.val + 1) target.val := by
            simpa only [Maps.route, kind, Maps.routeKind, SharedSource.Route.Valid] using routeValid.2
          obtain ⟨answer, tested, meaning⟩ := target_at_observes raw target nextLevel
          have answerTrue : answer = true := meaning.mpr (by simpa only [nextVal] using targetValid)
          subst answer
          refine ⟨.Ok (), first, ?_, firstValid, Or.inl rfl⟩
          simp [dependent_occurrence_shared.validate_route, charged, alloc.vec.Vec.index_slice_index,
            fetched, Nat.not_le.mpr ownerBound, advanced, kind, tested, core.result.Result.Insts.CoreOpsTry.branch]
      | Select prior cases fallback =>
          have routeParts := select_valid_parts raw route prior cases fallback kind sourceValid (List.mem_of_getElem? located)
          obtain ⟨answer, tested, meaning⟩ := target_at_observes raw fallback nextLevel
          have answerTrue : answer = true := meaning.mpr (by simpa only [nextVal] using routeParts.2.2.2.1)
          subst answer
          obtain ⟨result, after, checked, afterValid, complete⟩ :=
            validate_cases_complete_of_word walkComplete raw routeId route located prior cases fallback kind sourceValid first firstValid
          refine ⟨result, after, ?_, afterValid, complete⟩
          cases result with
          | Err error =>
              simp [dependent_occurrence_shared.validate_route, charged, alloc.vec.Vec.index_slice_index,
                fetched, Nat.not_le.mpr ownerBound, advanced, kind, Nat.not_lt.mpr routeParts.2.1, tested, checked,
                core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
          | Ok value =>
              cases value
              simp [dependent_occurrence_shared.validate_route, charged, alloc.vec.Vec.index_slice_index,
                fetched, Nat.not_le.mpr ownerBound, advanced, kind, Nat.not_lt.mpr routeParts.2.1, tested, checked,
                core.result.Result.Insts.CoreOpsTry.branch]

private theorem validate_routes_complete_of_word (walkComplete : WordCompleteness)
    (raw : Source) (sourceValid : (Maps.source raw).Valid) (before : Meter) (valid : Cost.Valid before) :
    ∃ result after, dependent_occurrence_shared.validate_routes raw before = ok (result, after) ∧
      Cost.Valid after ∧ (result = .Ok () ∨ result = .Err .Resource ∧ after.remaining.val = 0) := by
  obtain ⟨result, after, executed, afterValid, complete⟩ := validate_table_complete (alloc.vec.Vec.len raw.routes)
    (fun index current => dependent_occurrence_shared.validate_route raw index current)
    (by
      intro index current inside currentValid
      exact validate_route_complete_of_word walkComplete raw index raw.routes.val[index.val]
        (by simp) sourceValid current currentValid) before valid
  refine ⟨result, after, ?_, afterValid, complete⟩
  convert executed using 1
  rfl

private theorem root_checks_complete (raw : Source) (sourceValid : (Maps.source raw).Valid)
    (before : Meter) (valid : Cost.Valid before) :
    ∃ result after, root_checks raw before = ok (result, after) ∧ Cost.Valid after ∧
      (result = .Ok () ∨ result = .Err .Resource ∧ after.remaining.val = 0) := by
  obtain ⟨mappedRoot, rootLookup, zero⟩ := sourceValid.root
  obtain ⟨root, rawRoot, mapped⟩ : ∃ root,
      raw.plans.val[raw.root_plan.val]? = some root ∧ Maps.plan root = mappedRoot := by
    simpa [Maps.source] using rootLookup
  subst mappedRoot
  have zeroRaw : root.level = 0#usize := UScalar.eq_of_val_eq zero
  by_cases empty : alloc.vec.Vec.len raw.levels = 0#usize
  · refine ⟨.Ok (), before, ?_, valid, Or.inl rfl⟩
    simp [root_checks, alloc.vec.Vec.deref, core.slice.Slice.get, core.slice.index.Usize.get,
      Slice.getElem?_Usize_eq, rawRoot, zeroRaw, empty]
  · have positive : 0 < raw.levels.val.length := by
      have nonzero : raw.levels.val.length ≠ 0 := by
        intro length
        exact empty (UScalar.eq_of_val_eq length)
      omega
    have nonempty : (Maps.source raw).levels ≠ [] := by
      intro impossible
      have := congrArg List.length impossible
      simp only [Maps.source, List.length_map, List.length_nil] at this
      omega
    obtain ⟨headPlan, headLevel, headRoutes, headLookup, _, headKind, levelLookup, assocValid⟩ := sourceValid.head nonempty
    have planEq : Maps.plan root = headPlan := Option.some.inj (rootLookup.symm.trans headLookup)
    have mappedKind : (Maps.plan root).kind = .call .original headRoutes :=
      (congrArg SharedSource.Plan.kind planEq).trans headKind
    obtain ⟨level, fetched, levelValue⟩ := spec_imp_exists
      (alloc.vec.Vec.index_usize_spec raw.levels 0#usize (by simpa using positive))
    have rawLevel : raw.levels.val[0]? = some level := List.getElem?_eq_some_iff.mpr ⟨positive, levelValue.symm⟩
    have mappedLookup : (Maps.source raw).levels[0]? = some (Maps.level level) := by
      simpa [Maps.source] using congrArg (Option.map Maps.level) rawLevel
    have levelEq : Maps.level level = headLevel := Option.some.inj (mappedLookup.symm.trans levelLookup)
    have menuValid : SharedSource.Menu.Valid (Maps.level level) .headAssoc := by simpa only [levelEq] using assocValid
    cases kind : root.kind with
    | Done => simp [Maps.plan, kind, Maps.planKind] at mappedKind
    | Call selected routes =>
        cases selected with
        | HeadAssoc | SwapCapturedPair => simp [Maps.plan, kind, Maps.planKind, Maps.menu] at mappedKind
        | Original =>
            obtain ⟨parts, after, checked, afterValid, _, _, _⟩ := Navigation.assoc_parts_accounted level before valid
            obtain ⟨classified, final, actual, meaning⟩ := assoc_parts_complete level before valid menuValid
            have same := Result.ok.inj (checked.symm.trans actual)
            cases same
            rcases meaning with ⟨tuple, partsEq⟩ | ⟨partsEq, exhausted⟩
            · cases partsEq
              refine ⟨.Ok (), after, ?_, afterValid, Or.inl rfl⟩
              simp [root_checks, alloc.vec.Vec.deref, core.slice.Slice.get, core.slice.index.Usize.get,
                Slice.getElem?_Usize_eq, rawRoot, zeroRaw, empty, kind,
                alloc.vec.Vec.index_slice_index, fetched, checked]
            · cases partsEq
              refine ⟨.Err .Resource, after, ?_, afterValid, Or.inr ⟨rfl, exhausted⟩⟩
              simp [root_checks, alloc.vec.Vec.deref, core.slice.Slice.get, core.slice.index.Usize.get,
                Slice.getElem?_Usize_eq, rawRoot, zeroRaw, empty, kind,
                alloc.vec.Vec.index_slice_index, fetched, checked]

private theorem validate_complete_of_word (walkComplete : WordCompleteness)
    (raw : Source) (sourceValid : (Maps.source raw).Valid) (before : Meter) (valid : Cost.Valid before) :
    ∃ result after, dependent_occurrence_shared.validate raw before = ok (result, after) ∧
      Cost.Valid after ∧ (result = .Ok () ∨ result = .Err .Resource ∧ after.remaining.val = 0) := by
  obtain ⟨tickResult, first, charged, firstValid, _, _, _, refused⟩ := admission_tick_refined before valid
  cases tickResult with
  | Err error =>
      refine ⟨.Err error, first, ?_, firstValid,
        Or.inr ⟨congrArg core.result.Result.Err (refused error rfl).1, (refused error rfl).2⟩⟩
      simp [dependent_occurrence_shared.validate, charged, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  | Ok value =>
      cases value
      have seedValid : (Maps.seed raw.seed).Valid := sourceValid.seed
      have seedTest : dependent_occurrence_shared.shared_seed.seed_valid raw.seed = ok true := by
        simpa [seedValid] using Evaluation.seed_valid_exact raw.seed
      obtain ⟨levelResult, second, levelsRun, secondValid, _, levelsComplete⟩ := validate_levels_bounded raw first firstValid
      rcases levelsComplete sourceValid.levels with levelsOk | ⟨levelsResource, levelsExhausted⟩
      · cases levelsOk
        obtain ⟨planResult, third, plansRun, thirdValid, _, plansComplete⟩ := validate_plans_bounded raw second secondValid
        rcases plansComplete sourceValid.plans with plansOk | ⟨plansResource, plansExhausted⟩
        · cases plansOk
          obtain ⟨routeResult, fourth, routesRun, fourthValid, routesComplete⟩ :=
            validate_routes_complete_of_word walkComplete raw sourceValid third thirdValid
          rcases routesComplete with routesOk | ⟨routesResource, routesExhausted⟩
          · cases routesOk
            obtain ⟨result, after, rootRun, afterValid, rootComplete⟩ := root_checks_complete raw sourceValid fourth fourthValid
            refine ⟨result, after, ?_, afterValid, rootComplete⟩
            simp [dependent_occurrence_shared.validate, charged, seedTest,
              core.result.Result.Insts.CoreOpsTry.branch, levelsRun, plansRun, routesRun]
            simp [root_checks] at rootRun
            convert rootRun using 1
            rfl
          · cases routesResource
            refine ⟨.Err .Resource, fourth, ?_, fourthValid, Or.inr ⟨rfl, routesExhausted⟩⟩
            simp [dependent_occurrence_shared.validate, charged, seedTest, levelsRun, plansRun, routesRun,
              core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
        · cases plansResource
          refine ⟨.Err .Resource, third, ?_, thirdValid, Or.inr ⟨rfl, plansExhausted⟩⟩
          simp [dependent_occurrence_shared.validate, charged, seedTest, levelsRun, plansRun,
            core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
      · cases levelsResource
        refine ⟨.Err .Resource, second, ?_, secondValid, Or.inr ⟨rfl, levelsExhausted⟩⟩
        simp [dependent_occurrence_shared.validate, charged, seedTest, levelsRun,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

private theorem admit_complete_of_word (walkComplete : WordCompleteness)
    (raw : Source) (budget : Usize) (sourceValid : (Maps.source raw).Valid) :
    ∃ result, dependent_occurrence_shared.admit raw budget = ok result ∧
      match result with
      | .Ok _ => True
      | .Err refusal => refusal.error = .Resource ∧ refusal.remaining.val = 0 := by
  obtain ⟨initial, initialized⟩ : ∃ work, dependent_occurrence_shared.empty_work = ok work := ⟨_, rfl⟩
  obtain ⟨result, after, validated, _, complete⟩ := validate_complete_of_word walkComplete raw sourceValid
    ⟨initial, budget⟩ (Cost.initial_valid initial budget initialized)
  rcases complete with success | ⟨resource, exhausted⟩
  · cases success
    refine ⟨.Ok ⟨⟨raw⟩, after.work, after.remaining⟩, ?_, trivial⟩
    simp [dependent_occurrence_shared.admit, initialized, validated]
  · cases resource
    refine ⟨.Err ⟨.Resource, raw, after.work, after.remaining⟩, ?_, rfl, exhausted⟩
    simp [dependent_occurrence_shared.admit, initialized, validated]

private theorem admit_funded_of_word (walkComplete : WordCompleteness)
    (raw : Source) (budget : Usize) (sourceValid : (Maps.source raw).Valid)
    (funded : validationBound (Maps.source raw).cells < budget.val) :
    ∃ admission, dependent_occurrence_shared.admit raw budget = ok (.Ok admission) ∧
      Checked admission.checked ∧ admission.checked.source = raw := by
  obtain ⟨result, actual, complete⟩ := admit_complete_of_word walkComplete raw budget sourceValid
  obtain ⟨accounted, accountedRun, accounting⟩ := admit_accounted raw budget
  have same := Result.ok.inj (actual.symm.trans accountedRun)
  subst accounted
  obtain ⟨bounded, boundedRun, work⟩ := admit_bounded raw budget
  have same := Result.ok.inj (actual.symm.trans boundedRun)
  subst bounded
  cases result with
  | Ok admission => exact ⟨admission, actual, accounting.1, accounting.2.1⟩
  | Err refusal =>
      have conserved := accounting.2.2
      have exhausted := complete.2
      exact False.elim (by omega)

theorem validate_complete (raw : Source) (sourceValid : (Maps.source raw).Valid)
    (before : Meter) (valid : Cost.Valid before) :
    ∃ result after, dependent_occurrence_shared.validate raw before = ok (result, after) ∧
      Cost.Valid after ∧ (result = .Ok () ∨ result = .Err .Resource ∧ after.remaining.val = 0) := by
  exact validate_complete_of_word word_completeness raw sourceValid before valid

theorem admit_complete (raw : Source) (budget : Usize) (sourceValid : (Maps.source raw).Valid) :
    ∃ result, dependent_occurrence_shared.admit raw budget = ok result ∧
      match result with
      | .Ok admission => Checked admission.checked ∧ admission.checked.source = raw ∧
          Cost.Valid ⟨admission.work, admission.remaining⟩ ∧
          admission.work.spent.val + admission.remaining.val = budget.val
      | .Err refusal => refusal.error = .Resource ∧ refusal.remaining.val = 0 ∧
          refusal.source = raw ∧ Cost.Valid ⟨refusal.work, refusal.remaining⟩ ∧
          refusal.work.spent.val + refusal.remaining.val = budget.val := by
  obtain ⟨result, actual, complete⟩ := admit_complete_of_word word_completeness raw budget sourceValid
  obtain ⟨accounted, accountedRun, accounting⟩ := admit_accounted raw budget
  have same := Result.ok.inj (actual.symm.trans accountedRun)
  subst accounted
  refine ⟨result, actual, ?_⟩
  cases result with
  | Ok admission => exact accounting
  | Err refusal => exact ⟨complete.1, complete.2, accounting⟩

/-- Funding uses a strict inequality on the representable budget. -/
theorem admit_funded (raw : Source) (budget : Usize) (sourceValid : (Maps.source raw).Valid)
    (funded : validationBound (Maps.source raw).cells < budget.val) :
    ∃ admission, dependent_occurrence_shared.admit raw budget = ok (.Ok admission) ∧
      Checked admission.checked ∧ admission.checked.source = raw := by
  exact admit_funded_of_word word_completeness raw budget sourceValid funded

theorem admit_polynomial_funded (raw : Source) (budget : Usize) (sourceValid : (Maps.source raw).Valid)
    (funded : 100 * ((Maps.source raw).cells + 1) ^ 4 < budget.val) :
    ∃ admission, dependent_occurrence_shared.admit raw budget = ok (.Ok admission) ∧
      Checked admission.checked ∧ admission.checked.source = raw := by
  exact admit_funded raw budget sourceValid (lt_of_le_of_lt (validationBound_polynomial _) funded)

theorem admit_success_iff_valid (raw : Source) (budget : Usize)
    (funded : validationBound (Maps.source raw).cells < budget.val) :
    (∃ admission, dependent_occurrence_shared.admit raw budget = ok (.Ok admission)) ↔ (Maps.source raw).Valid := by
  constructor
  · rintro ⟨admission, returned⟩
    have valid := admit_sound raw budget admission returned
    have retained := admit_retains_source raw budget admission returned
    simpa only [Checked, retained] using valid
  · intro sourceValid
    obtain ⟨admission, returned, _, _⟩ := admit_funded raw budget sourceValid funded
    exact ⟨admission, returned⟩

theorem zero_budget_refuses_before_source_checks (raw : Source) :
    ∃ work, dependent_occurrence_shared.empty_work = ok work ∧ work.spent = 0#usize ∧
      dependent_occurrence_shared.admit raw 0#usize = ok (.Err ⟨.Resource, raw, work, 0#usize⟩) := by
  exact ⟨_, rfl, rfl, rfl⟩

theorem different_plan_keys_compare_false (left right : SiteKey) (before : Meter)
    (different : left.plan ≠ right.plan) :
    dependent_occurrence_shared.key_equal left right before = ok (.Ok false, before) := by
  have differentValue : left.plan.val ≠ right.plan.val := by
    intro same
    exact different (UScalar.eq_of_val_eq same)
  simp [dependent_occurrence_shared.key_equal, differentValue]

def unused_route_source : Source where
  scope := 0#usize
  seed := ⟨.Zero, ⟨.Zero, 0#usize⟩⟩
  levels := ⟨[], by simp⟩
  plans := ⟨[⟨0#usize, .Done⟩], by scalar_tac⟩
  routes := ⟨[⟨0#usize, .Closed 0#usize⟩], by scalar_tac⟩
  root_plan := 0#usize

private theorem unused_route_invalid : ¬ (Maps.source unused_route_source).Valid := by
  intro valid
  have routed := valid.routes (Maps.route ⟨0#usize, .Closed 0#usize⟩)
    (by simp [Maps.source, unused_route_source])
  simpa [Maps.source, unused_route_source, Maps.route] using routed.1

theorem unused_route_normal_refusal (budget : Usize) :
    ∃ refusal, dependent_occurrence_shared.admit unused_route_source budget = ok (.Err refusal) ∧
      refusal.source = unused_route_source := by
  obtain ⟨result, executed, meaning⟩ := admit_accounted unused_route_source budget
  cases result with
  | Err refusal => exact ⟨refusal, executed, meaning.1⟩
  | Ok admission =>
      have checked : (Maps.source admission.checked.source).Valid := meaning.1
      rw [meaning.2.1] at checked
      exact (unused_route_invalid checked).elim

end Minerva.Verification.DependentPayload.OccurrenceShared.Admission

/- Exact public declaration axiom guards. -/

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Admission.Checked' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Admission.Checked

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Admission.raw_source_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Admission.raw_source_eq

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Admission.checked_seed_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Admission.checked_seed_eq

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Admission.admit_retains_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Admission.admit_retains_source

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Admission.refusal_retains_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Admission.refusal_retains_source

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Admission.validate_seed_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Admission.validate_seed_valid

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Admission.admit_seed_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Admission.admit_seed_valid

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Admission.admission_tick_accounted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Admission.admission_tick_accounted

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Admission.admission_tick_progress' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Admission.admission_tick_progress

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Admission.is_ordinal_exact' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Admission.is_ordinal_exact

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Admission.target_at_observes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Admission.target_at_observes

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Admission.ordinal_field_observes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Admission.ordinal_field_observes

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Admission.term_valid_observes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Admission.term_valid_observes

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Admission.validate_captures_accounted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Admission.validate_captures_accounted

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Admission.validate_entries_accounted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Admission.validate_entries_accounted

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Admission.validate_node_accounted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Admission.validate_node_accounted

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Admission.validate_emissions_accounted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Admission.validate_emissions_accounted

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Admission.validate_nodes_accounted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Admission.validate_nodes_accounted

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Admission.validate_bits_nodes_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Admission.validate_bits_nodes_eq

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Admission.validate_level_accounted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Admission.validate_level_accounted

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Admission.validate_levels_accounted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Admission.validate_levels_accounted

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Admission.validate_plan_routes_accounted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Admission.validate_plan_routes_accounted

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Admission.validate_plan_accounted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Admission.validate_plan_accounted

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Admission.validate_plans_accounted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Admission.validate_plans_accounted

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Admission.key_equal_accounted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Admission.key_equal_accounted

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Admission.validate_previous_keys_accounted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Admission.validate_previous_keys_accounted

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Admission.validate_case_accounted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Admission.validate_case_accounted

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Admission.validate_cases_accounted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Admission.validate_cases_accounted

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Admission.validate_route_accounted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Admission.validate_route_accounted

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Admission.validate_routes_accounted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Admission.validate_routes_accounted

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Admission.validate_accounted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Admission.validate_accounted

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Admission.validate_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Admission.validate_sound

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Admission.admit_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Admission.admit_sound

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Admission.admit_accounted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Admission.admit_accounted

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Admission.zero_budget_refuses_before_source_checks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Admission.zero_budget_refuses_before_source_checks

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Admission.different_plan_keys_compare_false' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Admission.different_plan_keys_compare_false

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Admission.unused_route_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Admission.unused_route_source

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Admission.unused_route_normal_refusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Admission.unused_route_normal_refusal

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Admission.validate_captures_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Admission.validate_captures_bounded

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Admission.validate_entries_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Admission.validate_entries_bounded

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Admission.validate_node_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Admission.validate_node_bounded

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Admission.validate_emissions_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Admission.validate_emissions_bounded

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Admission.validate_nodes_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Admission.validate_nodes_bounded

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Admission.validate_level_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Admission.validate_level_bounded

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Admission.validate_levels_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Admission.validate_levels_bounded

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Admission.validate_plan_routes_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Admission.validate_plan_routes_bounded

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Admission.validate_plan_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Admission.validate_plan_bounded

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Admission.validate_plans_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Admission.validate_plans_bounded

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Admission.validate_case_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Admission.validate_case_bounded

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Admission.validate_cases_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Admission.validate_cases_bounded

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Admission.validate_route_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Admission.validate_route_bounded

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Admission.validate_routes_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Admission.validate_routes_bounded

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Admission.validationBound' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Admission.validationBound

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Admission.validationBound_polynomial' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Admission.validationBound_polynomial

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Admission.validate_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Admission.validate_bounded

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Admission.admit_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Admission.admit_bounded

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Admission.admit_polynomial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Admission.admit_polynomial


/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Admission.validate_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Admission.validate_complete

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Admission.admit_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Admission.admit_complete

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Admission.admit_funded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Admission.admit_funded

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Admission.admit_polynomial_funded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Admission.admit_polynomial_funded

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Admission.admit_success_iff_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Admission.admit_success_iff_valid
