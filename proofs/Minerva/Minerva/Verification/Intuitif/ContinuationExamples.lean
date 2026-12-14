import Minerva.Verification.Intuitif.Continuation
import Minerva.Verification.Intuitif.Applicability

/-!
Concrete compositions of the actual consuming adapter and returned observation
record. Finite negation and local offer exhaustion do not certify an open row.
These examples do not verify the handwritten Rust driver or native execution.
-/

namespace Minerva.Verification.Intuitif.ContinuationExamples

open Aeneas Aeneas.Std Result WP intuitif_capture

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

def limits : intuit.error.Limits := ⟨1#usize, 2#usize, 3#usize, 4#usize, 64#usize⟩

def round : continuation.RoundLimits :=
  ⟨limits, limits, ⟨2#usize, 2#usize⟩, { limits with work := 8#usize }, 18#usize⟩

def owner (availability freshness replica : Bool) (state : runtime.State) : runtime.Owner :=
  ⟨Array.make 2#usize [availability, freshness], replica, state⟩

def value (availability freshness replica : Bool) (state : runtime.State) : continuation.Continuation :=
  ⟨owner availability freshness replica state⟩

def snapshot (state : runtime.State) : continuation.Snapshot :=
  ⟨state, Continuation.valuation state, continuation.PREFIXES,
    Std.Array.empty (Option Std.Usize), continuation.NODES,
    continuation.PROBES, continuation.PROFILES⟩

def closure : Slice Bool := ⟨[false], by scalar_tac⟩

def scratch : Slice Bool := ⟨[true, true, true, true], by scalar_tac⟩

def output : Slice Bool := ⟨[false, false, true], by scalar_tac⟩

private def formula : intuit.formula.Formula :=
  ⟨2#usize, ⟨[.Atom 0#usize, .Atom 1#usize, .Or 0#usize 1#usize], by scalar_tac⟩⟩

private def rows : intuit.rows.Rows :=
  ⟨⟨[⟨0#usize, false⟩], by scalar_tac⟩, ⟨[], by simp⟩⟩

private def reachability : intuit.reachability.Reachability :=
  ⟨rows, ⟨1#usize, ⟨[true], by scalar_tac⟩⟩⟩

private def point (state : runtime.State) : intuit.presentation.Presentation :=
  ⟨reachability, 2#usize, Array.to_slice (Continuation.valuation state)⟩

private def subject (state : runtime.State) : intuit.frontier.FrontierQuery :=
  ⟨point state, Intuit.Frontier.Classical.query formula (Array.to_slice (Continuation.valuation state))⟩

private theorem snapshot_run (availability freshness replica : Bool) (state : runtime.State) :
    continuation_snapshot (value availability freshness replica state) = ok (snapshot state) := by
  simp only [continuation_snapshot, continuation.Continuation.snapshot, value, owner,
    runtime.Owner.impl.state, bind_tc_ok]
  rw [show runtime.State.valuation state = ok (Continuation.valuation state)
    from Continuation.valuation_exact state]
  rfl

private theorem snapshot_valid (state : runtime.State) : Continuation.SnapshotValid (snapshot state) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem formula_valid : Intuit.Formula.Valid formula.atoms.val formula.nodes := by
  intro index
  fin_cases index <;> simp [formula, Intuit.Formula.NodeValid]

private theorem rows_valid : Intuit.Rows.Valid rows := by
  refine ⟨?_, rfl, ?_⟩
  · intro index inside
    have zero : index = 0 := by
      change index < 1 at inside
      omega
    subst index
    unfold Intuit.Rows.PrefixAt
    decide
  · intro index inside
    change index < 0 at inside
    omega

private theorem built : Intuit.Reachability.Construction.Built rows rows_valid
    reachability.frame.access reachability := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro source target
  fin_cases source
  fin_cases target
  decide

private theorem input (state : runtime.State) : Intuit.Frontier.Classical.Input formula
    (Array.to_slice (Continuation.valuation state)) := ⟨formula_valid, by decide, rfl⟩

private theorem point_valid (state : runtime.State) : Intuit.Presentation.Valid (point state) :=
  ⟨rows_valid, built, Intuit.Frontier.Classical.model_valid formula _ (input state)⟩

private theorem rows_run : intuit.rows.Rows.new (Array.to_slice continuation.PREFIXES)
    (Array.to_slice (Std.Array.empty (Option Std.Usize))) limits = ok (.Ok rows) := by
  simp only [continuation.PREFIXES, Array.to_slice, Array.make]
  apply (Intuit.Rows.new_eq_ok_iff _ _ _ _).mpr
  exact ⟨rfl, by decide, by decide, rows_valid, by decide⟩

private theorem formula_run : intuit.formula.Formula.new 2#usize
    (Array.to_slice continuation.NODES) limits = ok (.Ok formula) := by
  simp only [continuation.NODES, Array.to_slice, Array.make]
  apply (Intuit.Formula.new_eq_ok_iff _ _ _ _).mpr
  exact ⟨rfl, by decide, by decide, by decide, formula_valid, by decide⟩

private theorem reachability_run :
    ∃ after, intuit.reachability.Rows.reachability rows closure limits = ok (.Ok reachability, after) ∧
      after.val = [true] := by
  have ready : Intuit.Reachability.Construction.Ready rows closure limits :=
    ⟨⟨by decide, by decide, by decide, by decide⟩, by decide⟩
  obtain ⟨⟨answer, after⟩, actual, checked⟩ :=
    Intuit.Reachability.Construction.construct rows rows_valid closure limits
  cases answer with
  | Err refusal => exact False.elim (checked.2.2.1 ready)
  | Ok returned =>
    have returnedBuilt := checked.2.2.2
    have length : after.val.length = 1 := checked.1.1
    have accessLength : returned.frame.access.val.length = 1 := returnedBuilt.shape
    have content : returned.frame.access.val.getD 0 false = true := returnedBuilt.content
      ⟨0, by decide⟩ ⟨0, by decide⟩
    have access : returned.frame.access = reachability.frame.access := by
      apply Subtype.ext
      cases list : returned.frame.access.val with
      | nil => simp [list] at accessLength
      | cons head tail =>
        have tailNil : tail = [] := by simpa [list] using accessLength
        simp only [list, List.getD_cons_zero] at content
        simp [tailNil, content, reachability]
    have same : returned = reachability := by
      cases returned with
      | mk recorded frame =>
        cases frame with
        | mk worlds accessSlice =>
          have records := returnedBuilt.rows
          have worldsSame := returnedBuilt.worlds
          simp only at records worldsSame access
          subst recorded
          subst worlds
          cases access
          rfl
    subst returned
    have afterList : after.val = [true] := by
      have prefixContents := returnedBuilt.storage
      change [true] = after.val.take 1 at prefixContents
      rw [← length, List.take_length] at prefixContents
      exact prefixContents.symm
    exact ⟨after, actual, afterList⟩

private theorem point_run (state : runtime.State) :
    intuit.presentation.Reachability.with_valuation reachability 2#usize
      (Array.to_slice (Continuation.valuation state)) limits = ok (.Ok (point state)) := by
  have ready : Intuit.Model.Ready reachability.frame 2#usize
      (Array.to_slice (Continuation.valuation state)) limits :=
    ⟨by decide, by decide, by decide, by decide, (point_valid state).model,
      by change 4 ≤ 64; decide⟩

  obtain ⟨answer, actual, checked⟩ := Intuit.Presentation.construct reachability rows_valid built
    2#usize (Array.to_slice (Continuation.valuation state)) limits
  cases answer with
  | Err refusal => exact False.elim (checked ready)
  | Ok returned => simpa only [checked.1, point] using actual

private theorem subject_run (state : runtime.State) :
    intuit.frontier.Presentation.frontier_query (point state) formula 0#usize = ok (.Ok (subject state)) := by
  have query : intuit.query.Model.query (Intuit.Presentation.rawModel (point state)) formula 0#usize =
      ok (.Ok (subject state).query) := by
    apply (Intuit.Query.new_eq_ok_iff _ _ _ _).mpr
    exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, by change 0 < 1; decide,
      by change 3 ≤ core.num.Usize.MAX.val; scalar_tac⟩
  rw [intuit.frontier.Presentation.frontier_query, intuit.presentation.Presentation.model]
  simp only [intuit.reachability.Reachability.impl.frame, bind_tc_ok, query]
  rfl

private theorem subject_valid (state : runtime.State) : Intuit.Frontier.Query.Valid (subject state) :=
  (Intuit.Frontier.Query.valid_of_construction (point state) (point_valid state) formula formula_valid
    (by decide) 0#usize (subject state) (subject_run state)).2.2

/-- Canonical current construction is an actual constructor trace without evaluation. -/
theorem construction_run (state : runtime.State) :
    ∃ current after, Applicability.ConstructionContact (snapshot state) closure after limits current := by
  obtain ⟨after, actual, contents⟩ := reachability_run
  exact ⟨subject state, after, rows, reachability, point state, formula,
    rows_run, actual, point_run state, formula_run, subject_run state⟩

private def values (primary replica : Bool) : Slice Bool := ⟨[primary, replica], by scalar_tac⟩

private theorem evaluation_bools (primary replica : Bool) (before : Slice Bool)
    (capacity : 3 ≤ before.val.length) :
    ∃ judgement after,
      intuit.evaluate.Query.evaluate (Intuit.Frontier.Classical.query formula (values primary replica))
        before limits = ok (.Ok judgement, after) ∧
      judgement.query = Intuit.Frontier.Classical.query formula (values primary replica) ∧
      judgement.truth = (if primary || replica then .Forced else .NegationForced) ∧
      Intuit.Preserves before after 0 3 := by
  let accepted : Intuit.Frontier.Classical.Input formula (values primary replica) :=
    ⟨formula_valid, by decide, rfl⟩
  let model := Intuit.Frontier.Classical.model_valid formula (values primary replica) accepted
  let checked := Intuit.Frontier.Classical.query_valid formula (values primary replica) accepted
  have space : Intuit.Evaluation.Capacity
      (Intuit.Frontier.Classical.query formula (values primary replica)) before limits :=
    ⟨by change 1 ≤ 1; decide, by change 2 ≤ 2; decide, by change 3 ≤ 3; decide,
      by change 1 ≤ 4; decide, by change 2 ≤ 4; decide, by change 3 ≤ 4; decide, capacity⟩
  have enough : Intuit.Evaluation.work
      (Intuit.Frontier.Classical.query formula (values primary replica)) model checked ≤ limits.work.val := by
    cases primary <;> cases replica <;> decide
  obtain ⟨⟨answer, after⟩, actual, frame, outcome⟩ := Intuit.Evaluation.run
    (Intuit.Frontier.Classical.query formula (values primary replica)) model checked before limits space
  cases answer with
  | Err refusal => exact False.elim (Nat.not_lt_of_ge enough outcome.2)
  | Ok judgement =>
    have positive := Intuit.Frontier.Classical.forces_iff formula (values primary replica) accepted
    have negative := (Intuit.Model.semantic _ model).evaluate_iff_forces
      (Intuit.Frontier.Classical.formula formula (values primary replica) accepted).neg
      ⟨0, by change 0 < 1; decide⟩
    have positiveValue : Intuit.Frontier.Classical.value formula (values primary replica) accepted =
        (primary || replica) := by cases primary <;> cases replica <;> rfl
    have negativeValue : (Intuit.Model.semantic _ model).evaluate
        (Intuit.Frontier.Classical.formula formula (values primary replica) accepted).neg
        ⟨0, by change 0 < 1; decide⟩ = !(primary || replica) := by cases primary <;> cases replica <;> rfl
    rw [positiveValue] at positive
    rw [negativeValue] at negative
    have negativeAt : (Intuit.Model.semantic _ model).semantic.Forces
        ⟨⟨0, by change 0 < 1; decide⟩⟩ (Intuit.Frontier.Classical.formula formula (values primary replica) accepted).neg ↔
        (primary || replica) = false := by
      simpa only [Bool.not_eq_true'] using negative.symm
    have meaning : Intuit.ForcesTruth (Intuit.Model.semantic _ model).semantic
        ⟨⟨0, by change 0 < 1; decide⟩⟩ (Intuit.Frontier.Classical.formula formula (values primary replica) accepted)
        judgement.truth := outcome.2.2.2
    have truth : judgement.truth = (if primary || replica then .Forced else .NegationForced) := by
      cases classification : judgement.truth with
      | Forced =>
        simp only [classification, Intuit.ForcesTruth] at meaning
        have present := positive.mp meaning
        simp only [present, ite_true]
      | Neither =>
        simp only [classification, Intuit.ForcesTruth] at meaning
        have absent : (primary || replica) = false := Bool.eq_false_iff.mpr
          (fun present => meaning.1 (positive.mpr present))
        exact False.elim (meaning.2 (negativeAt.mpr absent))
      | NegationForced =>
        simp only [classification, Intuit.ForcesTruth] at meaning
        have absent := negativeAt.mp meaning
        simp only [absent, Bool.false_eq_true, ite_false]
    exact ⟨judgement, after, actual, outcome.1, truth, frame⟩

private theorem evaluation_run (state : runtime.State) (before : Slice Bool)
    (capacity : 3 ≤ before.val.length) :
    ∃ judgement after, intuit.evaluate.Query.evaluate (subject state).query before limits =
      ok (.Ok judgement, after) ∧ judgement.query = (subject state).query ∧
      judgement.truth = (if state.primary.getD false || state.replica.getD false then
        .Forced else .NegationForced) ∧ Intuit.Preserves before after 0 3 :=
  evaluation_bools (state.primary.getD false) (state.replica.getD false) before capacity

private def probes (state : runtime.State) : Slice intuitif.catalog.Probe :=
  ⟨Continuation.offeredProbes state, by
    cases p : state.primary <;> cases r : state.replica <;>
      simp [Continuation.offeredProbes, p, r] <;> scalar_tac⟩

private def catalog (state : runtime.State) : intuitif.catalog.Catalog :=
  ⟨subject state, probes state, Array.to_slice continuation.PROFILES⟩

private theorem catalog_valid (state : runtime.State) : Admission.Valid (catalog state) := by
  intro index
  have inside := index.isLt
  cases p : state.primary <;> cases r : state.replica <;>
    simp only [catalog, probes, Continuation.offeredProbes, p, r, Option.isNone_none,
      Option.isNone_some, ite_true, Bool.false_eq_true, ite_false, List.append_nil,
      List.nil_append, List.length_append, List.length_cons, List.length_nil] at inside
  · have positions : index.val = 0 ∨ index.val = 1 := by omega
    rcases positions with pos | pos <;> simp [Admission.HeaderValid, catalog, probes, Continuation.offeredProbes,
      p, r, continuation.PROFILES, Array.to_slice, Array.make, subject, point, reachability, formula, pos]
  · have pos : index.val = 0 := by omega
    simp [Admission.HeaderValid, catalog, probes, Continuation.offeredProbes,
      p, r, continuation.PROFILES, Array.to_slice, Array.make, subject, point, reachability, formula, pos]
  · have pos : index.val = 0 := by omega
    simp [Admission.HeaderValid, catalog, probes, Continuation.offeredProbes,
      p, r, continuation.PROFILES, Array.to_slice, Array.make, subject, point, reachability, formula, pos]
  · omega

private theorem catalog_run (state : runtime.State) :
    intuitif.catalog.Catalog.new (subject state) (probes state) (Array.to_slice continuation.PROFILES)
      round.admission = ok (.Ok (catalog state)) := by
  obtain ⟨answer, actual, checked⟩ := Admission.run (subject state) (probes state)
    (Array.to_slice continuation.PROFILES) round.admission
  change intuitif.catalog.Catalog.new _ _ _ _ = _ at actual
  have count : (probes state).val.length ≤ 2 := by
    cases p : state.primary <;> cases r : state.replica <;>
      simp [probes, Continuation.offeredProbes, p, r]
  cases answer with
  | Err refusal => exact False.elim (checked ⟨count, count, catalog_valid state⟩)
  | Ok returned => simpa only [checked.1, catalog] using actual

private theorem probe_slice (start stop : Std.Usize) (ordered : start.val ≤ stop.val) (bound : stop.val ≤ 2) :
    ∃ returned, core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeUsizeSlice intuitif.catalog.Probe))
      continuation.PROBES ⟨start, stop⟩ = ok returned ∧
      returned.val = continuation.PROBES.val.slice start.val stop.val := by
  rw [Array.index_SliceIndexRangeUsizeSlice]
  obtain ⟨returned, actual, contents, _⟩ := spec_imp_exists
    (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
      (s := Array.to_slice continuation.PROBES) ⟨start, stop⟩ ordered (by simpa using bound))
  exact ⟨returned, actual, contents⟩

private theorem probes_run (state : runtime.State)
    (available : state.primary = none ∨ state.replica = none) :
    (match state.primary with
    | none => match state.replica with
      | none => core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeUsizeSlice intuitif.catalog.Probe))
          continuation.PROBES ⟨0#usize, 2#usize⟩
      | some _ => core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeUsizeSlice intuitif.catalog.Probe))
          continuation.PROBES ⟨0#usize, 1#usize⟩
    | some _ => core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeUsizeSlice intuitif.catalog.Probe))
          continuation.PROBES ⟨1#usize, 2#usize⟩) = ok (probes state)
    := by
  cases p : state.primary <;> cases r : state.replica
  all_goals try (simp only [p, r, reduceCtorEq, or_self] at available)
  case none.none =>
    obtain ⟨returned, actual, contents⟩ := probe_slice 0#usize 2#usize (by decide) (by decide)
    have same : returned = probes state := by
      apply Subtype.ext
      rw [contents]
      simp [probes, Continuation.offeredProbes, p, r, continuation.PROBES, Array.make, List.slice]
    simpa only [same] using actual
  case none.some =>
    obtain ⟨returned, actual, contents⟩ := probe_slice 0#usize 1#usize (by decide) (by decide)
    have same : returned = probes state := by
      apply Subtype.ext
      rw [contents]
      simp [probes, Continuation.offeredProbes, p, r, continuation.PROBES, Array.make, List.slice]
    simpa only [same] using actual
  case some.none =>
    obtain ⟨returned, actual, contents⟩ := probe_slice 1#usize 2#usize (by decide) (by decide)
    have same : returned = probes state := by
      apply Subtype.ext
      rw [contents]
      simp [probes, Continuation.offeredProbes, p, r, continuation.PROBES, Array.make, List.slice]
    simpa only [same] using actual

private def prepared (availability freshness replica : Bool) (state : runtime.State)
    (judgement : intuit.evaluate.Judgement) : continuation.Prepared :=
  ⟨value availability freshness replica state, snapshot state, judgement,
    Continuation.preparationUsage round 4#usize true true, Continuation.firstAction state,
    ⟨catalog state, round.checker, round.search_work, ⟨0#usize, 0#usize⟩⟩⟩

private def preparationOutcome (availability freshness replica : Bool) (state : runtime.State)
    (judgement : intuit.evaluate.Judgement) : continuation.PrepareOutcome :=
  match judgement.truth with
  | .Forced => .Forced (value availability freshness replica state) judgement
      (Continuation.preparationUsage round 4#usize true false)
  | _ => match state.primary, state.replica with
    | some _, some _ => .NoOffers (value availability freshness replica state) judgement
        (Continuation.preparationUsage round 4#usize true false)
    | _, _ => .Ready (prepared availability freshness replica state judgement)

private theorem prepare_success (availability freshness replica : Bool) (state : runtime.State)
    (before : Slice Bool) (capacity : 3 ≤ before.val.length) :
    ∃ judgement afterClosure afterScratch,
      continuation_prepare (value availability freshness replica state) (snapshot state)
        closure before round =
        ok (preparationOutcome availability freshness replica state judgement, afterClosure, afterScratch) ∧
      judgement.query = (subject state).query ∧
      judgement.truth = (if state.primary.getD false || state.replica.getD false then
        .Forced else .NegationForced) ∧
      afterClosure.val = [true] ∧ Intuit.Preserves before afterScratch 0 3 := by
  obtain ⟨afterClosure, closureRun, closureContents⟩ := reachability_run
  obtain ⟨judgement, afterScratch, evaluation, query, truth, frame⟩ := evaluation_run state before capacity
  refine ⟨judgement, afterClosure, afterScratch, ?_, query, truth, closureContents, frame⟩
  have matching : continuation.Snapshot.matches (snapshot state) state = ok true :=
    (Continuation.matches_exact _ _).mpr rfl
  unfold continuation_prepare continuation.Continuation.prepare
  simp only [value, owner, runtime.Owner.impl.state, bind_tc_ok]
  rw [matching]
  simp only [bind_tc_ok, ite_true, snapshot, lift, round]
  rw [rows_run]
  simp only [bind_tc_ok]
  rw [closureRun]
  simp only [bind_tc_ok, uncurry]
  rw [point_run]
  simp only [bind_tc_ok]
  rw [formula_run]
  simp only [bind_tc_ok]
  rw [subject_run]
  simp only [bind_tc_ok, intuit.frontier.FrontierQuery.impl.query]
  rw [evaluation]
  simp only [bind_tc_ok, uncurry]
  by_cases forced : judgement.truth = .Forced
  · simp only [intuit.evaluate.Judgement.is_forced, forced, ite_true, bind_tc_ok,
      preparationOutcome, Continuation.preparationUsage, round, value, owner]
    rfl
  · have notForced : intuit.evaluate.Judgement.is_forced judgement = ok false := by
      cases classified : judgement.truth <;> simp_all [intuit.evaluate.Judgement.is_forced]
    have notForcedOutcome : preparationOutcome availability freshness replica state judgement =
        match state.primary, state.replica with
        | some _, some _ => .NoOffers (value availability freshness replica state) judgement
            (Continuation.preparationUsage round 4#usize true false)
        | _, _ => .Ready (prepared availability freshness replica state judgement) := by
      cases classified : judgement.truth <;> simp_all [preparationOutcome]
    rw [notForcedOutcome]
    simp only [notForced, bind_tc_ok, Bool.false_eq_true, ite_false]
    cases p : state.primary <;> cases r : state.replica
    all_goals try rfl
    all_goals
      have available : state.primary = none ∨ state.replica = none := by simp [p, r]
      have probeRun := probes_run state available
      simp only [p, r] at probeRun
      rw [probeRun]
      simp only [bind_tc_ok]
      rw [show intuitif.catalog.Catalog.new (subject state) (probes state)
        (Array.to_slice continuation.PROFILES) ⟨2#usize, 2#usize⟩ = ok (.Ok (catalog state))
        from catalog_run state]
      simp only [bind_tc_ok, intuitif.select.Catalog.search, prepared,
        Continuation.preparationUsage, round, Continuation.firstAction, p,
        Option.isNone_none, Option.isNone_some, ite_true, Bool.false_eq_true,
        ite_false, value, owner, snapshot]

private theorem prepare_ready (availability freshness replica : Bool) (state : runtime.State)
    (before : Slice Bool) (capacity : 3 ≤ before.val.length)
    (available : state.primary = none ∨ state.replica = none)
    (negative : (state.primary.getD false || state.replica.getD false) = false) :
    ∃ judgement afterClosure afterScratch,
      continuation_prepare (value availability freshness replica state) (snapshot state)
        closure before round =
        ok (.Ready (prepared availability freshness replica state judgement), afterClosure, afterScratch) ∧
      judgement.query = (subject state).query ∧ judgement.truth = .NegationForced ∧
      Continuation.PreparedValid (prepared availability freshness replica state judgement) ∧
      Intuit.Preserves before afterScratch 0 3 := by
  obtain ⟨judgement, afterClosure, afterScratch, actual, query, truth, _, frame⟩ :=
    prepare_success availability freshness replica state before capacity
  have classified : judgement.truth = .NegationForced := by
    simpa only [negative, Bool.false_eq_true, ite_false] using truth
  have ready : preparationOutcome availability freshness replica state judgement =
      .Ready (prepared availability freshness replica state judgement) := by
    simp only [preparationOutcome, classified]
    cases p : state.primary <;> cases r : state.replica <;> simp_all
  rw [ready] at actual
  have checked := Continuation.prepare_checked _ _ (snapshot_valid state) closure before
    afterClosure afterScratch round _ actual
  exact ⟨judgement, afterClosure, afterScratch, actual, query, classified, checked.2.2.2.2.1, frame⟩

private theorem prepare_forced (availability freshness replica : Bool) (state : runtime.State)
    (before : Slice Bool) (capacity : 3 ≤ before.val.length)
    (positive : (state.primary.getD false || state.replica.getD false) = true) :
    ∃ judgement afterClosure afterScratch,
      continuation_prepare (value availability freshness replica state) (snapshot state)
        closure before round = ok (.Forced (value availability freshness replica state) judgement
          (Continuation.preparationUsage round 4#usize true false), afterClosure, afterScratch) ∧
      judgement.query = (subject state).query ∧ judgement.truth = .Forced := by
  obtain ⟨judgement, afterClosure, afterScratch, actual, query, truth, _, _⟩ :=
    prepare_success availability freshness replica state before capacity
  have forced : judgement.truth = .Forced := by simpa only [positive, ite_true] using truth
  exact ⟨judgement, afterClosure, afterScratch,
    by simpa only [preparationOutcome, forced, ite_true] using actual, query, forced⟩

private theorem prepare_nooffers (availability freshness replica : Bool)
    (before : Slice Bool) (capacity : 3 ≤ before.val.length) :
    ∃ judgement afterClosure afterScratch,
      continuation_prepare (value availability freshness replica ⟨some false, some false⟩)
        (snapshot ⟨some false, some false⟩) closure before round =
        ok (.NoOffers (value availability freshness replica ⟨some false, some false⟩) judgement
          (Continuation.preparationUsage round 4#usize true false), afterClosure, afterScratch) ∧
      judgement.query = (subject ⟨some false, some false⟩).query ∧ judgement.truth = .NegationForced := by
  obtain ⟨judgement, afterClosure, afterScratch, actual, query, truth, _, _⟩ :=
    prepare_success availability freshness replica ⟨some false, some false⟩ before capacity
  have negative : judgement.truth = .NegationForced := truth
  exact ⟨judgement, afterClosure, afterScratch,
    by simpa only [preparationOutcome, negative, reduceCtorEq, ite_false] using actual, query, negative⟩

private def localState (seen : Bool) : runtime.State :=
  ⟨if seen then some false else none, none⟩

private def firstProfile (seen : Bool) : Slice Bool :=
  if seen then values false true else values true false

private theorem first_profile (seen : Bool) :
    Selection.ProfileAt (catalog (localState seen)) 0 (firstProfile seen) := by
  cases seen <;> simp [Selection.ProfileAt, Selection.entry, catalog, probes,
    Continuation.offeredProbes, localState, firstProfile, values, subject, formula,
    continuation.PROFILES, Array.to_slice, Array.make, List.slice]

private theorem checker_ready (seen : Bool) (before : Slice Bool) (capacity : 3 ≤ before.val.length) :
    Intuit.Frontier.Check.Ready (subject (localState seen)) 0#usize (firstProfile seen) before round.checker := by
  have accepted : Intuit.Frontier.Classical.Input formula (firstProfile seen) :=
    ⟨formula_valid, by decide, by cases seen <;> rfl⟩
  have profile : Intuit.Frontier.CheckedProfile.At (subject (localState seen)) 0#usize (firstProfile seen) := by
    refine ⟨rfl, ?_, ?_⟩
    · intro atom inside
      have positions : atom = 0 ∨ atom = 1 := by change atom < 2 at inside; omega
      rcases positions with rfl | rfl <;> cases seen <;>
        unfold Intuit.Frontier.Scan.AtomAt <;> decide
    · intro impossible
      have pending : Intuit.Frontier.CheckedProfile.pending (subject (localState seen)) 0#usize = true := rfl
      rw [pending] at impossible
      cases impossible
  refine ⟨⟨by change 1 ≤ 1; decide, by change 2 ≤ 2; decide,
    by change 3 ≤ 3; decide, by change 1 ≤ 4; decide, by change 2 ≤ 4; decide,
    by change 0 ≤ 4; decide, by change 3 ≤ 4; decide, capacity⟩,
    accepted, by change 0 < 1; decide, profile, ?_, ?_⟩
  · cases seen <;> rfl
  · cases seen <;> change 8 ≤ 8 <;> decide

private theorem selected_search (availability freshness replica seen : Bool)
    (judgement : intuit.evaluate.Judgement) (before : Slice Bool) (capacity : 3 ≤ before.val.length)
    (valid : Continuation.PreparedValid (prepared availability freshness replica (localState seen) judgement)) :
    ∃ selected after,
      intuitif_capture.step (prepared availability freshness replica (localState seen) judgement).search before =
        ok (.Ok (.Selected selected), after) ∧
      selected.index = 0#usize ∧ selected.witness.values = firstProfile seen ∧
      selected.usage = ⟨1#usize, 9#usize⟩ ∧
      Intuit.Preserves before after 0 3 := by
  let current := prepared availability freshness replica (localState seen) judgement
  obtain ⟨witness, acceptedScratch, accepted⟩ :=
    (Intuit.Frontier.Check.accepts_iff (subject (localState seen)) (subject_valid _)
      0#usize (firstProfile seen) before round.checker).mpr (checker_ready seen before capacity)
  have contactValue {answer : core.result.Result (Option intuit.frontier.FrontierWitness) intuit.error.Error}
      {after : Slice Bool} (contact : Selection.Contact current.search before after answer) :
      answer = .Ok (some witness) := by
    obtain ⟨offered, profile, checked⟩ := contact
    have same : offered = firstProfile seen := Subtype.ext (profile.trans (first_profile seen).symm)
    subst offered
    have source : (Selection.entry current.search.catalog current.search.usage.attempts.val).source = 0#usize := by
      cases seen <;> rfl
    rw [source] at checked
    change intuit.frontier.FrontierQuery.check (subject (localState seen)) 0#usize
      (firstProfile seen) before round.checker = ok (answer, after) at checked
    exact congrArg Prod.fst (Result.ok.inj (checked.symm.trans accepted))
  have nonempty : 0 < current.search.catalog.probes.val.length := by
    cases seen
    · change 0 < 2
      decide
    · change 0 < 1
      decide
  obtain ⟨⟨answer, after⟩, actual, checked⟩ := Selection.step_run current.search valid.search before
  cases answer with
  | Err failure =>
    cases failure with
    | Refused index cause usage =>
      obtain ⟨_, _, _, alternatives⟩ := checked.2
      rcases alternatives with ⟨_, overflow⟩ | ⟨_, _, short⟩
      · change Usize.max < 9 at overflow
        have bounded : 9 ≤ Usize.max := by scalar_tac
        omega
      · change 18 - 0 < 9 at short
        omega
    | Checker index error usage =>
      have impossible := contactValue checked.2.2.2
      cases impossible
  | Ok result =>
    cases result with
    | Continue next =>
      have impossible := contactValue checked.2.2.2.2.2.2.2
      cases impossible
    | NoMatch usage =>
      rcases checked.2.2.2.2 with stopped | advanced
      · have empty := stopped.2.1
        change 0 = current.search.catalog.probes.val.length at empty
        omega
      · have impossible := contactValue advanced.2
        cases impossible
    | Selected selected =>
      have selectedFacts := Contract.selected_contract current.search valid.search before after selected actual
      have index : selected.index = 0#usize := selectedFacts.index
      have profile : selected.witness.values = firstProfile seen := by
        apply Subtype.ext
        have bound := selectedFacts.profile
        rw [selectedFacts.catalog, index] at bound
        exact bound.trans (first_profile seen).symm
      have usage : selected.usage = ⟨1#usize, 9#usize⟩ := by
        have charged := selectedFacts.charged
        cases usageEq : selected.usage with
        | mk attempts reserved =>
          simp only [Selection.Charged, usageEq] at charged
          have attemptsEq : attempts.val = 0 + 1 := charged.1
          have reservedEq : reserved.val = 0 + 9 := charged.2.1
          congr 1 <;> scalar_tac
      exact ⟨selected, after, actual, index, profile, usage, selectedFacts.scratch_frame⟩

private theorem selected_round (availability freshness replica seen : Bool)
    (judgement : intuit.evaluate.Judgement) (before : Slice Bool) (capacity : 3 ≤ before.val.length)
    (valid : Continuation.PreparedValid (prepared availability freshness replica (localState seen) judgement)) :
    ∃ pending after,
      prepared_step (prepared availability freshness replica (localState seen) judgement) before =
        ok (.Selected pending, after) ∧
      pending.retained = value availability freshness replica (localState seen) ∧
      pending.snapshot = snapshot (localState seen) ∧ pending.judgement = judgement ∧
      pending.action = (if seen then .Replica else .Primary) ∧
      pending.selection.index = 0#usize ∧ pending.selection.witness.values = firstProfile seen ∧
      pending.selection.usage = ⟨1#usize, 9#usize⟩ ∧
      Continuation.PendingValid pending ∧ Intuit.Preserves before after 0 3 := by
  obtain ⟨selected, after, actual, index, profile, usage, frame⟩ :=
    selected_search availability freshness replica seen judgement before capacity valid
  have step : prepared_step (prepared availability freshness replica (localState seen) judgement) before =
      ok (.Selected ⟨value availability freshness replica (localState seen), snapshot (localState seen),
        judgement, Continuation.preparationUsage round 4#usize true true, selected,
        if seen then .Replica else .Primary⟩, after) := by
    unfold prepared_step continuation.Prepared.step
    rw [show intuitif.select.Search.step _ before = ok (.Ok (.Selected selected), after) from actual]
    cases seen <;>
      simp [bind_tc_ok, uncurry, prepared, Continuation.firstAction, localState,
        intuitif.select.Selection.impl.index, index]
  have checked := Continuation.probe_checked _ valid before after _ step
  exact ⟨_, after, step, rfl, rfl, rfl, rfl, index, profile, usage, checked.2.2.2.2.2.1, frame⟩

structure CheckedRound (availability freshness replica : Bool) (state : runtime.State) (before : Slice Bool) where
  prepared : continuation.Prepared
  preparedClosure : Slice Bool
  preparedScratch : Slice Bool
  pending : continuation.Pending
  selectedScratch : Slice Bool
  snapshot_run : continuation_snapshot (value availability freshness replica state) = ok (snapshot state)
  prepare_run : continuation_prepare (value availability freshness replica state) (snapshot state)
    closure before round = ok (.Ready prepared, preparedClosure, preparedScratch)
  prepared_valid : Continuation.PreparedValid prepared
  finite_negative : prepared.judgement.truth = .NegationForced
  probe_run : prepared_step prepared preparedScratch = ok (.Selected pending, selectedScratch)
  retained : pending.retained = value availability freshness replica state
  snapshot_same : pending.snapshot = snapshot state
  judgement_same : pending.judgement = prepared.judgement
  action : pending.action = Continuation.firstAction state
  index : pending.selection.index = 0#usize
  profile : pending.selection.witness.values.val =
    (if state.primary.isNone then [true, false] else [false, true])
  charged : pending.selection.usage = ⟨1#usize, 9#usize⟩
  valid : Continuation.PendingValid pending
  query_binding : pending.judgement.query.model.values = Array.to_slice (Continuation.valuation state)
  witness_binding : pending.selection.witness.subject.query.model.values = Array.to_slice (Continuation.valuation state)
  row_open : (pending.snapshot.prefixes.val.getD 0 ⟨0#usize, false⟩).exhausted = false
  frame : Intuit.Preserves before selectedScratch 0 3

private theorem checked_round (availability freshness replica seen : Bool) (before : Slice Bool)
    (capacity : 3 ≤ before.val.length) :
    Nonempty (CheckedRound availability freshness replica (localState seen) before) := by
  have available : (localState seen).primary = none ∨ (localState seen).replica = none := Or.inr rfl
  have negative : ((localState seen).primary.getD false || (localState seen).replica.getD false) = false :=
    by cases seen <;> rfl
  obtain ⟨judgement, afterClosure, afterScratch, preparation, query, truth, preparedValid, preparationFrame⟩ :=
    prepare_ready availability freshness replica (localState seen) before capacity available negative
  have nextCapacity : 3 ≤ afterScratch.val.length := by rw [preparationFrame.1]; exact capacity
  obtain ⟨pending, selectedScratch, selection, retained, snapshotSame, judgementSame,
      action, index, profile, usage, pendingValid, selectionFrame⟩ :=
    selected_round availability freshness replica seen judgement afterScratch nextCapacity preparedValid
  have valuesBound : pending.judgement.query.model.values = Array.to_slice (Continuation.valuation (localState seen)) := by
    rw [pendingValid.query, pendingValid.bound.values, snapshotSame]
    rfl
  have witnessBound : pending.selection.witness.subject.query.model.values =
      Array.to_slice (Continuation.valuation (localState seen)) := by
    rw [pendingValid.subject, pendingValid.bound.values, snapshotSame]
    rfl
  refine ⟨⟨_, afterClosure, afterScratch, pending, selectedScratch, snapshot_run _ _ _ _, preparation,
    preparedValid, truth, selection, retained, snapshotSame, judgementSame, ?_, index, ?_, usage,
    pendingValid, valuesBound, witnessBound, ?_, Intuit.preserves_trans preparationFrame selectionFrame⟩⟩
  · cases seen <;> simpa [Continuation.firstAction, localState] using action
  · rw [profile]
    cases seen <;> rfl
  · rw [snapshotSame]
    simp [snapshot, continuation.PREFIXES, Array.make]

private def history (pending : continuation.Pending) (state : runtime.State) : continuation.History :=
  ⟨pending.snapshot, pending.judgement, pending.usage, pending.selection, pending.action, state⟩

private theorem primary_observe (availability freshness replica : Bool) (pending : continuation.Pending)
    (before : Slice Bool) (capacity : 2 ≤ before.val.length)
    (retained : pending.retained = value availability freshness replica ⟨none, none⟩)
    (action : pending.action = .Primary) :
    pending_observe pending before =
      ok (.Observed (value availability freshness replica ⟨some (availability && freshness), none⟩)
        ⟨.Primary, availability && freshness⟩
        (history pending ⟨some (availability && freshness), none⟩),
        (before.setAtNat 0 availability).setAtNat 1 freshness) := by
  unfold pending_observe continuation.Pending.observe
  rw [retained, action]
  simp only [value]
  rw [show runtime.Owner.observe (owner availability freshness replica ⟨none, none⟩) .Primary before = _
    from Runtime.primary _ _ capacity]
  simp only [bind_tc_ok, runtime.Owner.impl.state, continuation.Continuation.new,
    owner, Runtime.primaryValue, Array.make, List.getD_cons_zero, List.getD_cons_succ, uncurry]
  simp only [history, action]

private theorem replica_observe (availability freshness replica : Bool) (pending : continuation.Pending)
    (before : Slice Bool) (capacity : 1 ≤ before.val.length)
    (retained : pending.retained = value availability freshness replica ⟨some false, none⟩)
    (action : pending.action = .Replica) :
    pending_observe pending before =
      ok (.Observed (value availability freshness replica ⟨some false, some replica⟩) ⟨.Replica, replica⟩
        (history pending ⟨some false, some replica⟩), before.setAtNat 0 replica) := by
  unfold pending_observe continuation.Pending.observe
  rw [retained, action]
  simp only [value]
  rw [show runtime.Owner.observe (owner availability freshness replica ⟨some false, none⟩) .Replica before = _
    from Runtime.replica _ _ capacity]
  simp only [bind_tc_ok, runtime.Owner.impl.state, continuation.Continuation.new, owner, history, action, uncurry]

structure PrimaryRun (availability freshness replica : Bool) where
  checked : CheckedRound availability freshness replica ⟨none, none⟩ scratch
  history : continuation.History
  observedOutput : Slice Bool
  owner_new : runtime_new (Array.make 2#usize [availability, freshness]) replica =
    ok (owner availability freshness replica ⟨none, none⟩)
  continuation_new : intuitif_capture.continuation_new (owner availability freshness replica ⟨none, none⟩) =
    ok (value availability freshness replica ⟨none, none⟩)
  observe_run : pending_observe checked.pending output =
    ok (.Observed (value availability freshness replica ⟨some (availability && freshness), none⟩)
      ⟨.Primary, availability && freshness⟩ history, observedOutput)
  output_values : observedOutput.val = [availability, freshness, true]
  receipt_valid : runtime_validate ⟨.Primary, availability && freshness⟩
    ⟨some (availability && freshness), none⟩ = ok true
  history_snapshot : history.snapshot = snapshot ⟨none, none⟩
  history_judgement : history.judgement = checked.pending.judgement
  history_selection : history.selection = checked.pending.selection
  history_after : history.after = ⟨some (availability && freshness), none⟩
  history_binding : history.selection.witness.subject.query.model.values =
    Array.to_slice (snapshot ⟨none, none⟩).values
  decreased : Continuation.remaining ⟨some (availability && freshness), none⟩ + 1 =
    Continuation.remaining ⟨none, none⟩

theorem primary_run (availability freshness replica : Bool) : Nonempty (PrimaryRun availability freshness replica) := by
  obtain ⟨checked⟩ := checked_round availability freshness replica false scratch (by decide)
  have action : checked.pending.action = .Primary := checked.action
  have observed := primary_observe availability freshness replica checked.pending output
    (by decide) checked.retained action
  refine ⟨⟨checked, _, _, rfl, rfl, observed, rfl, ?_, checked.snapshot_same, rfl, rfl, rfl,
    checked.witness_binding, ?_⟩⟩
  · exact (Runtime.validate_exact _ _).mpr rfl
  · simpa [checked.retained, value, owner, localState] using
      Continuation.observed_decrease _ _ _ _ _ _ checked.valid.eligible observed

structure ReplicaRun (availability freshness replica : Bool) (before : Slice Bool) where
  checked : CheckedRound availability freshness replica ⟨some false, none⟩ before
  history : continuation.History
  observedOutput : Slice Bool
  observe_run : pending_observe checked.pending output =
    ok (.Observed (value availability freshness replica ⟨some false, some replica⟩)
      ⟨.Replica, replica⟩ history, observedOutput)
  output_values : observedOutput.val = [replica, false, true]
  receipt_valid : runtime_validate ⟨.Replica, replica⟩ ⟨some false, some replica⟩ = ok true
  history_snapshot : history.snapshot = snapshot ⟨some false, none⟩
  history_judgement : history.judgement = checked.pending.judgement
  history_selection : history.selection = checked.pending.selection
  history_after : history.after = ⟨some false, some replica⟩
  history_binding : history.selection.witness.subject.query.model.values =
    Array.to_slice (snapshot ⟨some false, none⟩).values
  decreased : Continuation.remaining ⟨some false, some replica⟩ + 1 =
    Continuation.remaining ⟨some false, none⟩

theorem replica_run (availability freshness replica : Bool) (before : Slice Bool)
    (capacity : 3 ≤ before.val.length) : Nonempty (ReplicaRun availability freshness replica before) := by
  obtain ⟨checked⟩ := checked_round availability freshness replica true before capacity
  have action : checked.pending.action = .Replica := checked.action
  have observed := replica_observe availability freshness replica checked.pending output
    (by decide) checked.retained action
  refine ⟨⟨checked, _, _, observed, rfl, ?_, checked.snapshot_same, rfl, rfl, rfl,
    checked.witness_binding, ?_⟩⟩
  · exact (Runtime.validate_exact _ _).mpr rfl
  · simpa [checked.retained, value, owner, localState] using
      Continuation.observed_decrease _ _ _ _ _ _ checked.valid.eligible observed

private theorem none_some_false_ne : (⟨none, none⟩ : runtime.State) ≠ ⟨some false, none⟩ := by
  intro same
  have samePrimary := congrArg runtime.State.primary same
  cases samePrimary

/-- The second offer is checked against the full record returned by the first read. -/
theorem false_primary_true_replica (availability freshness : Bool)
    (negative : (availability && freshness) = false) :
    ∃ first : PrimaryRun availability freshness true,
      ∃ second : ReplicaRun availability freshness true first.checked.selectedScratch,
        ∃ judgement afterClosure afterScratch,
          pending_observe first.checked.pending output =
            ok (.Observed (value availability freshness true ⟨some false, none⟩)
              ⟨.Primary, false⟩ first.history, first.observedOutput) ∧
          first.history.after = second.checked.pending.snapshot.state ∧
          first.history.snapshot.state ≠ second.checked.pending.snapshot.state ∧
          first.history.snapshot.values = second.checked.pending.snapshot.values ∧
          second.checked.pending.action = .Replica ∧
          second.checked.pending.selection.catalog.probes.val = [⟨0#usize, 2#usize⟩] ∧
          second.checked.pending.selection.witness.values.val = [false, true] ∧
          continuation_snapshot (value availability freshness true ⟨some false, some true⟩) =
            ok (snapshot ⟨some false, some true⟩) ∧
          continuation_prepare (value availability freshness true ⟨some false, some true⟩)
            (snapshot ⟨some false, some true⟩) closure second.checked.selectedScratch round =
            ok (.Forced (value availability freshness true ⟨some false, some true⟩) judgement
              ⟨4#usize, 64#usize, some 64#usize, none⟩, afterClosure, afterScratch) ∧
          judgement.truth = .Forced ∧
          judgement.query.model.values = Array.to_slice (snapshot ⟨some false, some true⟩).values := by
  obtain ⟨first⟩ := primary_run availability freshness true
  have firstCapacity : 3 ≤ first.checked.selectedScratch.val.length := by
    rw [first.checked.frame.1]
    decide
  obtain ⟨second⟩ := replica_run availability freshness true first.checked.selectedScratch firstCapacity
  have secondCapacity : 3 ≤ second.checked.selectedScratch.val.length := by
    rw [second.checked.frame.1]
    exact firstCapacity
  obtain ⟨judgement, afterClosure, afterScratch, forced, query, truth⟩ :=
    prepare_forced availability freshness true ⟨some false, some true⟩ second.checked.selectedScratch
      secondCapacity rfl
  refine ⟨first, second, judgement, afterClosure, afterScratch,
    by simpa only [negative] using first.observe_run, ?_, ?_, ?_, second.checked.action, ?_,
    second.checked.profile, snapshot_run _ _ _ _, forced, truth, ?_⟩
  · rw [first.history_after, negative, second.checked.snapshot_same]
    rfl
  · rw [first.history_snapshot, second.checked.snapshot_same]
    exact none_some_false_ne
  · rw [first.history_snapshot, second.checked.snapshot_same]
    rfl
  · simpa [second.checked.retained, value, owner, Continuation.offeredProbes] using second.checked.valid.offers
  · rw [query]
    rfl

theorem primary_true_forced (availability freshness replica : Bool)
    (positive : (availability && freshness) = true) :
    ∃ first : PrimaryRun availability freshness replica,
      ∃ judgement afterClosure afterScratch,
        pending_observe first.checked.pending output =
          ok (.Observed (value availability freshness replica ⟨some true, none⟩)
            ⟨.Primary, true⟩ first.history, first.observedOutput) ∧
        continuation_snapshot (value availability freshness replica ⟨some true, none⟩) =
          ok (snapshot ⟨some true, none⟩) ∧
        continuation_prepare (value availability freshness replica ⟨some true, none⟩)
          (snapshot ⟨some true, none⟩) closure first.checked.selectedScratch round =
          ok (.Forced (value availability freshness replica ⟨some true, none⟩) judgement
            ⟨4#usize, 64#usize, some 64#usize, none⟩, afterClosure, afterScratch) ∧
        judgement.truth = .Forced ∧ judgement.query.model.values.val = [true, false] ∧
        (value availability freshness replica ⟨some true, none⟩).owner.state.replica = none := by
  obtain ⟨first⟩ := primary_run availability freshness replica
  have capacity : 3 ≤ first.checked.selectedScratch.val.length := by rw [first.checked.frame.1]; decide
  obtain ⟨judgement, afterClosure, afterScratch, forced, query, truth⟩ :=
    prepare_forced availability freshness replica ⟨some true, none⟩ first.checked.selectedScratch capacity rfl
  refine ⟨first, judgement, afterClosure, afterScratch,
    by simpa only [positive] using first.observe_run, snapshot_run _ _ _ _, forced, truth, ?_, rfl⟩
  rw [query]
  rfl

/-- NegationForced here concerns the returned one-world model; its row remains open. -/
theorem both_false_nooffers (availability freshness : Bool)
    (negative : (availability && freshness) = false) :
    ∃ first : PrimaryRun availability freshness false,
      ∃ second : ReplicaRun availability freshness false first.checked.selectedScratch,
        ∃ judgement afterClosure afterScratch,
          pending_observe first.checked.pending output =
            ok (.Observed (value availability freshness false ⟨some false, none⟩)
              ⟨.Primary, false⟩ first.history, first.observedOutput) ∧
          first.history.after = second.checked.pending.snapshot.state ∧
          continuation_snapshot (value availability freshness false ⟨some false, some false⟩) =
            ok (snapshot ⟨some false, some false⟩) ∧
          continuation_prepare (value availability freshness false ⟨some false, some false⟩)
            (snapshot ⟨some false, some false⟩) closure second.checked.selectedScratch round =
            ok (.NoOffers (value availability freshness false ⟨some false, some false⟩) judgement
              ⟨4#usize, 64#usize, some 64#usize, none⟩, afterClosure, afterScratch) ∧
          judgement.truth = .NegationForced ∧ judgement.query.model.frame.worlds = 1#usize ∧
          judgement.query.model.frame.access.val = [true] ∧ judgement.query.model.values.val = [false, false] ∧
          (snapshot ⟨some false, some false⟩).prefixes.val = [⟨0#usize, false⟩] ∧
          Continuation.offeredProbes ⟨some false, some false⟩ = [] := by
  obtain ⟨first⟩ := primary_run availability freshness false
  have firstCapacity : 3 ≤ first.checked.selectedScratch.val.length := by rw [first.checked.frame.1]; decide
  obtain ⟨second⟩ := replica_run availability freshness false first.checked.selectedScratch firstCapacity
  have secondCapacity : 3 ≤ second.checked.selectedScratch.val.length := by
    rw [second.checked.frame.1]
    exact firstCapacity
  obtain ⟨judgement, afterClosure, afterScratch, nooffers, query, truth⟩ :=
    prepare_nooffers availability freshness false second.checked.selectedScratch secondCapacity
  refine ⟨first, second, judgement, afterClosure, afterScratch,
    by simpa only [negative] using first.observe_run, ?_, snapshot_run _ _ _ _, nooffers, truth,
    ?_, ?_, ?_, ?_, rfl⟩
  · rw [first.history_after, negative, second.checked.snapshot_same]
    rfl
  · rw [query]
    rfl
  · rw [query]
    rfl
  · rw [query]
    rfl
  · simp [snapshot, continuation.PREFIXES, Array.make]

theorem stale_none_some_false_refused (availability freshness replica : Bool)
    (negative : (availability && freshness) = false) :
    ∃ first : PrimaryRun availability freshness replica,
      ∃ fresh : CheckedRound availability freshness replica ⟨some false, none⟩ first.checked.selectedScratch,
        pending_observe first.checked.pending output =
          ok (.Observed (value availability freshness replica ⟨some false, none⟩)
            ⟨.Primary, false⟩ first.history, first.observedOutput) ∧
        (snapshot ⟨none, none⟩).values = (snapshot ⟨some false, none⟩).values ∧
        (snapshot ⟨none, none⟩).state ≠ (snapshot ⟨some false, none⟩).state ∧
        continuation_prepare (value availability freshness replica ⟨some false, none⟩)
          (snapshot ⟨none, none⟩) closure first.checked.selectedScratch round =
          ok (.Failed (value availability freshness replica ⟨some false, none⟩) .StaleSnapshot
            ⟨0#usize, 64#usize, none, none⟩, closure, first.checked.selectedScratch) ∧
        fresh.pending.action = .Replica ∧
        first.history.snapshot.state = ⟨none, none⟩ ∧ fresh.pending.snapshot.state = ⟨some false, none⟩ := by
  obtain ⟨first⟩ := primary_run availability freshness replica
  have capacity : 3 ≤ first.checked.selectedScratch.val.length := by rw [first.checked.frame.1]; decide
  obtain ⟨fresh⟩ := checked_round availability freshness replica true first.checked.selectedScratch capacity
  refine ⟨first, fresh, by simpa only [negative] using first.observe_run, rfl, none_some_false_ne, ?_,
    fresh.action, ?_, ?_⟩
  · exact Continuation.stale_refusal _ _ closure first.checked.selectedScratch round none_some_false_ne
  · rw [first.history_snapshot]
    rfl
  · rw [fresh.snapshot_same]
    rfl

private theorem output_refusal (pending : continuation.Pending) (before : Slice Bool)
    (short : before.val.length < (Runtime.required pending.action).val) :
    pending_observe pending before =
      ok (.Refused pending (.Storage (Runtime.required pending.action) (Slice.len before)), before) := by
  unfold pending_observe continuation.Pending.observe
  rw [show runtime.Owner.observe pending.retained.owner pending.action before =
    ok (.Refused pending.retained.owner (.Storage (Runtime.required pending.action) (Slice.len before)), before)
    from Runtime.refusal _ _ _ short]
  simp only [bind_tc_ok, continuation.Continuation.new]
  cases pending
  rfl

/-- Refusal keeps the paid proposal and owner. Both retry and primitive recovery use that return. -/
theorem output_capacity_refusal_retry_recovery (availability freshness replica : Bool) :
    ∃ checked : CheckedRound availability freshness replica ⟨none, none⟩ scratch,
      ∃ short returnShort wide returnWide history updated recoveredOutput,
        core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice Bool)
          output ⟨1#usize⟩ = ok (short, returnShort) ∧
        pending_observe checked.pending short =
          ok (.Refused checked.pending (.Storage 2#usize 1#usize), short) ∧
        checked.pending.retained = value availability freshness replica ⟨none, none⟩ ∧
        returnShort short = output ∧
        core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice Bool)
          (returnShort short) ⟨2#usize⟩ = ok (wide, returnWide) ∧
        pending_observe checked.pending wide =
          ok (.Observed (value availability freshness replica ⟨some (availability && freshness), none⟩)
            ⟨.Primary, availability && freshness⟩ history, updated) ∧
        (returnWide updated).val = [availability, freshness, true] ∧
        pending_into_continuation checked.pending =
          ok (value availability freshness replica ⟨none, none⟩, checked.pending.usage, checked.pending.selection) ∧
        continuation_into_owner (value availability freshness replica ⟨none, none⟩) =
          ok (owner availability freshness replica ⟨none, none⟩) ∧
        runtime_observe (owner availability freshness replica ⟨none, none⟩) .Replica short =
          ok (.Observed (owner availability freshness replica ⟨none, some replica⟩) ⟨.Replica, replica⟩,
            recoveredOutput) ∧
        (returnShort recoveredOutput).val = [replica, false, true] ∧
        runtime_validate ⟨.Replica, replica⟩ ⟨none, some replica⟩ = ok true ∧
        checked.pending.selection.witness.subject.query.model.values.val = [false, false] := by
  obtain ⟨checked⟩ := checked_round availability freshness replica false scratch (by decide)
  have action : checked.pending.action = .Primary := checked.action
  obtain ⟨⟨short, returnShort⟩, borrowed, shortContents, shortLength, restoredShort⟩ := spec_imp_exists
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec ⟨1#usize⟩ output (by decide))
  have one : short.val.length = 1 := shortLength
  have available : Slice.len short = 1#usize := by scalar_tac
  have refused := output_refusal checked.pending short (by simp [action, Runtime.required, one])
  rw [action, show Runtime.required .Primary = 2#usize from rfl, available] at refused
  have restored : returnShort short = output := by
    apply Subtype.ext
    rw [restoredShort, shortContents]
    rfl
  obtain ⟨⟨wide, returnWide⟩, widened, wideContents, wideLength, restoredWide⟩ := spec_imp_exists
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec ⟨2#usize⟩ output (by decide))
  have two : 2 ≤ wide.val.length := wideLength.ge
  have observed := primary_observe availability freshness replica checked.pending wide two checked.retained action
  have recovered := Runtime.replica (owner availability freshness replica ⟨none, none⟩) short (by omega)
  refine ⟨checked, short, returnShort, wide, returnWide, _, _, _, borrowed, refused, checked.retained, restored,
    ?_, observed, ?_, ?_, rfl, recovered, ?_, (Runtime.validate_exact _ _).mpr rfl, ?_⟩
  · simpa only [restored, Slice.index_mut_SliceIndexRangeToUsizeSliceInst] using widened
  · rw [restoredWide]
    simp only [Slice.setAtNat]
    rw [wideContents]
    rfl
  · simp [pending_into_continuation, continuation.Pending.into_continuation, checked.retained, localState]
  · rw [restoredShort]
    simp only [Slice.setAtNat]
    rw [shortContents]
    rfl
  · rw [checked.witness_binding]
    rfl

end Minerva.Verification.Intuitif.ContinuationExamples


/-- info: 'Minerva.Verification.Intuitif.ContinuationExamples.limits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.ContinuationExamples.limits

/-- info: 'Minerva.Verification.Intuitif.ContinuationExamples.round' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.ContinuationExamples.round

/-- info: 'Minerva.Verification.Intuitif.ContinuationExamples.owner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.ContinuationExamples.owner

/-- info: 'Minerva.Verification.Intuitif.ContinuationExamples.value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.ContinuationExamples.value

/-- info: 'Minerva.Verification.Intuitif.ContinuationExamples.snapshot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.ContinuationExamples.snapshot

/-- info: 'Minerva.Verification.Intuitif.ContinuationExamples.closure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.ContinuationExamples.closure

/-- info: 'Minerva.Verification.Intuitif.ContinuationExamples.scratch' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.ContinuationExamples.scratch

/-- info: 'Minerva.Verification.Intuitif.ContinuationExamples.output' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.ContinuationExamples.output

/-- info: 'Minerva.Verification.Intuitif.ContinuationExamples.CheckedRound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.ContinuationExamples.CheckedRound

/-- info: 'Minerva.Verification.Intuitif.ContinuationExamples.PrimaryRun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.ContinuationExamples.PrimaryRun

/-- info: 'Minerva.Verification.Intuitif.ContinuationExamples.primary_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.ContinuationExamples.primary_run

/-- info: 'Minerva.Verification.Intuitif.ContinuationExamples.ReplicaRun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.ContinuationExamples.ReplicaRun

/-- info: 'Minerva.Verification.Intuitif.ContinuationExamples.replica_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.ContinuationExamples.replica_run

/-- info: 'Minerva.Verification.Intuitif.ContinuationExamples.false_primary_true_replica' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.ContinuationExamples.false_primary_true_replica

/-- info: 'Minerva.Verification.Intuitif.ContinuationExamples.primary_true_forced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.ContinuationExamples.primary_true_forced

/-- info: 'Minerva.Verification.Intuitif.ContinuationExamples.both_false_nooffers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.ContinuationExamples.both_false_nooffers

/-- info: 'Minerva.Verification.Intuitif.ContinuationExamples.stale_none_some_false_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.ContinuationExamples.stale_none_some_false_refused

/-- info: 'Minerva.Verification.Intuitif.ContinuationExamples.output_capacity_refusal_retry_recovery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.ContinuationExamples.output_capacity_refusal_retry_recovery

/-- info: 'Minerva.Verification.Intuitif.ContinuationExamples.construction_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.ContinuationExamples.construction_run
