import Minerva.Verification.Intuitif.Runtime
import Minerva.Verification.Intuitif.Contract
import Intuit.Evaluation
import Intuit.Presentation
import Intuit.Frontier.Query

/-!
Contracts for the actual consuming observation adapter. Private Rust fields are
constructible in the extracted model, so constructor invariants remain explicit.
State agreement is extensional; it does not authenticate a physical owner.
-/

namespace Minerva.Verification.Intuitif.Continuation

open Aeneas Aeneas.Std Result WP intuitif_capture

def valuation (state : runtime.State) : Array Bool 2#usize :=
  Array.make 2#usize [state.primary.getD false, state.replica.getD false]

structure SnapshotValid (snapshot : continuation.Snapshot) : Prop where
  values : snapshot.values = valuation snapshot.state
  prefixes : snapshot.prefixes = continuation.PREFIXES
  entries : snapshot.entries = Std.Array.empty (Option Std.Usize)
  nodes : snapshot.nodes = continuation.NODES
  probes : snapshot.probes = continuation.PROBES
  profiles : snapshot.profiles = continuation.PROFILES

def Eligible (state : runtime.State) (action : runtime.Observation) : Prop :=
  Runtime.recorded state action = none

def remaining (state : runtime.State) : Nat :=
  (if state.primary.isNone then 1 else 0) + (if state.replica.isNone then 1 else 0)

def updateState (state : runtime.State) (action : runtime.Observation) (value : Bool) : runtime.State :=
  match action with
  | .Primary => { state with primary := some value }
  | .Replica => { state with replica := some value }

theorem valuation_exact (state : runtime.State) :
    runtime_valuation state = ok (valuation state) := by
  cases primary : state.primary <;> cases replica : state.replica <;>
    simp [runtime_valuation, runtime.State.valuation, valuation, primary, replica]

theorem snapshot_constructed (value : continuation.Continuation) :
    ∃ snapshot, continuation_snapshot value = ok snapshot ∧ SnapshotValid snapshot ∧
      snapshot.state = value.owner.state := by
  simp only [continuation_snapshot, continuation.Continuation.snapshot,
    runtime.Owner.impl.state, bind_tc_ok]
  rw [show runtime.State.valuation value.owner.state = ok (valuation value.owner.state)
    from valuation_exact value.owner.state]
  exact ⟨_, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

theorem matches_exact (snapshot : continuation.Snapshot) (state : runtime.State) :
    continuation.Snapshot.matches snapshot state = ok true ↔ snapshot.state = state := by
  rcases snapshot with ⟨⟨leftPrimary, leftReplica⟩, values, prefixes, entries, nodes, probes, profiles⟩
  rcases state with ⟨rightPrimary, rightReplica⟩
  cases leftPrimary <;> cases rightPrimary <;> cases leftReplica <;> cases rightReplica <;>
    simp [continuation.Snapshot.matches, continuation.same_record, bind_tc_ok,
      runtime.State.mk.injEq]
  split <;> simp_all

theorem matches_false (snapshot : continuation.Snapshot) (state : runtime.State)
    (different : snapshot.state ≠ state) :
    continuation.Snapshot.matches snapshot state = ok false := by
  rcases snapshot with ⟨⟨leftPrimary, leftReplica⟩, values, prefixes, entries, nodes, probes, profiles⟩
  rcases state with ⟨rightPrimary, rightReplica⟩
  cases leftPrimary <;> cases rightPrimary <;> cases leftReplica <;> cases rightReplica <;>
    simp_all [continuation.Snapshot.matches, continuation.same_record, bind_tc_ok,
      runtime.State.mk.injEq]

theorem stale_refusal (value : continuation.Continuation) (snapshot : continuation.Snapshot)
    (closure scratch : Slice Bool) (limits : continuation.RoundLimits)
    (different : snapshot.state ≠ value.owner.state) :
    continuation_prepare value snapshot closure scratch limits =
      ok (.Failed value .StaleSnapshot ⟨0#usize, limits.construction.work, none, none⟩,
        closure, scratch) := by
  simp only [continuation_prepare, continuation.Continuation.prepare,
    runtime.Owner.impl.state, bind_tc_ok, matches_false snapshot value.owner.state different,
    Bool.false_eq_true, ite_false]

theorem eligible_decrease (state : runtime.State) (action : runtime.Observation) (value : Bool)
    (eligible : Eligible state action) :
    remaining (updateState state action value) + 1 = remaining state := by
  cases action <;> simp_all [Eligible, Runtime.recorded, updateState, remaining]
  omega

def ObservationFacts (pending : continuation.Pending) (output : Slice Bool)
    (answer : continuation.ObservationOutcome) (updated : Slice Bool) : Prop :=
  Intuit.Preserves output updated 0 (Runtime.required pending.action).val ∧
    match answer with
    | .Refused returned (.Storage required available) =>
        returned = pending ∧ required = Runtime.required pending.action ∧
          available = Slice.len output ∧ output.val.length < (Runtime.required pending.action).val ∧
          updated = output
    | .Observed returned receipt history =>
        returned.owner.primary = pending.retained.owner.primary ∧
        returned.owner.replica = pending.retained.owner.replica ∧
        returned.owner.state = updateState pending.retained.owner.state pending.action receipt.value ∧
        receipt.observation = pending.action ∧ runtime_validate receipt returned.owner.state = ok true ∧
        history = ⟨pending.snapshot, pending.judgement, pending.usage, pending.selection,
          pending.action, returned.owner.state⟩

theorem observe_run (pending : continuation.Pending) (output : Slice Bool) :
    ∃ answer updated, pending_observe pending output = ok (answer, updated) ∧
      ObservationFacts pending output answer updated := by
  unfold pending_observe continuation.Pending.observe
  by_cases short : output.val.length < (Runtime.required pending.action).val
  · rw [show runtime.Owner.observe pending.retained.owner pending.action output =
        ok (.Refused pending.retained.owner (.Storage (Runtime.required pending.action) (Slice.len output)), output)
      from Runtime.refusal _ _ _ short]
    simp only [bind_tc_ok, continuation.Continuation.new]
    exact ⟨_, _, rfl, Intuit.preserves_refl _ _ _, by cases pending; rfl, rfl, rfl, short, rfl⟩
  · cases action : pending.action with
    | Primary =>
      have capacity : 2 ≤ output.val.length := by simpa [action, Runtime.required] using Nat.le_of_not_gt short
      rw [show runtime.Owner.observe pending.retained.owner .Primary output = _
        from Runtime.primary _ _ capacity]
      simp only [bind_tc_ok, runtime.Owner.impl.state, continuation.Continuation.new]
      obtain ⟨_, _, executed, frame, checked⟩ := Runtime.run pending.retained.owner .Primary output
      rw [Runtime.primary _ _ capacity] at executed
      cases Result.ok.inj executed
      exact ⟨_, _, rfl, by simpa only [action] using frame, rfl, rfl, by simp [updateState, action],
        by simp [action], checked.2.2.2, by simp [action]⟩
    | Replica =>
      have capacity : 1 ≤ output.val.length := by simpa [action, Runtime.required] using Nat.le_of_not_gt short
      rw [show runtime.Owner.observe pending.retained.owner .Replica output = _
        from Runtime.replica _ _ capacity]
      simp only [bind_tc_ok, runtime.Owner.impl.state, continuation.Continuation.new]
      obtain ⟨_, _, executed, frame, checked⟩ := Runtime.run pending.retained.owner .Replica output
      rw [Runtime.replica _ _ capacity] at executed
      cases Result.ok.inj executed
      exact ⟨_, _, rfl, by simpa only [action] using frame, rfl, rfl, by simp [updateState, action],
        by simp [action], checked.2.2.2, by simp [action]⟩

theorem observe_checked (pending : continuation.Pending) (output updated : Slice Bool)
    (answer : continuation.ObservationOutcome)
    (executed : pending_observe pending output = ok (answer, updated)) :
    ObservationFacts pending output answer updated := by
  obtain ⟨actual, after, run, checked⟩ := observe_run pending output
  cases Result.ok.inj (run.symm.trans executed)
  exact checked

theorem observed_decrease (pending : continuation.Pending) (output updated : Slice Bool)
    (returned : continuation.Continuation) (receipt : runtime.Receipt) (history : continuation.History)
    (eligible : Eligible pending.retained.owner.state pending.action)
    (executed : pending_observe pending output = ok (.Observed returned receipt history, updated)) :
    remaining returned.owner.state + 1 = remaining pending.retained.owner.state := by
  have checked := observe_checked pending output updated _ executed
  rw [checked.2.2.2.1]
  exact eligible_decrease _ _ _ eligible

def offeredProbes (state : runtime.State) : List intuitif.catalog.Probe :=
  (if state.primary.isNone then [⟨0#usize, 0#usize⟩] else []) ++
    (if state.replica.isNone then [⟨0#usize, 2#usize⟩] else [])

def firstAction (state : runtime.State) : runtime.Observation :=
  if state.primary.isNone then .Primary else .Replica

def actionAt (first : runtime.Observation) (index : Std.Usize) : runtime.Observation :=
  match first with
  | .Primary => if index = 0#usize then .Primary else .Replica
  | .Replica => .Replica

structure QueryBinding (snapshot : continuation.Snapshot) (subject : intuit.frontier.FrontierQuery) : Prop where
  valid : Intuit.Frontier.Query.Valid subject
  values : subject.query.model.values = Array.to_slice snapshot.values
  nodes : subject.query.formula.nodes = Array.to_slice snapshot.nodes
  world : subject.query.world = 0#usize
  cells : subject.query.cells.val = 3
  prefixes : subject.observation.reachability.rows.prefixes = Array.to_slice snapshot.prefixes
  entries : subject.observation.reachability.rows.entries = Array.to_slice snapshot.entries
  worlds : subject.query.model.frame.worlds = 1#usize
  access : subject.query.model.frame.access.val = [true]
  atoms : subject.query.model.atoms = 2#usize
  formulaAtoms : subject.query.formula.atoms = 2#usize

theorem one_world_access (frame : intuit.frame.Frame) (valid : Intuit.Frame.Valid frame)
    (worlds : frame.worlds = 1#usize) : frame.access.val = [true] := by
  have shape := valid.1
  rw [worlds] at shape
  change frame.access.val.length = 1 at shape
  have reflexive : frame.access.val.getD 0 false = true := by
    simpa only [Intuit.Frame.access, Nat.zero_mul, Nat.zero_add] using
      (valid.2 0 (by simp [worlds])).1
  cases contents : frame.access.val with
  | nil => simp [contents] at shape
  | cons head tail =>
    have empty : tail = [] := by simpa [contents] using shape
    simp only [contents, List.getD_cons_zero] at reflexive
    simp [empty, reflexive]

def EvaluationContact (snapshot : continuation.Snapshot) (closure before after : Slice Bool)
    (limits : intuit.error.Limits) (judgement : intuit.evaluate.Judgement) : Prop :=
  ∃ (subject : intuit.frontier.FrontierQuery) (binding : QueryBinding snapshot subject), judgement.query = subject.query ∧
    intuit.evaluate.Query.evaluate subject.query before limits = ok (.Ok judgement, after) ∧
    Intuit.Evaluation.Outcome subject.query (binding.valid.model.symm ▸ binding.valid.observation.model) binding.valid.query
      before limits (.Ok judgement, after) ∧
    subject.query.model.frame.access.val = closure.val.take 1

structure PreparedValid (prepared : continuation.Prepared) : Prop where
  snapshot : SnapshotValid prepared.snapshot
  state : prepared.snapshot.state = prepared.retained.owner.state
  search : Selection.State prepared.search
  query : prepared.judgement.query = prepared.search.catalog.subject.query
  bound : QueryBinding prepared.snapshot prepared.search.catalog.subject
  offers : prepared.search.catalog.probes.val = offeredProbes prepared.retained.owner.state
  profiles : prepared.search.catalog.profiles = Array.to_slice prepared.snapshot.profiles
  first : prepared.first = firstAction prepared.retained.owner.state

def preparationUsage (limits : continuation.RoundLimits) (calls : Std.Usize)
    (evaluation admission : Bool) : continuation.PreparationUsage :=
  ⟨calls, limits.construction.work,
    if evaluation then some limits.evaluation.work else none,
    if admission then some limits.admission.work else none⟩

def failureUsage (limits : continuation.RoundLimits) : continuation.PreparationError → continuation.PreparationUsage
  | .StaleSnapshot => preparationUsage limits 0#usize false false
  | .Rows _ => preparationUsage limits 1#usize false false
  | .Reachability _ => preparationUsage limits 2#usize false false
  | .Valuation _ => preparationUsage limits 3#usize false false
  | .Formula _ | .Query _ => preparationUsage limits 4#usize false false
  | .Evaluation _ => preparationUsage limits 4#usize true false
  | .Admission _ => preparationUsage limits 4#usize true true

def PreparationFacts (value : continuation.Continuation) (snapshot : continuation.Snapshot)
    (closure scratch : Slice Bool) (limits : continuation.RoundLimits)
    (answer : continuation.PrepareOutcome) (afterClosure afterScratch : Slice Bool) : Prop :=
  Intuit.Preserves closure afterClosure 0 1 ∧ Intuit.Preserves scratch afterScratch 0 3 ∧
    match answer with
    | .Failed returned error usage => returned = value ∧ usage = failureUsage limits error
    | .Forced returned judgement usage =>
        returned = value ∧ snapshot.state = value.owner.state ∧
        EvaluationContact snapshot afterClosure scratch afterScratch limits.evaluation judgement ∧
        judgement.truth = .Forced ∧ usage = preparationUsage limits 4#usize true false
    | .NoOffers returned judgement usage =>
        returned = value ∧ snapshot.state = value.owner.state ∧
        EvaluationContact snapshot afterClosure scratch afterScratch limits.evaluation judgement ∧
        value.owner.state.primary ≠ none ∧ value.owner.state.replica ≠ none ∧
        judgement.truth ≠ .Forced ∧ usage = preparationUsage limits 4#usize true false
    | .Ready prepared =>
        prepared.retained = value ∧ prepared.snapshot = snapshot ∧ PreparedValid prepared ∧
        EvaluationContact snapshot afterClosure scratch afterScratch limits.evaluation prepared.judgement ∧
        prepared.usage = preparationUsage limits 4#usize true true ∧
        prepared.search.check_limits = limits.checker ∧ prepared.search.work = limits.search_work ∧
        prepared.search.usage = ⟨0#usize, 0#usize⟩

private theorem probe_range (snapshot : continuation.Snapshot) (valid : SnapshotValid snapshot)
    (start stop : Std.Usize) (ordered : start.val ≤ stop.val) (bound : stop.val ≤ 2) :
    ∃ probes, core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeUsizeSlice intuitif.catalog.Probe)) snapshot.probes
      ⟨start, stop⟩ = ok probes ∧
      probes.val = continuation.PROBES.val.slice start.val stop.val := by
  rw [Array.index_SliceIndexRangeUsizeSlice]
  obtain ⟨probes, executed, contents, _⟩ := spec_imp_exists
    (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
      (s := Array.to_slice snapshot.probes) ⟨start, stop⟩ ordered (by simpa using bound))
  exact ⟨probes, executed, by simpa only [valid.probes, Array.to_slice] using contents⟩

set_option maxHeartbeats 1200000 in
theorem prepare_run (value : continuation.Continuation) (snapshot : continuation.Snapshot)
    (valid : SnapshotValid snapshot) (closure scratch : Slice Bool) (limits : continuation.RoundLimits) :
    ∃ answer afterClosure afterScratch,
      continuation_prepare value snapshot closure scratch limits = ok (answer, afterClosure, afterScratch) ∧
      PreparationFacts value snapshot closure scratch limits answer afterClosure afterScratch := by
  by_cases same : snapshot.state = value.owner.state
  · have matching := (matches_exact snapshot value.owner.state).mpr same
    unfold continuation_prepare continuation.Continuation.prepare
    simp only [runtime.Owner.impl.state, bind_tc_ok, matching, ite_true, lift]
    obtain ⟨rowsAnswer, rowsRun, rowsChecked⟩ := Intuit.Rows.construct
      (Array.to_slice snapshot.prefixes) (Array.to_slice snapshot.entries) limits.construction
    rw [rowsRun]
    simp only [bind_tc_ok]
    cases rowsAnswer with
    | Err error =>
      exact ⟨_, _, _, rfl, Intuit.preserves_refl _ _ _, Intuit.preserves_refl _ _ _, rfl, rfl⟩
    | Ok rows =>
      try simp only []
      have rowsValid : Intuit.Rows.Valid rows := rowsChecked.1 ▸ rowsChecked.2.2.2.1
      have rowsLength : rows.prefixes.val.length = 1 := by
        rw [rowsChecked.1, valid.prefixes]
        simp [Array.to_slice, continuation.PREFIXES, Array.make]
      obtain ⟨⟨reachabilityAnswer, afterClosure⟩, reachabilityRun, closureFrame, _, reachabilityChecked⟩ :=
        Intuit.Reachability.Construction.construct rows rowsValid closure limits.construction
      rw [reachabilityRun]
      simp only [bind_tc_ok, uncurry]
      have frameClosure : Intuit.Preserves closure afterClosure 0 1 := by
        simpa only [rowsLength] using closureFrame
      cases reachabilityAnswer with
      | Err error =>
        exact ⟨_, _, _, rfl, frameClosure, Intuit.preserves_refl _ _ _, rfl, rfl⟩
      | Ok reachability =>
        try simp only []
        have built := reachabilityChecked.2
        obtain ⟨reachRowsValid, selfBuilt⟩ := Intuit.Presentation.built_self built
        obtain ⟨presentationAnswer, presentationRun, presentationChecked⟩ := Intuit.Presentation.construct
          reachability reachRowsValid selfBuilt 2#usize (Array.to_slice snapshot.values) limits.construction
        rw [presentationRun]
        simp only [bind_tc_ok]
        cases presentationAnswer with
        | Err error =>
          exact ⟨_, _, _, rfl, frameClosure, Intuit.preserves_refl _ _ _, rfl, rfl⟩
        | Ok presentation =>
          try simp only []
          obtain ⟨formulaAnswer, formulaRun, formulaChecked⟩ := Intuit.Formula.construct
            2#usize (Array.to_slice snapshot.nodes) limits.construction
          rw [formulaRun]
          simp only [bind_tc_ok]
          cases formulaAnswer with
          | Err error =>
            exact ⟨_, _, _, rfl, frameClosure, Intuit.preserves_refl _ _ _, rfl, rfl⟩
          | Ok formula =>
            try simp only []
            have nodesValid : Intuit.Formula.Valid formula.atoms.val formula.nodes := by
              simpa only [formulaChecked.1] using formulaChecked.2.2.2.2.1
            have nonempty : formula.nodes.val.length ≠ 0 := by
              simpa only [formulaChecked.1] using formulaChecked.2.2.2.1
            obtain ⟨queryAnswer, queryRun, queryChecked⟩ := Intuit.Frontier.Query.construct
              presentation presentationChecked.2.1 formula nodesValid nonempty 0#usize
            rw [queryRun]
            simp only [bind_tc_ok]
            cases queryAnswer with
            | Err error =>
              exact ⟨_, _, _, rfl, frameClosure, Intuit.preserves_refl _ _ _, rfl, rfl⟩
            | Ok subject =>
              try simp only []
              have queryValid := queryChecked.2.2
              have worlds : subject.query.model.frame.worlds = 1#usize := by
                rw [queryChecked.2.1.1, presentationChecked.1, built.worlds]
                scalar_tac
              have binding : QueryBinding snapshot subject := by
                refine ⟨queryValid, ?_, ?_, queryChecked.2.1.2.2.1, ?_, ?_, ?_, worlds, ?_, ?_, ?_⟩
                · rw [queryChecked.2.1.1, presentationChecked.1]
                · rw [queryChecked.2.1.2.1, formulaChecked.1]
                · rw [queryChecked.2.1.2.2.2, formulaChecked.1, valid.nodes,
                    presentationChecked.1, built.worlds]
                  simp only [rowsLength, Array.to_slice, continuation.NODES, Array.make, List.length_cons,
                    List.length_nil, Slice.len]
                  scalar_tac
                · rw [queryChecked.1, presentationChecked.1, built.rows, rowsChecked.1]
                · rw [queryChecked.1, presentationChecked.1, built.rows, rowsChecked.1]
                · exact one_world_access _
                    (queryValid.model.symm ▸ queryValid.observation.model).1 worlds
                · rw [queryChecked.2.1.1, presentationChecked.1]
                · rw [queryChecked.2.1.2.1, formulaChecked.1]
              have closureBound : subject.query.model.frame.access.val = afterClosure.val.take 1 := by
                rw [queryChecked.2.1.1, presentationChecked.1, built.storage, rowsLength]
              rw [intuit.frontier.FrontierQuery.impl.query]
              simp only [bind_tc_ok]
              obtain ⟨⟨evaluationAnswer, afterScratch⟩, evaluationRun, evaluationChecked⟩ :=
                Intuit.Evaluation.evaluate subject.query (queryValid.model.symm ▸ queryValid.observation.model) queryValid.query scratch limits.evaluation
              rw [evaluationRun]
              simp only [bind_tc_ok, uncurry]
              have frameScratch : Intuit.Preserves scratch afterScratch 0 3 := by
                simpa only [binding.cells] using evaluationChecked.1
              cases evaluationAnswer with
              | Err error =>
                exact ⟨_, _, _, rfl, frameClosure, frameScratch, rfl, rfl⟩
              | Ok judgement =>
                try simp only []
                have querySame := evaluationChecked.2.2.2.1
                have contact : EvaluationContact snapshot afterClosure scratch afterScratch limits.evaluation judgement :=
                  ⟨subject, binding, querySame, evaluationRun, evaluationChecked.2.2, closureBound⟩
                by_cases forced : judgement.truth = .Forced
                · rw [show intuit.evaluate.Judgement.is_forced judgement = ok true from by simp [intuit.evaluate.Judgement.is_forced, forced]]
                  simp only [bind_tc_ok, ite_true]
                  exact ⟨_, _, _, rfl, frameClosure, frameScratch, rfl, same, contact, forced, rfl⟩
                · have notForced : intuit.evaluate.Judgement.is_forced judgement = ok false := by
                    cases truth : judgement.truth <;> simp_all [intuit.evaluate.Judgement.is_forced]
                  rw [notForced]
                  simp only [bind_tc_ok, Bool.false_eq_true, ite_false]
                  cases primary : value.owner.state.primary with
                  | none =>
                    cases replica : value.owner.state.replica with
                    | none =>
                      obtain ⟨probes, probesRun, probesValues⟩ := probe_range snapshot valid 0#usize 2#usize (by decide) (by decide)
                      simp only []
                      rw [probesRun]
                      simp only [bind_tc_ok]
                      obtain ⟨catalogAnswer, catalogRun, catalogChecked⟩ := Admission.run subject probes
                        (Array.to_slice snapshot.profiles) limits.admission
                      change intuitif.catalog.Catalog.new subject probes (Array.to_slice snapshot.profiles) limits.admission = _ at catalogRun
                      rw [catalogRun]
                      simp only [bind_tc_ok]
                      cases catalogAnswer with
                      | Err error => exact ⟨_, _, _, rfl, frameClosure, frameScratch, rfl, rfl⟩
                      | Ok catalog =>
                        try simp only []
                        obtain ⟨search, searchRun, searchValid, catalogSame, limitsSame, workSame, usageSame⟩ :=
                          Selection.start catalog catalogChecked.2.2 (by simpa only [catalogChecked.1] using queryValid) limits.checker limits.search_work
                        change intuitif.select.Catalog.search catalog limits.checker limits.search_work = _ at searchRun
                        rw [searchRun]
                        simp only [bind_tc_ok]
                        refine ⟨_, _, _, rfl, frameClosure, frameScratch, rfl, rfl, ?_, contact, rfl,
                          limitsSame, workSame, usageSame⟩
                        refine ⟨valid, same, searchValid, ?_, ?_, ?_, ?_, ?_⟩
                        · simpa only [catalogSame, catalogChecked.1] using querySame
                        · simpa only [catalogSame, catalogChecked.1] using binding
                        · simp only [catalogSame, catalogChecked.1, offeredProbes, primary, replica, Option.isNone_none,
                            ite_true, probesValues]
                          simp [continuation.PROBES, Array.make, List.slice]
                        · simp only [catalogSame, catalogChecked.1]
                        · simp only [firstAction, primary, Option.isNone_none, ite_true]
                    | some replicaValue =>
                      obtain ⟨probes, probesRun, probesValues⟩ := probe_range snapshot valid 0#usize 1#usize (by decide) (by decide)
                      simp only []
                      rw [probesRun]
                      simp only [bind_tc_ok]
                      obtain ⟨catalogAnswer, catalogRun, catalogChecked⟩ := Admission.run subject probes
                        (Array.to_slice snapshot.profiles) limits.admission
                      change intuitif.catalog.Catalog.new subject probes (Array.to_slice snapshot.profiles) limits.admission = _ at catalogRun
                      rw [catalogRun]
                      simp only [bind_tc_ok]
                      cases catalogAnswer with
                      | Err error => exact ⟨_, _, _, rfl, frameClosure, frameScratch, rfl, rfl⟩
                      | Ok catalog =>
                        try simp only []
                        obtain ⟨search, searchRun, searchValid, catalogSame, limitsSame, workSame, usageSame⟩ :=
                          Selection.start catalog catalogChecked.2.2 (by simpa only [catalogChecked.1] using queryValid) limits.checker limits.search_work
                        change intuitif.select.Catalog.search catalog limits.checker limits.search_work = _ at searchRun
                        rw [searchRun]
                        simp only [bind_tc_ok]
                        refine ⟨_, _, _, rfl, frameClosure, frameScratch, rfl, rfl, ?_, contact, rfl,
                          limitsSame, workSame, usageSame⟩
                        refine ⟨valid, same, searchValid, ?_, ?_, ?_, ?_, ?_⟩
                        · simpa only [catalogSame, catalogChecked.1] using querySame
                        · simpa only [catalogSame, catalogChecked.1] using binding
                        · simp only [catalogSame, catalogChecked.1, offeredProbes, primary, replica,
                            Option.isNone_none, Option.isNone_some, ite_true, Bool.false_eq_true, ite_false, probesValues]
                          simp [continuation.PROBES, Array.make, List.slice]
                        · simp only [catalogSame, catalogChecked.1]
                        · simp only [firstAction, primary, Option.isNone_none, ite_true]
                  | some primaryValue =>
                    cases replica : value.owner.state.replica with
                    | some replicaValue =>
                      simp only []
                      exact ⟨_, _, _, rfl, frameClosure, frameScratch, rfl, same, contact,
                        by simp [primary], by simp [replica], forced, rfl⟩
                    | none =>
                      obtain ⟨probes, probesRun, probesValues⟩ := probe_range snapshot valid 1#usize 2#usize (by decide) (by decide)
                      simp only []
                      rw [probesRun]
                      simp only [bind_tc_ok]
                      obtain ⟨catalogAnswer, catalogRun, catalogChecked⟩ := Admission.run subject probes
                        (Array.to_slice snapshot.profiles) limits.admission
                      change intuitif.catalog.Catalog.new subject probes (Array.to_slice snapshot.profiles) limits.admission = _ at catalogRun
                      rw [catalogRun]
                      simp only [bind_tc_ok]
                      cases catalogAnswer with
                      | Err error => exact ⟨_, _, _, rfl, frameClosure, frameScratch, rfl, rfl⟩
                      | Ok catalog =>
                        try simp only []
                        obtain ⟨search, searchRun, searchValid, catalogSame, limitsSame, workSame, usageSame⟩ :=
                          Selection.start catalog catalogChecked.2.2 (by simpa only [catalogChecked.1] using queryValid) limits.checker limits.search_work
                        change intuitif.select.Catalog.search catalog limits.checker limits.search_work = _ at searchRun
                        rw [searchRun]
                        simp only [bind_tc_ok]
                        refine ⟨_, _, _, rfl, frameClosure, frameScratch, rfl, rfl, ?_, contact, rfl,
                          limitsSame, workSame, usageSame⟩
                        refine ⟨valid, same, searchValid, ?_, ?_, ?_, ?_, ?_⟩
                        · simpa only [catalogSame, catalogChecked.1] using querySame
                        · simpa only [catalogSame, catalogChecked.1] using binding
                        · simp only [catalogSame, catalogChecked.1, offeredProbes, primary, replica,
                            Option.isNone_none, Option.isNone_some, ite_true, Bool.false_eq_true, ite_false, probesValues]
                          simp [continuation.PROBES, Array.make, List.slice]
                        · simp only [catalogSame, catalogChecked.1]
                        · simp only [firstAction, primary, Option.isNone_some, Bool.false_eq_true, ite_false]
  · exact ⟨_, _, _, stale_refusal value snapshot closure scratch limits same,
      Intuit.preserves_refl _ _ _, Intuit.preserves_refl _ _ _, rfl, rfl⟩

theorem prepare_checked (value : continuation.Continuation) (snapshot : continuation.Snapshot)
    (valid : SnapshotValid snapshot) (closure scratch afterClosure afterScratch : Slice Bool)
    (limits : continuation.RoundLimits) (answer : continuation.PrepareOutcome)
    (executed : continuation_prepare value snapshot closure scratch limits = ok (answer, afterClosure, afterScratch)) :
    PreparationFacts value snapshot closure scratch limits answer afterClosure afterScratch := by
  obtain ⟨actual, nextClosure, nextScratch, run, checked⟩ := prepare_run value snapshot valid closure scratch limits
  cases Result.ok.inj (run.symm.trans executed)
  exact checked

theorem offered_eligible (state : runtime.State) (index : Std.Usize)
    (inside : index.val < (offeredProbes state).length) :
    Eligible state (actionAt (firstAction state) index) := by
  cases primary : state.primary <;> cases replica : state.replica <;>
    simp only [offeredProbes, primary, replica, Option.isNone_none, Option.isNone_some,
      ite_true, Bool.false_eq_true, ite_false, List.append_nil, List.nil_append,
      List.length_cons, List.length_nil] at inside
  · by_cases zero : index = 0#usize
    · simp [Eligible, Runtime.recorded, firstAction, actionAt, primary, zero]
    · simp [Eligible, Runtime.recorded, firstAction, actionAt, primary, replica, zero]
  · have zero : index = 0#usize := by scalar_tac
    simp [Eligible, Runtime.recorded, firstAction, actionAt, primary, zero]
  · simp [Eligible, Runtime.recorded, firstAction, actionAt, primary, replica]
  · omega

structure PendingValid (pending : continuation.Pending) : Prop where
  snapshot : SnapshotValid pending.snapshot
  state : pending.snapshot.state = pending.retained.owner.state
  eligible : Eligible pending.retained.owner.state pending.action
  query : pending.judgement.query = pending.selection.catalog.subject.query
  bound : QueryBinding pending.snapshot pending.selection.catalog.subject
  inside : pending.selection.index.val < pending.selection.catalog.probes.val.length
  action : pending.action = actionAt (firstAction pending.retained.owner.state) pending.selection.index
  subject : pending.selection.witness.subject = pending.selection.catalog.subject
  source : pending.selection.witness.source =
    (Selection.entry pending.selection.catalog pending.selection.index.val).source
  profile : Selection.ProfileAt pending.selection.catalog pending.selection.index.val pending.selection.witness.values
  candidate : Selection.CandidateAt pending.selection.catalog pending.selection.index.val
  offers : pending.selection.catalog.probes.val = offeredProbes pending.retained.owner.state
  profiles : pending.selection.catalog.profiles = Array.to_slice pending.snapshot.profiles

private theorem selected_pending (prepared : continuation.Prepared) (valid : PreparedValid prepared)
    (scratch updated : Slice Bool) (selected : intuitif.select.Selection)
    (executed : intuitif_capture.step prepared.search scratch = ok (.Ok (.Selected selected), updated)) :
    PendingValid ⟨prepared.retained, prepared.snapshot, prepared.judgement, prepared.usage,
      selected, actionAt prepared.first selected.index⟩ := by
  have checked := Contract.selected_contract prepared.search valid.search scratch updated selected executed
  have inside : selected.index.val < (offeredProbes prepared.retained.owner.state).length := by
    simpa only [checked.catalog, valid.offers] using checked.inside
  refine ⟨valid.snapshot, valid.state, ?_, ?_, ?_, checked.inside, ?_, checked.subject,
    checked.source, checked.profile, checked.candidate, ?_, ?_⟩
  · simpa only [valid.first] using offered_eligible prepared.retained.owner.state selected.index inside
  · simpa only [checked.catalog] using valid.query
  · simpa only [checked.catalog] using valid.bound
  · simp only [valid.first]
  · simpa only [checked.catalog] using valid.offers
  · simpa only [checked.catalog] using valid.profiles

def ProbeFacts (prepared : continuation.Prepared) (valid : PreparedValid prepared)
    (scratch : Slice Bool) (answer : continuation.ProbeOutcome) (updated : Slice Bool) : Prop :=
  Intuit.Preserves scratch updated 0 prepared.search.catalog.subject.query.formula.nodes.val.length ∧
    match answer with
    | .Continue next =>
        next.retained = prepared.retained ∧ next.snapshot = prepared.snapshot ∧
        next.judgement = prepared.judgement ∧ next.usage = prepared.usage ∧ next.first = prepared.first ∧
        PreparedValid next ∧
        intuitif_capture.step prepared.search scratch = ok (.Ok (.Continue next.search), updated) ∧
        Selection.Charged prepared.search next.search.usage ∧
        Selection.remaining next.search + 1 = Selection.remaining prepared.search
    | .Selected pending =>
        pending.retained = prepared.retained ∧ pending.snapshot = prepared.snapshot ∧
        pending.judgement = prepared.judgement ∧ pending.usage = prepared.usage ∧ PendingValid pending ∧
        pending.action = actionAt prepared.first pending.selection.index ∧
        intuitif_capture.step prepared.search scratch = ok (.Ok (.Selected pending.selection), updated) ∧
        Contract.Selected prepared.search valid.search scratch updated pending.selection
    | .NoMatch returned judgement usage searchUsage =>
        returned = prepared.retained ∧ judgement = prepared.judgement ∧ usage = prepared.usage ∧
        intuitif_capture.step prepared.search scratch = ok (.Ok (.NoMatch searchUsage), updated) ∧
        Selection.Outcome prepared.search scratch (.Ok (.NoMatch searchUsage), updated)
    | .Failed returned judgement usage error =>
        returned = prepared.retained ∧ judgement = prepared.judgement ∧ usage = prepared.usage ∧
        intuitif_capture.step prepared.search scratch = ok (.Err error, updated) ∧
        Selection.Outcome prepared.search scratch (.Err error, updated)

theorem probe_run (prepared : continuation.Prepared) (valid : PreparedValid prepared) (scratch : Slice Bool) :
    ∃ answer updated, prepared_step prepared scratch = ok (answer, updated) ∧
      ProbeFacts prepared valid scratch answer updated := by
  obtain ⟨⟨answer, updated⟩, actual, checked⟩ := Selection.step_run prepared.search valid.search scratch
  unfold prepared_step continuation.Prepared.step
  rw [show intuitif.select.Search.step prepared.search scratch = ok (answer, updated) from actual]
  simp only [bind_tc_ok, uncurry]
  cases answer with
  | Err error => exact ⟨_, _, rfl, checked.1, rfl, rfl, rfl, actual, checked⟩
  | Ok result =>
    cases result with
    | NoMatch usage => exact ⟨_, _, rfl, checked.1, rfl, rfl, rfl, actual, checked⟩
    | Continue next =>
      obtain ⟨nextState, catalog, limits, work, charged, _, decrease, frame⟩ :=
        Selection.continued prepared.search next valid.search scratch updated actual
      refine ⟨_, _, rfl, frame, rfl, rfl, rfl, rfl, rfl, ?_, actual, charged, decrease⟩
      refine ⟨valid.snapshot, valid.state, nextState, ?_, ?_, ?_, ?_, valid.first⟩
      · simpa only [catalog] using valid.query
      · simpa only [catalog] using valid.bound
      · simpa only [catalog] using valid.offers
      · simpa only [catalog] using valid.profiles
    | Selected selected =>
      have pendingValid := selected_pending prepared valid scratch updated selected actual
      have selectedChecked := Contract.selected_contract prepared.search valid.search scratch updated selected actual
      cases first : prepared.first with
      | Primary =>
        simp only [intuitif.select.Selection.impl.index, bind_tc_ok]
        by_cases zero : selected.index = 0#usize
        · simp only [zero, ite_true]
          refine ⟨_, _, rfl, checked.1, rfl, rfl, rfl, rfl, ?_, ?_, actual, selectedChecked⟩
          · simpa only [first, actionAt, zero, ite_true] using pendingValid
          · simp only [actionAt, first, zero, ite_true]
        · simp only [zero, ite_false]
          refine ⟨_, _, rfl, checked.1, rfl, rfl, rfl, rfl, ?_, ?_, actual, selectedChecked⟩
          · simpa only [first, actionAt, zero, ite_false] using pendingValid
          · simp only [actionAt, first, zero, ite_false]
      | Replica =>
        simp only []
        refine ⟨_, _, rfl, checked.1, rfl, rfl, rfl, rfl, ?_, ?_, actual, selectedChecked⟩
        · simpa only [first, actionAt] using pendingValid
        · simp only [first, actionAt]

theorem probe_checked (prepared : continuation.Prepared) (valid : PreparedValid prepared)
    (scratch updated : Slice Bool) (answer : continuation.ProbeOutcome)
    (executed : prepared_step prepared scratch = ok (answer, updated)) :
    ProbeFacts prepared valid scratch answer updated := by
  obtain ⟨actual, after, run, checked⟩ := probe_run prepared valid scratch
  cases Result.ok.inj (run.symm.trans executed)
  exact checked

theorem observed_resume (pending : continuation.Pending) (valid : PendingValid pending)
    (output updated closure scratch : Slice Bool) (returned : continuation.Continuation)
    (receipt : runtime.Receipt) (history : continuation.History) (limits : continuation.RoundLimits)
    (observed : pending_observe pending output = ok (.Observed returned receipt history, updated)) :
    ∃ snapshot answer afterClosure afterScratch,
      continuation_snapshot returned = ok snapshot ∧ SnapshotValid snapshot ∧
      snapshot.state = returned.owner.state ∧
      continuation_prepare returned snapshot closure scratch limits = ok (answer, afterClosure, afterScratch) ∧
      PreparationFacts returned snapshot closure scratch limits answer afterClosure afterScratch ∧
      remaining returned.owner.state + 1 = remaining pending.retained.owner.state ∧
      runtime_validate receipt returned.owner.state = ok true ∧
      history.judgement = pending.judgement ∧ history.after = returned.owner.state := by
  obtain ⟨snapshot, snapRun, snapValid, snapState⟩ := snapshot_constructed returned
  obtain ⟨answer, afterClosure, afterScratch, prepared, checked⟩ := prepare_run returned snapshot snapValid closure scratch limits
  have observedFacts := observe_checked pending output updated _ observed
  have historySame := observedFacts.2.2.2.2.2.2
  exact ⟨snapshot, answer, afterClosure, afterScratch, snapRun, snapValid, snapState, prepared, checked,
    observed_decrease pending output updated returned receipt history valid.eligible observed,
    observedFacts.2.2.2.2.2.1, by rw [historySame], by rw [historySame]⟩

theorem recovery (prepared : continuation.Prepared) (pending : continuation.Pending)
    (value : continuation.Continuation) :
    prepared_into_continuation prepared = ok (prepared.retained, prepared.usage, prepared.search.usage) ∧
    pending_into_continuation pending = ok (pending.retained, pending.usage, pending.selection) ∧
    continuation_into_owner value = ok value.owner :=
  ⟨rfl, rfl, rfl⟩

theorem snapshot_checked (value : continuation.Continuation) (snapshot : continuation.Snapshot)
    (executed : continuation_snapshot value = ok snapshot) :
    SnapshotValid snapshot ∧ snapshot.state = value.owner.state := by
  obtain ⟨actual, run, valid, state⟩ := snapshot_constructed value
  have same := Result.ok.inj (run.symm.trans executed)
  subst actual
  exact ⟨valid, state⟩

/-- Fresh preparation and a checked second selection retain the actual successor.
The historical first judgement remains in `History`; fresh preparation supplies
the current evaluator contact and selection. -/
theorem observed_prepare_probe (pending : continuation.Pending) (valid : PendingValid pending)
    (output updated closure scratch afterClosure afterScratch finalScratch : Slice Bool)
    (returned : continuation.Continuation) (receipt : runtime.Receipt) (history : continuation.History)
    (snapshot : continuation.Snapshot) (limits : continuation.RoundLimits)
    (prepared : continuation.Prepared) (second : continuation.Pending)
    (observed : pending_observe pending output = ok (.Observed returned receipt history, updated))
    (snap : continuation_snapshot returned = ok snapshot)
    (prepare : continuation_prepare returned snapshot closure scratch limits = ok (.Ready prepared, afterClosure, afterScratch))
    (probe : prepared_step prepared afterScratch = ok (.Selected second, finalScratch)) :
    PendingValid second ∧ second.retained = returned ∧ second.snapshot.state = returned.owner.state ∧
      second.judgement.query.model.values = Array.to_slice (valuation returned.owner.state) ∧
      second.selection.witness.subject.query.model.values = Array.to_slice (valuation returned.owner.state) ∧
      Eligible returned.owner.state second.action ∧
      remaining returned.owner.state + 1 = remaining pending.retained.owner.state ∧
      runtime_validate receipt returned.owner.state = ok true ∧
      Intuit.Preserves scratch finalScratch 0 3 := by
  obtain ⟨snapValid, snapState⟩ := snapshot_checked returned snapshot snap
  obtain ⟨_, preparationFrame, retained, snapshotSame, preparedValid, _, _, _, _, _⟩ :=
    prepare_checked returned snapshot snapValid closure scratch afterClosure afterScratch limits _ prepare
  obtain ⟨probeFrame, secondRetained, secondSnapshot, _, _, secondValid, _, _, _⟩ :=
    probe_checked prepared preparedValid afterScratch finalScratch _ probe
  have owner : second.retained = returned := secondRetained.trans retained
  have secondState : second.snapshot.state = returned.owner.state := by
    simpa only [owner] using secondValid.state
  have values : second.judgement.query.model.values = Array.to_slice (valuation returned.owner.state) := by
    rw [secondValid.query, secondValid.bound.values, secondValid.snapshot.values, secondState]
  have witnessValues : second.selection.witness.subject.query.model.values =
      Array.to_slice (valuation returned.owner.state) := by
    rw [secondValid.subject, secondValid.bound.values, secondValid.snapshot.values, secondState]
  have frame : Intuit.Preserves afterScratch finalScratch 0 3 := by
    have nodes := preparedValid.bound.nodes
    rw [preparedValid.snapshot.nodes] at nodes
    simpa only [nodes, Array.to_slice, continuation.NODES, Array.make,
      List.length_cons, List.length_nil] using probeFrame
  have facts := observe_checked pending output updated _ observed
  exact ⟨secondValid, owner, secondState, values, witnessValues,
    by simpa only [owner] using secondValid.eligible,
    observed_decrease pending output updated returned receipt history valid.eligible observed,
    facts.2.2.2.2.2.1, Intuit.preserves_trans preparationFrame frame⟩

end Minerva.Verification.Intuitif.Continuation

/-- info: 'Minerva.Verification.Intuitif.Continuation.valuation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Continuation.valuation

/-- info: 'Minerva.Verification.Intuitif.Continuation.SnapshotValid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Continuation.SnapshotValid

/-- info: 'Minerva.Verification.Intuitif.Continuation.Eligible' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Continuation.Eligible

/-- info: 'Minerva.Verification.Intuitif.Continuation.remaining' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Continuation.remaining

/-- info: 'Minerva.Verification.Intuitif.Continuation.updateState' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Continuation.updateState

/-- info: 'Minerva.Verification.Intuitif.Continuation.valuation_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Continuation.valuation_exact

/-- info: 'Minerva.Verification.Intuitif.Continuation.snapshot_constructed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Continuation.snapshot_constructed

/-- info: 'Minerva.Verification.Intuitif.Continuation.matches_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Continuation.matches_exact

/-- info: 'Minerva.Verification.Intuitif.Continuation.matches_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Continuation.matches_false

/-- info: 'Minerva.Verification.Intuitif.Continuation.stale_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Continuation.stale_refusal

/-- info: 'Minerva.Verification.Intuitif.Continuation.eligible_decrease' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Continuation.eligible_decrease

/-- info: 'Minerva.Verification.Intuitif.Continuation.ObservationFacts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Continuation.ObservationFacts

/-- info: 'Minerva.Verification.Intuitif.Continuation.observe_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Continuation.observe_run

/-- info: 'Minerva.Verification.Intuitif.Continuation.observe_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Continuation.observe_checked

/-- info: 'Minerva.Verification.Intuitif.Continuation.observed_decrease' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Continuation.observed_decrease

/-- info: 'Minerva.Verification.Intuitif.Continuation.offeredProbes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Continuation.offeredProbes

/-- info: 'Minerva.Verification.Intuitif.Continuation.firstAction' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Continuation.firstAction

/-- info: 'Minerva.Verification.Intuitif.Continuation.actionAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Continuation.actionAt

/-- info: 'Minerva.Verification.Intuitif.Continuation.QueryBinding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Continuation.QueryBinding

/-- info: 'Minerva.Verification.Intuitif.Continuation.one_world_access' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Continuation.one_world_access

/-- info: 'Minerva.Verification.Intuitif.Continuation.EvaluationContact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Continuation.EvaluationContact

/-- info: 'Minerva.Verification.Intuitif.Continuation.PreparedValid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Continuation.PreparedValid

/-- info: 'Minerva.Verification.Intuitif.Continuation.preparationUsage' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Continuation.preparationUsage

/-- info: 'Minerva.Verification.Intuitif.Continuation.failureUsage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Continuation.failureUsage

/-- info: 'Minerva.Verification.Intuitif.Continuation.PreparationFacts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Continuation.PreparationFacts

/-- info: 'Minerva.Verification.Intuitif.Continuation.prepare_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Continuation.prepare_run

/-- info: 'Minerva.Verification.Intuitif.Continuation.prepare_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Continuation.prepare_checked

/-- info: 'Minerva.Verification.Intuitif.Continuation.offered_eligible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Continuation.offered_eligible

/-- info: 'Minerva.Verification.Intuitif.Continuation.PendingValid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Continuation.PendingValid

/-- info: 'Minerva.Verification.Intuitif.Continuation.ProbeFacts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Continuation.ProbeFacts

/-- info: 'Minerva.Verification.Intuitif.Continuation.probe_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Continuation.probe_run

/-- info: 'Minerva.Verification.Intuitif.Continuation.probe_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Continuation.probe_checked

/-- info: 'Minerva.Verification.Intuitif.Continuation.observed_resume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Continuation.observed_resume

/-- info: 'Minerva.Verification.Intuitif.Continuation.recovery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Continuation.recovery

/-- info: 'Minerva.Verification.Intuitif.Continuation.snapshot_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Continuation.snapshot_checked

/-- info: 'Minerva.Verification.Intuitif.Continuation.observed_prepare_probe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Continuation.observed_prepare_probe
