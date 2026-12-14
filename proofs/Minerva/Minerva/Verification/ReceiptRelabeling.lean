import Minerva.Experiments.FutureEvidence.FutureEvidenceGateSourceOriginQuotient
import Minerva.Verification.NestedLetReplay

/-! Private invocation relabeling of a supplied source/native replay.
The native getter, execution, store, handle and provider stay fixed. -/

namespace Minerva.Verification.ReceiptRelabeling

open Aeneas Aeneas.Std Result affectio vav_core
open Minerva.Experiments.FutureEvidence.GateSource
open Minerva.Verification.NestedLetReplay
open vave.continuation.sequence

variable (ρ : Nat ≃ Nat)

def contact (pair : Contact) : Contact := (pair.1.relabel ρ, pair.2)

def pause {I E : Type} (p : Pause I E) : Pause I E := { p with request := p.request.relabel ρ }

def retry {I : Type} (r : Retry I) : Retry I := (r.1.relabel ρ, r.2)

private theorem source_pairs {journal pairs} (paired : SourcePairs journal pairs) :
    SourcePairs (journal.relabel ρ) (pairs.map (contact ρ)) := by
  induction paired with
  | empty invocation => exact .empty (ρ invocation)
  | append prior entry receipt retained ih =>
    simpa only [List.map_append, List.map_cons, List.map_nil, contact, Origin.Journal.relabel_append,
      Origin.Journal.relabel_issued] using
      SourcePairs.append ih entry receipt retained

private theorem paired_receipt {execution pairs c index receipt}
    (paired : PairedReceipt execution pairs c index receipt) :
    PairedReceipt execution (pairs.map (contact ρ)) (c.relabel ρ) index receipt := by
  refine ⟨paired.ordinal, ?_, paired.retained, paired.installed⟩
  simp only [List.getElem?_map, paired.paired, Option.map_some, contact]

private theorem all_origins {origin : Option Origin.Commit} {P Q : Origin.Commit → Prop}
    (source : ∀ c, origin = some c → P c) (lift : ∀ c, P c → Q (c.relabel ρ)) :
    ∀ c, origin.map (Origin.Commit.relabel ρ) = some c → Q c := by
  intro c found
  obtain ⟨old, present, rfl⟩ := Option.map_eq_some_iff.mp found
  exact lift old (source old present)

private theorem origin_agrees {origin execution pairs} (agrees : OriginAgrees origin execution pairs) :
    OriginAgrees (origin.map (Origin.Commit.relabel ρ)) execution (pairs.map (contact ρ)) := by
  intro c found
  obtain ⟨old, present, rfl⟩ := Option.map_eq_some_iff.mp found
  obtain ⟨index, receipt, paired⟩ := agrees old present
  exact ⟨index, receipt, paired_receipt ρ paired⟩

/-- The same generated record getter returns the same native witness and ordered fields. -/
theorem record_return {observed result execution pairs}
    (agrees : RecordReturnAgrees observed result execution pairs) :
    RecordReturnAgrees observed (result.relabel ρ) execution (pairs.map (contact ρ)) :=
  ⟨paired_receipt ρ agrees.1, agrees.2⟩

private theorem provenance {sort : Origin.Ty} {observed : Observation sort}
    {result : Origin.Returned sort} {execution pairs}
    (agrees : ReturnProvenance observed result execution pairs) :
    ReturnProvenance observed (result.relabel ρ) execution (pairs.map (contact ρ)) := by
  cases sort with
  | bit => exact origin_agrees ρ agrees
  | record => exact ⟨record_return ρ agrees.1, origin_agrees ρ agrees.2⟩
  | display =>
    exact ⟨origin_agrees ρ agrees.1, all_origins ρ agrees.2 (fun _ h => h)⟩
  | binding =>
    exact ⟨origin_agrees ρ agrees.1, origin_agrees ρ agrees.2.1,
      all_origins ρ agrees.2.2 (fun _ h => h)⟩

private theorem request_matches {I : Type} {request cut} (h : Matches (I := I) request cut) :
    Matches (request.relabel ρ) cut := ⟨h.ordinal, h.pending⟩

private theorem segment {I E : Type} {sort : Origin.Ty} {invoker : vave.continuation.protected.Invoker I E}
    {start limits} {demand : Origin.Demand sort} {progress store provider attempts pauses}
    (seg : Segment invoker start limits demand progress store provider attempts pauses) :
    Segment invoker start limits (demand.relabel ρ) progress store provider attempts (pauses.map (pause ρ)) := by
  cases seg with
  | stopped => exact .stopped
  | paused prior matching denied => exact .paused prior (request_matches ρ matching) denied

/-- Renaming every source occurrence in one replay preserves all native calls,
including their denials, and the independently supplied native result observation. -/
theorem matched_relabel {I E : Type} {sort : Origin.Ty} {invoker : vave.continuation.protected.Invoker I E}
    {limited} {observed : Observation sort} {demand cursor prior pauses retries contacts result journal ending}
    (run : Matched invoker limited observed demand cursor prior pauses retries contacts result journal ending) :
    Matched invoker limited observed (demand.relabel ρ) cursor (prior.map (contact ρ))
      (pauses.map (pause ρ)) (retries.map (retry ρ)) (contacts.map (contact ρ))
      (result.relabel ρ) (journal.relabel ρ) ending := by
  induction run with
  | done completed source native returns =>
    apply Matched.done completed (source_pairs ρ source) _ (provenance ρ returns)
    simpa only [List.map_map, Function.comp_def, contact] using native
  | retry matching denied _ ih =>
    exact .retry (request_matches ρ matching) denied ih
  | enter matching snapshot entered seg _ ih =>
    simp only [List.map_append, List.map_cons, List.map_nil] at ih ⊢
    exact .enter (request_matches ρ matching) snapshot entered (segment ρ seg) ih

/-- The native caller specifies the initial cursor, its receipts, the whole
suffix of entered receipts, the terminal execution and its result observation. -/
def NativeReplay {I E : Type} {sort : Origin.Ty} (invoker : vave.continuation.protected.Invoker I E)
    (limited : desc.prepared.Limits) (observed : Observation sort) (prepared : Prepared)
    (entry : desc.Handle) (cursor : Cursor I)
    (incoming entered : List desc.prepared.Receipt) (ending : Finished I) (demand : Origin.Demand sort) : Prop :=
  ∃ prior pauses retries contacts result journal,
    PairedHistory prepared entry demand.journal cursor prior ∧
    prior.map Prod.snd = incoming ∧ contacts.map Prod.snd = entered ∧
    Matched invoker limited observed demand cursor prior pauses retries contacts result journal ending

/-- The supplied native observation factors through the orbit of the complete
source demand, also at an open cut with an incoming native receipt prefix. -/
theorem native_replay_descends {I E : Type} {sort : Origin.Ty} (invoker : vave.continuation.protected.Invoker I E)
    (limited : desc.prepared.Limits) (observed : Observation sort) (prepared : Prepared)
    (entry : desc.Handle) (cursor : Cursor I)
    (incoming entered : List desc.prepared.Receipt) (ending : Finished I) (anchors : List Origin.Anchor) :
    ∃ replay : Origin.Demand.Orbit anchors sort → Prop, ∀ demand,
      replay (Origin.Demand.Orbit.of anchors demand) ↔
        NativeReplay invoker limited observed prepared entry cursor incoming entered ending demand := by
  let realizes := NativeReplay invoker limited observed prepared entry cursor incoming entered ending
  have transport (rename : Nat ≃ Nat) {demand} (h : realizes demand) : realizes (demand.relabel rename) := by
    obtain ⟨prior, pauses, retries, contacts, result, journal, aligned, before, after, run⟩ := h
    refine ⟨_, _, _, _, _, _, ?_, ?_, ?_, matched_relabel rename run⟩
    · have frame : (demand.relabel rename).journal = demand.journal.relabel rename := by
        cases demand <;> rfl
      rw [frame]
      exact ⟨source_pairs rename aligned.source, by
        simpa only [List.map_map, Function.comp_def, contact] using aligned.native⟩
    · simpa only [List.map_map, Function.comp_def, contact] using before
    · simpa only [List.map_map, Function.comp_def, contact] using after
  refine ⟨Quotient.lift realizes ?_, fun _ => Iff.rfl⟩
  rintro left _ ⟨rename, _, rfl⟩
  apply propext
  refine ⟨transport rename, fun h => ?_⟩
  simpa only [Origin.Demand.relabel_symm] using transport rename.symm h

open Minerva.Verification.Vave.ReceiptIndexedBind in
/-- The first native resume commits once and encounters an initial denial at
the second request. Each of the `count` scheduled retries then denies at that
same native cut. Both source invocations realize this schedule, both entered
receipts, and the slot-zero historical getter. -/
theorem short_replay (selection : Origin.Selection) (short : selection.display = .short)
    (endpoint : Origin.Endpoint) (capture : Bool) (invocation count : Nat)
    (anchors : List Origin.Anchor) (fixed : Origin.FixesPublic ρ anchors) :
    ∃ (closed : Closed selection endpoint capture invocation count) (initialPause : Pause Unit Unit),
      let native := closed.native
      let code := Origin.endpointProgram endpoint capture selection
      let journal : Origin.Journal := ⟨invocation, []⟩
      let output := Origin.endpointExecution endpoint capture selection journal
      let original := code.demand .empty journal
      let renamed := code.demand .empty ⟨ρ invocation, []⟩
      let start : Cursor Unit := .live ⟨native.start, closed.before, ()⟩
      let suspended : Live Unit := ⟨native.paused, native.middle, ()⟩
      let ending : Finished Unit := ⟨native.execution, native.after, ()⟩
      let getter : Observation .record := ⟨0#usize, native.value⟩
      let retries : List (Retry Unit) := List.replicate count (⟨invocation, 1⟩, suspended)
      let contacts : List Contact := output.events.zip [native.first, native.second]
      let realizes := NativeReplay (sort := .record) Examples.invoker Examples.small ⟨0#usize, native.value⟩
        native.start.prepared native.start.attempted start [] [native.first, native.second] ending
      initialPause.before = suspended ∧ initialPause.afterStore = native.middle ∧
      initialPause.limits = Examples.small ∧ initialPause.error = .PrefixLimit ∧
      Matched Examples.invoker Examples.small getter original start [] [initialPause] retries contacts
        output.result output.finish ending ∧
      Matched Examples.invoker Examples.small getter renamed start []
        [pause ρ initialPause] (retries.map (retry ρ)) (contacts.map (contact ρ))
        (output.result.relabel ρ) (output.finish.relabel ρ) ending ∧
      (retries.map (retry ρ)).length = count ∧
      retries.map (retry ρ) = List.replicate count (⟨ρ invocation, 1⟩, suspended) ∧
      (contacts.map (contact ρ)).map Prod.snd = [native.first, native.second] ∧
      Residual.record_for_tail native.paused 0#usize = ok (some native.value) ∧
      Execution.record_for_tail native.execution 0#usize = ok (some native.value) ∧
      native.value.witness = native.first ∧
      Journal.receipt native.execution.journal 0#usize = ok (some native.first) ∧
      Journal.receipt native.execution.journal 1#usize = ok (some native.second) ∧
      ∃ replay : Origin.Demand.Orbit anchors .record → Prop,
        (∀ demand, replay (Origin.Demand.Orbit.of anchors demand) ↔ realizes demand) ∧
        replay (Origin.Demand.Orbit.of anchors original) ∧ replay (Origin.Demand.Orbit.of anchors renamed) := by
  obtain ⟨closed⟩ := closed_exists_with_retries selection short endpoint capture invocation count
  let native := closed.native
  let code := Origin.endpointProgram endpoint capture selection
  let journal : Origin.Journal := ⟨invocation, []⟩
  let output := Origin.endpointExecution endpoint capture selection journal
  let start : Cursor Unit := .live ⟨native.start, closed.before, ()⟩
  let suspended : Live Unit := ⟨native.paused, native.middle, ()⟩
  let ending : Finished Unit := ⟨native.execution, native.after, ()⟩
  let getter : Observation .record := ⟨0#usize, native.value⟩
  let retries : List (Retry Unit) := List.replicate count (⟨invocation, 1⟩, suspended)
  let contacts : List Contact := output.events.zip [native.first, native.second]
  have originalPause : ∃ (initialPause : Pause Unit Unit),
      Matched Examples.invoker Examples.small getter (code.demand .empty journal) start []
        [initialPause] retries contacts output.result output.finish ending ∧
      initialPause.before = suspended ∧ initialPause.afterStore = native.middle ∧
      initialPause.limits = Examples.small ∧ initialPause.error = .PrefixLimit :=
    ⟨_, closed.matched, rfl, rfl, rfl, rfl⟩
  obtain ⟨initialPause, originalRun, nativeCut, pausedStore, pausedLimits, pausedError⟩ := originalPause
  have renamedRun := matched_relabel ρ originalRun
  rw [Origin.Code.demand_relabel] at renamedRun
  have retryCount : (retries.map (retry ρ)).length = count := by
    simp [retries]
  have renamedRetries :
      retries.map (retry ρ) = List.replicate count (⟨ρ invocation, 1⟩, suspended) := by
    simp only [retries, List.map_replicate, retry, Origin.Anchor.relabel]
  obtain ⟨replay, iff_replay⟩ := native_replay_descends (sort := .record) Examples.invoker Examples.small
    getter native.start.prepared native.start.attempted start [] [native.first, native.second] ending anchors
  have original : replay (Origin.Demand.Orbit.of anchors (code.demand .empty journal)) :=
    (iff_replay _).mpr ⟨[], _, _, _, _, _, ⟨SourcePairs.empty invocation, closed.native.startCut⟩,
      rfl, rfl, originalRun⟩
  have renamed : replay (Origin.Demand.Orbit.of anchors
      (code.demand (Origin.Env.empty.relabel ρ) (journal.relabel ρ))) := by
    rwa [Origin.Code.demand_orbit ρ code .empty journal fixed]
  exact ⟨closed, initialPause, nativeCut, pausedStore, pausedLimits, pausedError,
    originalRun, renamedRun, retryCount, renamedRetries, rfl, native.read, native.readAfter,
    native.observes.witness, native.order.1, native.order.2, replay, iff_replay, original, renamed⟩

end Minerva.Verification.ReceiptRelabeling

/-- info: 'Minerva.Verification.ReceiptRelabeling.record_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptRelabeling.record_return

/-- info: 'Minerva.Verification.ReceiptRelabeling.matched_relabel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptRelabeling.matched_relabel

/-- info: 'Minerva.Verification.ReceiptRelabeling.native_replay_descends' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptRelabeling.native_replay_descends

/-- info: 'Minerva.Verification.ReceiptRelabeling.short_replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptRelabeling.short_replay
