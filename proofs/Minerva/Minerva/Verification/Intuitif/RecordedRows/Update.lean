import Minerva.Verification.Intuitif.RecordedRows.Protocol

/-!
Actual reads change the recorded graph, cursor and closure evidence separately.
The graph vertices are source rows, not worlds of evidence-update configurations.
Source binding is structural; translation and native adequacy remain external.
-/

namespace Minerva.Verification.Intuitif.RecordedRows.Update

open Aeneas Aeneas.Std Result intuitif_capture recorded_rows recorded_rows_runtime
open MinervaOrder Runtime

set_option maxRecDepth 4096

/-- The complete enabled edge relation of the observed source prefixes. -/
def Edge (owner : Owner) (world target : Nat) : Prop :=
  ∃ index, index < cursor owner.«record» world ∧ ∃ raw,
    slot owner.source world index = some raw ∧ raw.val = target

def system (owner : Owner) : Spine.LTS (Fin 3) Unit where
  step world _ target := Edge owner world.val target.val

/-- Disabled slots and End add no edge, even though their records change. -/
def Added (action : Inspect) (observation : Observation) (world target : Nat) : Prop :=
  match observation with
  | .Step destination => world = action.source.val ∧ target = destination.val
  | .Disabled | .End => False

private theorem changed_edges (owner returned : Owner) (action : Inspect)
    (observation : Observation) (eligible : Eligible owner action)
    (source : returned.source = owner.source)
    (changed : Changed owner action observation returned.«record»)
    (observed : observation = .End ∨ observation =
      slotObservation (slot owner.source action.source.val action.next_slot.val))
    (world target : Nat) (inside : world < 3) :
    Edge returned world target ↔ Edge owner world target ∨ Added action observation world target := by
  have facts := changed world inside
  by_cases selected : world = action.source.val
  · rw [if_pos selected] at facts
    have position : action.next_slot.val = cursor owner.«record» world := by
      simpa only [selected, cursor] using congrArg UScalar.val eligible.2.2
    cases observation with
    | End => simp only [Edge, source, facts.1, Added, or_false]
    | Disabled =>
      have entry : slot owner.source world (cursor owner.«record» world) = none := by
        rcases observed with impossible | observed
        · cases impossible
        · rw [← selected, position] at observed
          cases found : slot owner.source world (cursor owner.«record» world) with
          | none => rfl
          | some raw => rw [found] at observed; cases observed
      simp only [Added, or_false]
      constructor
      · rintro ⟨index, active, raw, found, same⟩
        rw [facts.1] at active
        rw [source] at found
        by_cases prior : index < cursor owner.«record» world
        · exact ⟨index, prior, raw, found, same⟩
        · have last : index = cursor owner.«record» world := by omega
          rw [last, entry] at found
          cases found
      · rintro ⟨index, active, raw, found, same⟩
        exact ⟨index, by rw [facts.1]; omega, raw, by rw [source]; exact found, same⟩
    | Step destination =>
      have entry : slot owner.source world (cursor owner.«record» world) = some destination := by
        rcases observed with impossible | observed
        · cases impossible
        · rw [← selected, position] at observed
          cases found : slot owner.source world (cursor owner.«record» world) with
          | none => rw [found] at observed; cases observed
          | some raw =>
            rw [found] at observed
            cases Observation.Step.inj observed
            rfl
      constructor
      · rintro ⟨index, active, raw, found, same⟩
        rw [facts.1] at active
        rw [source] at found
        by_cases prior : index < cursor owner.«record» world
        · exact Or.inl ⟨index, prior, raw, found, same⟩
        · have last : index = cursor owner.«record» world := by omega
          rw [last, entry] at found
          cases Option.some.inj found
          exact Or.inr ⟨selected, same.symm⟩
      · rintro (⟨index, active, raw, found, same⟩ | ⟨_, same⟩)
        · exact ⟨index, by rw [facts.1]; omega, raw, by rw [source]; exact found, same⟩
        · exact ⟨cursor owner.«record» world, by rw [facts.1]; omega,
            destination, by rw [source]; exact entry, same.symm⟩
  · rw [if_neg selected] at facts
    have absent : ¬Added action observation world target := by
      cases observation <;> simp_all [Added]
    simp only [Edge, source, facts.1, or_iff_left absent]

/-- Every edge change is derived from an actual successful captured read. -/
theorem observed_edges (owner : Owner) (valid : OwnerValid owner) (action : Inspect)
    (output updated : Slice Observation) (work : Std.Usize) (returned : Owner) (receipt : Receipt)
    (executed : rows_owner_inspect owner action output work = ok (.Observed returned receipt, updated))
    (world target : Nat) (inside : world < 3) :
    Edge returned world target ↔ Edge owner world target ∨ Added action receipt.observation world target := by
  obtain ⟨eligible, _, _, source, _, _, changed, observed⟩ :=
    inspect_checked owner valid action output work _ executed
  exact changed_edges owner returned action receipt.observation eligible source changed observed world target inside

/-- The actual output, full record, receipt and source remain part of the contact. -/
theorem inspect_contact (owner : Owner) (valid : OwnerValid owner) (action : Inspect)
    (output : Slice Observation) (work : Std.Usize) :
    ∃ pair, rows_owner_inspect owner action output work = ok pair ∧
      InspectionOutcome owner action output work pair ∧
      match pair.1 with
      | .Failed returned _ => returned = owner ∧ pair.2 = output
      | .Observed returned receipt => OwnerValid returned ∧ returned.source = owner.source ∧
          returned.source.values = owner.source.values ∧
          ∀ world, world < 3 → ∀ target,
            Edge returned world target ↔ Edge owner world target ∨ Added action receipt.observation world target := by
  obtain ⟨⟨answer, updated⟩, executed, checked⟩ := inspect_run owner valid action output work
  refine ⟨(answer, updated), executed, checked, ?_⟩
  cases answer with
  | Failed returned error => exact ⟨checked.1, checked.2.1⟩
  | Observed returned receipt =>
    have facts := observed_valid owner valid action output updated work returned receipt executed
    exact ⟨facts.1, facts.2.1, congrArg Source.values facts.2.1,
      fun world inside target => observed_edges owner valid action output updated work returned receipt executed world target inside⟩

/-- Actual constructor/query contact identifies the same edge relation. -/
theorem query_edges {owner : Owner} {snapshot : Snapshot} {subject : intuit.frontier.FrontierQuery}
    (binding : Presentation.QueryBinding owner snapshot subject)
    (world target : Fin subject.query.model.frame.worlds.val) :
    (Presentation.canonicalPresentation binding).system.step world () target ↔
      Edge owner world.val target.val := by
  rw [Presentation.recorded_step_iff binding]
  simp only [Edge, binding.snapshot.source, binding.snapshot.record]

private theorem reach_mono {before after : Spine.LTS (Fin 3) Unit}
    (edges : ∀ world target, before.step world () target → after.step world () target)
    {world target : Fin 3} (reachable : before.Reach world target) : after.Reach world target := by
  induction reachable with
  | refl => exact Spine.LTS.Reach.refl after _
  | tail prior move ih =>
    obtain ⟨label, step⟩ := move
    cases label
    exact Spine.LTS.Reach.tail ih (edges _ _ step)

theorem observed_reach_mono (owner : Owner) (valid : OwnerValid owner) (action : Inspect)
    (output updated : Slice Observation) (work : Std.Usize) (returned : Owner) (receipt : Receipt)
    (executed : rows_owner_inspect owner action output work = ok (.Observed returned receipt, updated))
    (world target : Fin 3) :
    (system owner).Reach world target → (system returned).Reach world target :=
  reach_mono (fun source destination edge =>
    (observed_edges owner valid action output updated work returned receipt executed
      source.val destination.val source.isLt).mpr (Or.inl edge))

/-- The new reachability is exactly closure of the old edges plus the observed edge. -/
theorem observed_reach_iff (owner : Owner) (valid : OwnerValid owner) (action : Inspect)
    (output updated : Slice Observation) (work : Std.Usize) (returned : Owner) (receipt : Receipt)
    (executed : rows_owner_inspect owner action output work = ok (.Observed returned receipt, updated))
    (world target : Fin 3) :
    (system returned).Reach world target ↔
      Relation.ReflTransGen (fun source destination : Fin 3 =>
        Edge owner source.val destination.val ∨ Added action receipt.observation source.val destination.val)
        world target := by
  have equal : (system returned).Move = (fun source destination : Fin 3 =>
      Edge owner source.val destination.val ∨ Added action receipt.observation source.val destination.val) := by
    funext source destination
    apply propext
    change (∃ label : Unit, Edge returned source.val destination.val) ↔ _
    rw [show (∃ label : Unit, Edge returned source.val destination.val) ↔
      Edge returned source.val destination.val from ⟨fun ⟨_, edge⟩ => edge, fun edge => ⟨(), edge⟩⟩]
    exact observed_edges owner valid action output updated work returned receipt executed source.val destination.val source.isLt
  change Relation.ReflTransGen (system returned).Move world target ↔ _
  rw [equal]

theorem quiet_reach_iff (owner : Owner) (valid : OwnerValid owner) (action : Inspect)
    (output updated : Slice Observation) (work : Std.Usize) (returned : Owner) (receipt : Receipt)
    (executed : rows_owner_inspect owner action output work = ok (.Observed returned receipt, updated))
    (quiet : receipt.observation = .Disabled ∨ receipt.observation = .End) (world target : Fin 3) :
    (system returned).Reach world target ↔ (system owner).Reach world target := by
  have noAdded : ∀ source target, ¬Added action receipt.observation source target := by
    rcases quiet with disabled | ended
    · simp [disabled, Added]
    · simp [ended, Added]
  constructor
  · apply reach_mono
    intro source destination edge
    exact ((observed_edges owner valid action output updated work returned receipt executed
      source.val destination.val source.isLt).mp edge).resolve_right (noAdded _ _)
  · exact observed_reach_mono owner valid action output updated work returned receipt executed world target

/-- End seals precisely its selected row; the other observations preserve closure. -/
theorem observed_sealed (owner : Owner) (valid : OwnerValid owner) (action : Inspect)
    (output updated : Slice Observation) (work : Std.Usize) (returned : Owner) (receipt : Receipt)
    (executed : rows_owner_inspect owner action output work = ok (.Observed returned receipt, updated))
    (world : Nat) (inside : world < 3) :
    exhausted returned.«record» world = true ↔ exhausted owner.«record» world = true ∨
      (world = action.source.val ∧ receipt.observation = .End) := by
  have changed := (inspect_checked owner valid action output work _ executed).2.2.2.2.2.2.1
  have facts := changed world inside
  by_cases selected : world = action.source.val
  · rw [if_pos selected] at facts
    cases observation : receipt.observation with
    | End =>
      rw [observation] at facts
      exact ⟨fun _ => Or.inr ⟨selected, rfl⟩, fun _ => facts.2.1⟩
    | Disabled => rw [observation] at facts; simp [facts.2.1, facts.2.2.2]
    | Step destination => rw [observation] at facts; simp [facts.2.1, facts.2.2.2]
  · rw [if_neg selected] at facts
    simp [facts.2, selected]

/-- Before and after canonical presentations are tied to their actual owner records. -/
theorem query_update {owner returned : Owner} {before after : Snapshot}
    {beforeQuery afterQuery : intuit.frontier.FrontierQuery}
    (beforeBinding : Presentation.QueryBinding owner before beforeQuery)
    (afterBinding : Presentation.QueryBinding returned after afterQuery)
    (action : Inspect) (output updated : Slice Observation) (work : Std.Usize) (receipt : Receipt)
    (executed : rows_owner_inspect owner action output work = ok (.Observed returned receipt, updated))
    (beforeWorld beforeTarget : Fin beforeQuery.query.model.frame.worlds.val)
    (afterWorld afterTarget : Fin afterQuery.query.model.frame.worlds.val)
    (worlds : beforeWorld.val = afterWorld.val) (targets : beforeTarget.val = afterTarget.val) :
    (Presentation.canonicalPresentation afterBinding).system.step afterWorld () afterTarget ↔
      (Presentation.canonicalPresentation beforeBinding).system.step beforeWorld () beforeTarget ∨
        Added action receipt.observation afterWorld.val afterTarget.val := by
  rw [query_edges beforeBinding, query_edges afterBinding, worlds, targets]
  apply observed_edges owner beforeBinding.snapshot.valid action output updated work returned receipt executed
  simpa only [afterBinding.worlds, UScalar.ofNatCore_val_eq] using afterWorld.isLt

/-- Consumer observation retains the historical snapshot and actual successor. -/
theorem observe_contact (pending : Pending) (count : Nat) (receipts : List Receipt)
    (origin : History pending.retained.owner count receipts)
    (output updated : Slice Observation) (work : Std.Usize)
    (returned : Continuation) (receipt : Receipt) (historical : recorded_rows.History)
    (executed : rows_observe pending output work = ok (.Observed returned receipt historical, updated)) :
    History returned.owner (count + 1) (receipt :: receipts) ∧
      historical.snapshot = pending.snapshot ∧ historical.judgement = pending.judgement ∧
      historical.receipt = receipt ∧ returned.owner.source = pending.retained.owner.source ∧
      ∀ world, world < 3 → ∀ target,
        Edge returned.owner world target ↔ Edge pending.retained.owner world target ∨
          Added pending.action receipt.observation world target := by
  have facts := Protocol.observe_checked pending (history_valid _ _ _ origin) output updated work _ executed
  have retained := Protocol.observed_history pending count receipts origin output updated work returned receipt historical executed
  exact ⟨retained.1, retained.2.1, retained.2.2.1, retained.2.2.2.2.2,
    facts.2.1.2.2.2.1, fun world inside target =>
      observed_edges _ (history_valid _ _ _ origin) _ output updated work returned.owner receipt
        facts.1 world target inside⟩

/-- Successful receipts enumerate exactly the observed edges; failures add no receipt. -/
theorem history_edges (owner : Owner) (count : Nat) (receipts : List Receipt)
    (history : History owner count receipts) (world target : Nat) (inside : world < 3) :
    Edge owner world target ↔ ∃ receipt ∈ receipts, Added receipt.action receipt.observation world target := by
  induction history with
  | start lengths slots values source initial admitted constructed =>
    have same : initial = Runtime.initial source := Result.ok.inj (constructed.symm.trans (owner_new source))
    rw [same]
    have cases : world = 0 ∨ world = 1 ∨ world = 2 := by omega
    rcases cases with rfl | rfl | rfl <;> simp [Edge, Runtime.initial, cursor, Array.repeat]
  | @observed before count receipts action output work returned receipt updated history executed ih =>
    have edge := observed_edges before (history_valid _ _ _ history) action output updated work returned receipt executed world target inside
    have receiptEq := (inspect_checked before (history_valid _ _ _ history) action output work _ executed).2.2.2.2.1
    have actionEq : receipt.action = action := congrArg Receipt.action receiptEq
    rw [edge, ih]
    simp only [List.mem_cons, exists_eq_or_imp, actionEq]
    exact or_comm
  | @failed before count receipts action output work returned error updated history executed ih =>
    have same := (failed_owner before (history_valid _ _ _ history) action output updated work returned error executed).1
    subst returned
    exact ih

/-- Failed attempts occur in History but not in its successful-read count or receipt list. -/
theorem history_contact (owner : Owner) (count : Nat) (receipts : List Receipt)
    (history : History owner count receipts) :
    OwnerValid owner ∧ count ≤ 9 ∧
      rows_source owner.source.lengths owner.source.slots owner.source.values = ok (.Ok owner.source) ∧
      (∀ receipt ∈ receipts, ReceiptValid receipt ∧ receipt.source = owner.source) ∧
      (∀ world, world < 3 → ∀ target,
        Edge owner world target ↔ ∃ receipt ∈ receipts, Added receipt.action receipt.observation world target) ∧
      (∀ world, world < 3 → exhausted owner.«record» world = true →
        ∃ receipt ∈ receipts, receipt.source = owner.source ∧ receipt.action.source.val = world ∧
          receipt.action.next_slot.val = length owner.source world ∧ receipt.observation = .End) :=
  ⟨history_valid owner count receipts history, productive_bound owner count receipts history,
    history_source_origin owner count receipts history, history_receipts_valid owner count receipts history,
    fun world inside target => history_edges owner count receipts history world target inside,
    fun world inside ended => history_end_coordinate owner count receipts history world inside ended⟩

theorem history_reach_iff (owner : Owner) (count : Nat) (receipts : List Receipt)
    (history : History owner count receipts) (world target : Fin 3) :
    (system owner).Reach world target ↔
      Relation.ReflTransGen (fun source destination : Fin 3 =>
        ∃ receipt ∈ receipts, Added receipt.action receipt.observation source.val destination.val) world target := by
  have equal : (system owner).Move = (fun source destination : Fin 3 =>
      ∃ receipt ∈ receipts, Added receipt.action receipt.observation source.val destination.val) := by
    funext source destination
    apply propext
    change (∃ label : Unit, Edge owner source.val destination.val) ↔ _
    exact ⟨fun ⟨_, edge⟩ => (history_edges owner count receipts history source.val destination.val source.isLt).mp edge,
      fun edges => ⟨(), (history_edges owner count receipts history source.val destination.val source.isLt).mpr edges⟩⟩
  change Relation.ReflTransGen (system owner).Move world target ↔ _
  rw [equal]

end Minerva.Verification.Intuitif.RecordedRows.Update

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Update.Edge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Update.Edge

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Update.system' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Update.system

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Update.Added' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Update.Added

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Update.observed_edges' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Update.observed_edges

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Update.inspect_contact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Update.inspect_contact

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Update.query_edges' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Update.query_edges

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Update.observed_reach_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Update.observed_reach_mono

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Update.observed_reach_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Update.observed_reach_iff

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Update.quiet_reach_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Update.quiet_reach_iff

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Update.observed_sealed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Update.observed_sealed

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Update.query_update' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Update.query_update

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Update.observe_contact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Update.observe_contact

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Update.history_edges' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Update.history_edges

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Update.history_contact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Update.history_contact

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Update.history_reach_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Update.history_reach_iff
