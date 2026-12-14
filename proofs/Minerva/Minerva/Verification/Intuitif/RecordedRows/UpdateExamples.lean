import Minerva.Verification.Intuitif.RecordedRows.Update

/-! Captured read controls distinguish graph growth from owner eligibility and closure. -/

namespace Minerva.Verification.Intuitif.RecordedRows.UpdateExamples

open Aeneas Aeneas.Std Result intuitif_capture recorded_rows_runtime
open MinervaOrder MinervaOrder.Intuitionistic Runtime Update

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

private def lengths : Array Std.Usize 3#usize := Array.make 3#usize [2#usize, 0#usize, 0#usize]
private def slots : Array (Option Std.Usize) 6#usize :=
  Array.make 6#usize [none, some 1#usize, none, none, none, none]
private def values : Array Bool 3#usize := Array.make 3#usize [false, true, false]
private def source : Source := ⟨lengths, slots, values⟩
private def ownerAt (source : Source) (position : Std.Usize) (closed : Bool := false) : Owner :=
  ⟨source, ⟨Array.make 3#usize [position, 0#usize, 0#usize], Array.make 3#usize [closed, false, false]⟩⟩
private def output : Slice Observation := ⟨[.End, .Step 99#usize], by scalar_tac⟩
private def disabledOutput : Slice Observation := ⟨[.Disabled, .Step 99#usize], by scalar_tac⟩
private def stepOutput : Slice Observation := ⟨[.Step 1#usize, .Step 99#usize], by scalar_tac⟩
private def disabledReceipt : Receipt :=
  ⟨source, ⟨0#usize, 0#usize⟩, .Disabled, (initial source).«record», (ownerAt source 1#usize).«record»⟩
private def stepReceipt : Receipt :=
  ⟨source, ⟨0#usize, 1#usize⟩, .Step 1#usize, (ownerAt source 1#usize).«record», (ownerAt source 2#usize).«record»⟩
private def endReceipt : Receipt :=
  ⟨source, ⟨0#usize, 2#usize⟩, .End, (ownerAt source 2#usize).«record», (ownerAt source 2#usize true).«record»⟩

private theorem source_valid : SourceValid source := by
  intro world inside
  have cases : world = 0 ∨ world = 1 ∨ world = 2 := by omega
  rcases cases with rfl | rfl | rfl
  · change 2 ≤ 2 ∧ ∀ index, index < 2 → SlotValid source 0 index
    refine ⟨by omega, ?_⟩
    intro index bound
    have positions : index = 0 ∨ index = 1 := by omega
    rcases positions with rfl | rfl <;> simp [SlotValid, slot, value, source, slots, values, Array.make]
  · change 0 ≤ 2 ∧ ∀ index, index < 0 → SlotValid source 1 index
    simp
  · change 0 ≤ 2 ∧ ∀ index, index < 0 → SlotValid source 2 index
    simp

private theorem admitted : rows_source lengths slots values = ok (.Ok source) := by
  obtain ⟨answer, run, checked⟩ := source_new lengths slots values
  cases answer with
  | Err error => exact False.elim (checked source_valid)
  | Ok admitted => simpa only [checked.1, source] using run

private theorem origin : History (initial source) 0 [] :=
  .start lengths slots values source (initial source) admitted (owner_new source)

private theorem disabled_run :
    rows_owner_inspect (initial source) ⟨0#usize, 0#usize⟩ output 1#usize =
      ok (.Observed (ownerAt source 1#usize) disabledReceipt, disabledOutput) := by
  have eligible : Eligible (initial source) ⟨0#usize, 0#usize⟩ := by
    simp [Eligible, initial, exhausted, Array.repeat]
  obtain ⟨next, increment, run⟩ := inspect_slot (initial source) (history_valid _ _ _ origin)
    ⟨0#usize, 0#usize⟩ output 1#usize eligible (by decide) (by decide) (by decide)
  have same : next = 1#usize := UScalar.eq_of_val_eq (by simpa using increment)
  subst next
  simpa [ownerAt, disabledReceipt, disabledOutput, initial, advance, slot, slotObservation,
    source, slots, output, Array.repeat, Array.make, Aeneas.Std.Array.set, Slice.setAtNat] using run

private theorem disabled_history : History (ownerAt source 1#usize) 1 [disabledReceipt] :=
  .observed origin disabled_run

private theorem step_run :
    rows_owner_inspect (ownerAt source 1#usize) ⟨0#usize, 1#usize⟩ disabledOutput 1#usize =
      ok (.Observed (ownerAt source 2#usize) stepReceipt, stepOutput) := by
  have eligible : Eligible (ownerAt source 1#usize) ⟨0#usize, 1#usize⟩ := by
    simp [Eligible, ownerAt, exhausted, Array.make]
  obtain ⟨next, increment, run⟩ := inspect_slot (ownerAt source 1#usize) (history_valid _ _ _ disabled_history)
    ⟨0#usize, 1#usize⟩ disabledOutput 1#usize eligible (by decide) (by decide) (by decide)
  have same : next = 2#usize := UScalar.eq_of_val_eq (by simpa using increment)
  subst next
  simpa [ownerAt, stepReceipt, stepOutput, disabledOutput, advance, slot, slotObservation,
    source, slots, Array.make, Aeneas.Std.Array.set, Slice.setAtNat] using run

private theorem step_history : History (ownerAt source 2#usize) 2 [stepReceipt, disabledReceipt] :=
  .observed disabled_history step_run

private theorem end_run :
    rows_owner_inspect (ownerAt source 2#usize) ⟨0#usize, 2#usize⟩ stepOutput 1#usize =
      ok (.Observed (ownerAt source 2#usize true) endReceipt, output) := by
  have eligible : Eligible (ownerAt source 2#usize) ⟨0#usize, 2#usize⟩ := by
    simp [Eligible, ownerAt, exhausted, Array.make]
  simpa [ownerAt, endReceipt, sealRecord, stepOutput, output, Array.make, Aeneas.Std.Array.set, Slice.setAtNat] using
    inspect_end (ownerAt source 2#usize) ⟨0#usize, 2#usize⟩ stepOutput 1#usize eligible
      (by decide) (by decide) (by decide)

theorem disabled_cursor_and_graph :
    rows_owner_inspect (initial source) ⟨0#usize, 0#usize⟩ output 1#usize =
      ok (.Observed (ownerAt source 1#usize) disabledReceipt, disabledOutput) ∧
      cursor (ownerAt source 1#usize).«record» 0 = 1 ∧
      ¬Eligible (ownerAt source 1#usize) ⟨0#usize, 0#usize⟩ ∧
      (∀ world target : Fin 3, (system (ownerAt source 1#usize)).Reach world target ↔
        (system (initial source)).Reach world target) ∧
      exhausted (ownerAt source 1#usize).«record» 0 = false := by
  exact ⟨disabled_run, by decide, by simp [Eligible, ownerAt, exhausted, Array.make],
    fun world target => quiet_reach_iff _ (history_valid _ _ _ origin) _ _ _ _ _ _ disabled_run
      (Or.inl rfl) world target, by decide⟩

theorem end_closure_and_graph :
    rows_owner_inspect (ownerAt source 2#usize) ⟨0#usize, 2#usize⟩ stepOutput 1#usize =
      ok (.Observed (ownerAt source 2#usize true) endReceipt, output) ∧
      (∀ world target : Fin 3, (system (ownerAt source 2#usize true)).Reach world target ↔
        (system (ownerAt source 2#usize)).Reach world target) ∧
      exhausted (ownerAt source 2#usize true).«record» 0 = true ∧
      exhausted (ownerAt source 2#usize true).«record» 1 = false ∧
      exhausted (ownerAt source 2#usize true).«record» 2 = false ∧
      Eligible (ownerAt source 2#usize) ⟨0#usize, 2#usize⟩ ∧
      ¬Eligible (ownerAt source 2#usize true) ⟨0#usize, 2#usize⟩ := by
  exact ⟨end_run, fun world target => quiet_reach_iff _ (history_valid _ _ _ step_history)
    _ _ _ _ _ _ end_run (Or.inr rfl) world target, by decide, by decide, by decide,
    by simp [Eligible, ownerAt, exhausted, Array.make], by simp [Eligible, ownerAt, exhausted, Array.make]⟩

/-- The refusal is an actual history step, but contributes no successful receipt. -/
theorem refusal_retry_two_reads :
    rows_owner_inspect (initial source) ⟨0#usize, 0#usize⟩ output 0#usize =
      ok (.Failed (initial source) (.Refused .Work), output) ∧
      rows_owner_inspect (initial source) ⟨0#usize, 0#usize⟩ output 1#usize =
        ok (.Observed (ownerAt source 1#usize) disabledReceipt, disabledOutput) ∧
      rows_owner_inspect (ownerAt source 1#usize) ⟨0#usize, 1#usize⟩ disabledOutput 1#usize =
        ok (.Observed (ownerAt source 2#usize) stepReceipt, stepOutput) ∧
      History (ownerAt source 2#usize) 2 [stepReceipt, disabledReceipt] ∧
      (ownerAt source 2#usize).source = source ∧ stepOutput.val.getD 1 .End = .Step 99#usize := by
  have eligible : Eligible (initial source) ⟨0#usize, 0#usize⟩ := by
    simp [Eligible, initial, exhausted, Array.repeat]
  have refused := refuse_work (initial source) ⟨0#usize, 0#usize⟩ output eligible
  have retry : History (initial source) 0 [] := .failed origin refused
  exact ⟨refused, disabled_run, step_run, .observed (.observed retry disabled_run) step_run, rfl, rfl⟩

private theorem initial_empty_edges (source : Source) (world target : Nat) (inside : world < 3) :
    ¬Edge (initial source) world target := by
  have cases : world = 0 ∨ world = 1 ∨ world = 2 := by omega
  rcases cases with rfl | rfl | rfl <;> simp [Edge, initial, cursor, Array.repeat]

private theorem initial_reach (source : Source) (world target : Fin 3)
    (reachable : (system (initial source)).Reach world target) : world = target := by
  induction reachable with
  | refl => rfl
  | tail prior move ih =>
    obtain ⟨_, edge⟩ := move
    exact False.elim (initial_empty_edges source _ _ (by omega) edge)

private theorem persistent (owner : Owner) (valid : OwnerValid owner) :
    (system owner).Persistent (fun world => value owner.source world.val = true) := by
  intro world target reachable forced
  induction reachable with
  | refl => exact forced
  | @tail world target prior move ih =>
    obtain ⟨_, index, active, raw, entry, same⟩ := move
    have bound := (valid.2 world.val world.isLt).1
    have result := ((valid.1 world.val world.isLt).2 index (by omega) raw entry).2 ih
    simpa only [same] using result

private def model (owner : Owner) (valid : OwnerValid owner) :
    Model (SpineFrame.World (system owner)) (Fin 1) :=
  SpineFrame.model (system owner) (fun _ world => value owner.source world.val = true)
    (fun _ => persistent owner valid)

/-- Recorded negation was never a closed-cone certificate for the unobserved source. -/
theorem new_edge_changes_recorded_truth :
    rows_owner_inspect (ownerAt source 1#usize) ⟨0#usize, 1#usize⟩ disabledOutput 1#usize =
      ok (.Observed (ownerAt source 2#usize) stepReceipt, stepOutput) ∧
      Intuit.ForcesTruth (model (ownerAt source 1#usize) (history_valid _ _ _ disabled_history)) ⟨⟨0, by decide⟩⟩
        (.atom ⟨0, by decide⟩) .NegationForced ∧
      Intuit.ForcesTruth (model (ownerAt source 2#usize) (history_valid _ _ _ step_history)) ⟨⟨0, by decide⟩⟩
        (.atom ⟨0, by decide⟩) .Neither ∧
      value (ownerAt source 1#usize).source 0 = false ∧ value (ownerAt source 2#usize).source 0 = false ∧
      ¬(Presentation.sourceModel source source_valid 3 1 rfl).Forces ⟨⟨0, by decide⟩⟩
        (Formula.neg (.atom ⟨0, by decide⟩)) := by
  refine ⟨step_run, ?_, ?_, by decide, by decide, ?_⟩
  · change ∀ future : SpineFrame.World (system (ownerAt source 1#usize)),
      (system (ownerAt source 1#usize)).Reach ⟨0, by decide⟩ future.state →
        value source future.state.val = true → False
    intro future reachable forced
    have initialReach := (quiet_reach_iff (initial source) (history_valid _ _ _ origin)
      ⟨0#usize, 0#usize⟩ output disabledOutput 1#usize (ownerAt source 1#usize) disabledReceipt
      disabled_run (Or.inl rfl) ⟨0, by decide⟩ future.state).mp reachable
    have same := initial_reach source _ _ initialReach
    rw [← same] at forced
    exact Bool.false_ne_true forced
  · change ¬value (ownerAt source 2#usize).source 0 = true ∧ _
    refine ⟨by decide, ?_⟩
    intro negated
    have edge : Edge (ownerAt source 2#usize) 0 1 :=
      (history_edges _ _ _ step_history 0 1 (by decide)).mpr
        ⟨stepReceipt, by simp, rfl, rfl⟩
    exact negated ⟨⟨1, by decide⟩⟩ (Spine.LTS.Reach.single (a := ()) edge) (by change value source 1 = true; decide)
  · intro negated
    have edge : (Presentation.sourceSystem source 3).step ⟨0, by decide⟩ () ⟨1, by decide⟩ :=
      ⟨1, by decide, 1#usize, rfl, rfl⟩
    exact negated ⟨⟨1, by decide⟩⟩ (Spine.LTS.Reach.single (a := ()) edge) (by change value source 1 = true; decide)

private def selfSlots : Array (Option Std.Usize) 6#usize :=
  Array.make 6#usize [some 0#usize, some 0#usize, none, none, none, none]
private def selfValues : Array Bool 3#usize := Array.repeat 3#usize false
private def selfSource : Source := ⟨lengths, selfSlots, selfValues⟩
private def selfOutput : Slice Observation := ⟨[.Step 0#usize, .Step 99#usize], by scalar_tac⟩
private def selfReceipt (position : Std.Usize) (before after : Record) : Receipt :=
  ⟨selfSource, ⟨0#usize, position⟩, .Step 0#usize, before, after⟩

private theorem self_valid : SourceValid selfSource := by
  intro world inside
  have cases : world = 0 ∨ world = 1 ∨ world = 2 := by omega
  rcases cases with rfl | rfl | rfl
  · change 2 ≤ 2 ∧ ∀ index, index < 2 → SlotValid selfSource 0 index
    refine ⟨by omega, ?_⟩
    intro index bound
    have positions : index = 0 ∨ index = 1 := by omega
    rcases positions with rfl | rfl <;>
      simp [SlotValid, slot, value, selfSource, selfSlots, selfValues, Array.make, Array.repeat]
  · change 0 ≤ 2 ∧ ∀ index, index < 0 → SlotValid selfSource 1 index
    simp
  · change 0 ≤ 2 ∧ ∀ index, index < 0 → SlotValid selfSource 2 index
    simp

private theorem self_read (position next : Std.Usize) (before : Owner)
    (valid : OwnerValid before) (sameSource : before.source = selfSource)
    (eligible : Eligible before ⟨0#usize, position⟩) (active : position.val < 2)
    (increment : next.val = position.val + 1) :
    rows_owner_inspect before ⟨0#usize, position⟩ selfOutput 1#usize =
      ok (.Observed ⟨selfSource, advance before.«record» 0#usize next⟩
        (selfReceipt position before.«record» (advance before.«record» 0#usize next)), selfOutput) := by
  obtain ⟨actual, actualIncrement, run⟩ := inspect_slot before valid ⟨0#usize, position⟩ selfOutput
    1#usize eligible (by decide) (by decide) (by simpa [sameSource, length, selfSource, lengths, Array.make] using active.ne)
  have same : actual = next := UScalar.eq_of_val_eq (actualIncrement.trans increment.symm)
  subst actual
  have entry : slot selfSource 0 position.val = some 0#usize := by
    have positions : position.val = 0 ∨ position.val = 1 := by omega
    rcases positions with p | p <;> simp [slot, selfSource, selfSlots, Array.make, p]
  simpa [sameSource, slotObservation, selfReceipt, selfOutput, entry, Slice.setAtNat] using run

private theorem self_origin : History (initial selfSource) 0 [] := by
  obtain ⟨answer, run, checked⟩ := source_new lengths selfSlots selfValues
  have admitted : rows_source lengths selfSlots selfValues = ok (.Ok selfSource) := by
    cases answer with
    | Err error => exact False.elim (checked self_valid)
    | Ok admitted => simpa only [checked.1, selfSource] using run
  exact .start lengths selfSlots selfValues selfSource (initial selfSource) admitted (owner_new selfSource)

theorem duplicate_self_edge :
    ∃ first second firstReceipt secondReceipt,
      rows_owner_inspect (initial selfSource) ⟨0#usize, 0#usize⟩ selfOutput 1#usize =
        ok (.Observed first firstReceipt, selfOutput) ∧
      rows_owner_inspect first ⟨0#usize, 1#usize⟩ selfOutput 1#usize =
        ok (.Observed second secondReceipt, selfOutput) ∧
      firstReceipt.observation = .Step 0#usize ∧ secondReceipt.observation = .Step 0#usize ∧
      cursor second.«record» 0 = 2 ∧
      (∀ world, world < 3 → ∀ target, Edge second world target ↔ Edge first world target) := by
  have initialValid := history_valid _ _ _ self_origin
  have firstEligible : Eligible (initial selfSource) ⟨0#usize, 0#usize⟩ := by
    simp [Eligible, initial, exhausted, Array.repeat]
  have firstRun := self_read 0#usize 1#usize (initial selfSource) initialValid rfl firstEligible (by decide) (by decide)
  let first : Owner := ⟨selfSource, advance (initial selfSource).«record» 0#usize 1#usize⟩
  let firstReceipt := selfReceipt 0#usize (initial selfSource).«record» first.«record»
  have firstValid := (observed_valid _ initialValid _ _ _ _ _ _ firstRun).1
  have nextEligible : Eligible first ⟨0#usize, 1#usize⟩ := by
    simp [Eligible, first, advance, initial, exhausted, Array.repeat, Aeneas.Std.Array.set]
  have secondRun := self_read 1#usize 2#usize first firstValid rfl nextEligible (by decide) (by decide)
  refine ⟨first, _, firstReceipt, _, firstRun, secondRun, rfl, rfl, ?_, ?_⟩
  · simp [cursor, advance, first, Aeneas.Std.Array.set]
  · intro world inside target
    rw [observed_edges first firstValid _ _ _ _ _ _ secondRun world target inside]
    constructor
    · rintro (edge | ⟨selected, same⟩)
      · exact edge
      · rw [observed_edges (initial selfSource) initialValid _ _ _ _ _ _ firstRun world target inside]
        exact Or.inr ⟨selected, same⟩
    · exact Or.inl

end Minerva.Verification.Intuitif.RecordedRows.UpdateExamples

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.UpdateExamples.disabled_cursor_and_graph' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.UpdateExamples.disabled_cursor_and_graph

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.UpdateExamples.end_closure_and_graph' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.UpdateExamples.end_closure_and_graph

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.UpdateExamples.refusal_retry_two_reads' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.UpdateExamples.refusal_retry_two_reads

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.UpdateExamples.new_edge_changes_recorded_truth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.UpdateExamples.new_edge_changes_recorded_truth

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.UpdateExamples.duplicate_self_edge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.UpdateExamples.duplicate_self_edge
