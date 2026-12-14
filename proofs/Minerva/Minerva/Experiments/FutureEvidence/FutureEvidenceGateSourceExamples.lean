import Minerva.Experiments.FutureEvidence.FutureEvidenceGateSourceReceipt

/-!
# Checked controls for the finite gated source bind

A pair of distinct early alternatives coalesces before a two-entry receipt.
A separate source reaches the three-entry result. The refusal controls isolate
the gate, the continuation's naturality and row thinness, and equality of
ordered entries.
-/

namespace Minerva.Experiments.FutureEvidence.GateSource.Examples

open CategoryTheory
open MinervaOrder.FutureEvidence
open MinervaOrder.RestrictedEvidence.Examples (World step)
open ThinStage GateSeparation DiscardChart

def shortRow : Row := ⟨true, false⟩
def longRow : Row := ⟨false, true⟩
def ambiguousRow : Row := ⟨true, true⟩

def coalescing : Source where
  left := true
  right := true
  other := false
  rootLeft := shortRow
  rootRight := shortRow
  rootOther := longRow
  atShort := shortRow
  atLong := longRow

def disjoint : Source := { coalescing with left := false, right := false, other := true }

def displayedAmbiguity : Source := { coalescing with right := false, other := true }

def incoherentEmpty : Source :=
  { coalescing with left := false, right := false, rootLeft := longRow }

def coherentEmpty : Source := { coalescing with left := false, right := false }

def ambiguousUnused : Source :=
  { coherentEmpty with rootOther := ambiguousRow, atLong := ambiguousRow }

private def coalescingChecked : coalescing.Checked := ⟨by decide⟩
private def disjointChecked : disjoint.Checked := ⟨by decide⟩

/-- Both actual early alternatives persist as one producer value at the display. -/
theorem two_alternatives_coalesce :
    (denote coalescing.producer).app (𝟙 (0 : World)) = ({Early.left, Early.right} : Finset Early) ∧
    (denote coalescing.producer).app step = ({Kind.short} : Finset Kind) ∧
    GateThin gate (denote coalescing.producer) ∧ ¬ Thin (denote coalescing.producer) := by
  refine ⟨?_, ?_, coalescingChecked.producer_gate, ?_⟩
  · exact coalescing.producer_app_root.trans
      (show coalescing.alternatives.toFinset = {Early.left, Early.right} by decide)
  · exact coalescing.producer_app_step.trans
      (show coalescing.lateInputs = {Kind.short} by decide)
  · intro thin
    have atRoot := thin 0 (𝟙 0)
    rw [coalescing.producer_app_root] at atRoot
    exact (by decide : ¬ coalescing.alternatives.toFinset.card ≤ 1) atRoot

/-- No receipt at the root, followed by the actual ordered two-entry receipt. -/
theorem coalesced_two_entry_receipt :
    let p := coalescingChecked
    let member : Kind.short ∈ coalescing.lateOutputs := by decide
    coalescing.checkedBind true = some ⟨p, p.bindReceipt true⟩ ∧
    coalescing.acceptObservation .short true [true, false] = true ∧
    (p.bindReceipt true).app (𝟙 (p.rootPoint true)) = ∅ ∧
    ((p.bindReceipt true).app (p.displayArrow .short true member)).image Receipt.ordered =
      {[true, false]} :=
  ⟨coalescing.checkedBind_some true (by decide), by decide,
    coalescingChecked.bindReceipt_root_empty true,
    coalescingChecked.bindReceipt_ordered .short true (by decide)⟩

/-- The disjoint source reaches an actual three-entry receipt, with order and
the repeated last value observable. -/
theorem disjoint_three_entry_receipt :
    let p := disjointChecked
    let member : Kind.long ∈ disjoint.lateOutputs := by decide
    disjoint.checkedBind true = some ⟨p, p.bindReceipt true⟩ ∧
    disjoint.acceptObservation .long true [false, true, true] = true ∧
    ((p.bindReceipt true).app (p.displayArrow .long true member)).image Receipt.ordered =
      {[false, true, true]} :=
  ⟨disjoint.checkedBind_some true (by decide), by decide,
    disjointChecked.bindReceipt_ordered .long true (by decide)⟩

/-- The same checked source reads a different actual capture. -/
theorem capture_changes_receipt :
    let p := coalescingChecked
    let member : Kind.short ∈ coalescing.lateOutputs := by decide
    ((p.bindReceipt false).app (p.displayArrow .short false member)).image Receipt.ordered =
      {[false, true]} :=
  coalescingChecked.bindReceipt_ordered .short false (by decide)

theorem displayed_ambiguity_rejected :
    WF displayedAmbiguity.bind ∧
    (denote displayedAmbiguity.bind).app step = ({Kind.short, Kind.long} : Finset Kind) ∧
    ¬ GateThin gate (denote displayedAmbiguity.bind) ∧ displayedAmbiguity.accept = false := by
  have coherent : displayedAmbiguity.Coherent := by decide
  have result : (denote displayedAmbiguity.bind).app step = displayedAmbiguity.lateOutputs :=
    displayedAmbiguity.bind_step_of_coherent coherent
  have distinct : displayedAmbiguity.lateOutputs = {Kind.short, Kind.long} := by decide
  refine ⟨displayedAmbiguity.bind_wf_iff.mpr coherent, result.trans distinct, ?_, by decide⟩
  intro thin
  have late := thin 1 step rfl
  rw [result] at late
  exact (by decide : ¬ displayedAmbiguity.lateOutputs.card ≤ 1) late

/-- Both empty producers have empty result rows. Only one has a natural
continuation table, even though neither performs any displayed return. -/
theorem empty_producer_checks_unused_naturality :
    coherentEmpty.accept = true ∧ (denote coherentEmpty.bind).app step = ∅ ∧
    incoherentEmpty.checkedBind true = none ∧ ¬ WF incoherentEmpty.bind ∧
    denote incoherentEmpty.bind = Behavior.empty := by
  have notCoherent : ¬ incoherentEmpty.Coherent := by decide
  have notNatural : ¬ Natural (c := (0 : World))
      (fun d _ a => denote (incoherentEmpty.cell d a)) :=
    fun h => notCoherent (incoherentEmpty.coherent_iff_cells.mpr h)
  have refused := (incoherentEmpty.checkedBind_none_iff true).mpr (by decide)
  refine ⟨by decide, ?_, refused, fun h => notCoherent (incoherentEmpty.bind_wf_iff.mp h), ?_⟩
  · have checked : coherentEmpty.Checked := ⟨by decide⟩
    exact checked.bind_step.trans (show coherentEmpty.lateOutputs = ∅ by decide)
  · change bindRecord _ _ = _
    simp [bindRecord, notNatural]

/-- The two cells for the unused long alternative agree and each offers two
results. Formation rejects their multiplicity even with an empty producer
and a well-formed bind. -/
theorem empty_producer_checks_unused_row_thinness :
    ambiguousUnused.Coherent ∧ WF ambiguousUnused.bind ∧
    ambiguousUnused.lateInputs = ∅ ∧ (denote ambiguousUnused.bind).app step = ∅ ∧
    ambiguousUnused.rootLeft.members.card ≤ 1 ∧
    ambiguousUnused.rootRight.members.card ≤ 1 ∧
    ambiguousUnused.atShort.members.card ≤ 1 ∧
    ambiguousUnused.rootOther.members.card = 2 ∧ ambiguousUnused.atLong.members.card = 2 ∧
    ambiguousUnused.accept = false := by
  have coherent : ambiguousUnused.Coherent := by decide
  have noOutput : (denote ambiguousUnused.bind).app step = ∅ :=
    (ambiguousUnused.bind_step_of_coherent coherent).trans
      (show ambiguousUnused.lateOutputs = ∅ by decide)
  exact ⟨coherent, ambiguousUnused.bind_wf_iff.mpr coherent, by decide, noOutput,
    by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- This alteration has the right arity and keeps the captured first entry.
The full ordered comparison still rejects it. -/
def changedEntry : Entries .short true := ⟨[true, true], rfl, rfl⟩

theorem changed_ordered_entry_rejected :
    let p := coalescingChecked
    let member : Kind.short ∈ coalescing.lateOutputs := by decide
    coalescing.accept = true ∧
    coalescing.acceptObservation .short true changedEntry.ordered = false ∧
    ((p.bindReceipt true).app (p.displayArrow .short true member)).image Receipt.ordered ≠
      {changedEntry.ordered} := by
  refine ⟨by decide, by decide, ?_⟩
  intro observed
  have accepted := (coalescingChecked.observation_iff_native .short true changedEntry.ordered
    (by decide)).mpr observed
  exact (by decide : coalescing.acceptObservation .short true changedEntry.ordered ≠ true) accepted

theorem reordered_receipt_rejected :
    coalescing.acceptObservation .short true [false, true] = false := by
  decide

end Minerva.Experiments.FutureEvidence.GateSource.Examples

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Examples.coalesced_two_entry_receipt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Examples.coalesced_two_entry_receipt

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Examples.disjoint_three_entry_receipt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Examples.disjoint_three_entry_receipt

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Examples.displayed_ambiguity_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Examples.displayed_ambiguity_rejected

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Examples.empty_producer_checks_unused_naturality' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Examples.empty_producer_checks_unused_naturality

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Examples.changed_ordered_entry_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Examples.changed_ordered_entry_rejected

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Examples.empty_producer_checks_unused_row_thinness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Examples.empty_producer_checks_unused_row_thinness
