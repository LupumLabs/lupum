import Intuit.Frontier.Materialize.Admission
import Intuit.Frontier.Materialize.Rows
import Intuit.Frontier.Materialize.Subject
import Intuit.Frontier.Materialize.Writes

/-! Total generated materialization, exact returned borrows, and atomic refusal. -/

namespace Intuit.Frontier.Materialize

open Aeneas Aeneas.Std Result intuit

abbrev Buffers := Slice rows.RowPrefix × Slice (Option Std.Usize) × Slice Bool × Slice Std.Usize

def LayoutFor (witness : frontier.FrontierWitness) (layout : frontier.materialize.FrontierLayout) : Prop :=
  LayoutMatches (Slice.len witness.subject.observation.reachability.rows.prefixes)
    (Slice.len witness.subject.observation.reachability.rows.entries) witness.subject.observation.atoms
    (decide (¬(Rows.header witness.subject.observation.reachability.rows witness.source.val).exhausted = true)) layout

def Ready (witness : frontier.FrontierWitness) (before : Buffers) (limits : error.Limits) : Prop :=
  ∃ layout, frontier.materialize.FrontierWitness.layout witness = ok (.Ok layout) ∧
    Capacity witness layout before.1 before.2.1 before.2.2.1 before.2.2.2 limits

structure Returned (witness : frontier.FrontierWitness) (layout : frontier.materialize.FrontierLayout)
    (before after : Buffers) (tables : frontier.materialize.FrontierTables) : Prop where
  origin : tables.witness = witness
  work : tables.work = layout.work
  prefixes : tables.rows.prefixes.val = after.1.val.take layout.worlds.val
  entries : tables.rows.entries.val = after.2.1.val.take layout.entries.val
  valuation : tables.valuation.val = after.2.2.1.val.take layout.valuation.val
  embedding : tables.embedding.val = after.2.2.2.val.take layout.embedding.val
  prefixWrites : Written ⟨0#usize, false⟩ before.1 after.1 layout.worlds.val
    (PrefixAt witness.subject.observation.reachability.rows witness.source layout)
  entryWrites : Written none before.2.1 after.2.1 layout.entries.val
    (EntryAt witness.subject.observation.reachability.rows witness.source)
  valueWrites : Written false before.2.2.1 after.2.2.1 layout.valuation.val (ValuationAt witness)
  embeddingWrites : Written 0#usize before.2.2.2 after.2.2.2 layout.embedding.val EmbeddingAt
  rows : RowsMatch witness.subject.observation.reachability.rows witness.source layout tables.rows
  valid : Rows.Valid tables.rows
  values : tables.valuation.val.length = layout.valuation.val
  images : tables.embedding.val.length = layout.embedding.val

def Outcome (witness : frontier.FrontierWitness) (before : Buffers) (limits : error.Limits)
    (pair : core.result.Result frontier.materialize.FrontierTables frontier.materialize.MaterializationError × Buffers) : Prop :=
  match pair.1 with
  | .Err _ => pair.2 = before ∧ ¬Ready witness before limits
  | .Ok tables => ∃ layout, LayoutFor witness layout ∧
      Capacity witness layout before.1 before.2.1 before.2.2.1 before.2.2.2 limits ∧
      Ready witness before limits ∧ Returned witness layout before pair.2 tables

private theorem extra (closed : Bool) :
    (if decide (¬closed = true) then 1 else 0) = (if closed then 0 else 1 : ℕ) := by
  cases closed <;> rfl

theorem construct (witness : frontier.FrontierWitness) (input : Input witness)
    (prefixes : Slice rows.RowPrefix) (entries : Slice (Option Std.Usize))
    (valuation : Slice Bool) (embedding : Slice Std.Usize) (limits : error.Limits) :
    ∃ pair, frontier.materialize.FrontierWitness.materialize witness prefixes entries valuation embedding limits = ok pair ∧
      Outcome witness (prefixes, entries, valuation, embedding) limits pair := by
  let recorded := witness.subject.observation.reachability.rows
  obtain ⟨dimensionsResult, dimensionRun, dimensionOutcome⟩ := dimensions (Slice.len recorded.prefixes)
    (Slice.len recorded.entries) witness.subject.observation.atoms
    (decide (¬(Rows.header recorded witness.source.val).exhausted = true))
  have layoutRun := (Materialize.layout witness input.source).trans dimensionRun
  rw [frontier.materialize.FrontierWitness.materialize, layoutRun]
  cases dimensionsResult with
  | Err e =>
    simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      frontier.materialize.MaterializationError.Insts.CoreConvertFromRefusal.from]
    refine ⟨_, rfl, rfl, ?_⟩
    rintro ⟨other, success, _⟩
    rw [layoutRun] at success
    cases success
  | Ok layout =>
    simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
    obtain ⟨admission, admissionRun, admissionOutcome⟩ := admit witness layout prefixes entries valuation embedding limits
    rw [admissionRun]
    cases admission with
    | Err e =>
      simp only [bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from]
      refine ⟨_, rfl, rfl, ?_⟩
      rintro ⟨other, success, capacity⟩
      have same := core.result.Result.Ok.inj (Result.ok.inj (layoutRun.symm.trans success))
      subst other
      cases admissionOutcome.mpr capacity
    | Ok accepted =>
      cases accepted
      have capacity := admissionOutcome.mp rfl
      have worlds : layout.worlds.val = recorded.prefixes.val.length +
          if (Rows.header recorded witness.source.val).exhausted then 0 else 1 := by
        simpa only [Slice.len_val, extra] using dimensionOutcome.worlds
      have slots : layout.entries.val = recorded.entries.val.length +
          if (Rows.header recorded witness.source.val).exhausted then 0 else 1 := by
        simpa only [Slice.len_val, extra] using dimensionOutcome.entries
      have valuesBound : layout.valuation.val ≤ witness.subject.observation.values.val.length + witness.values.val.length := by
        rw [input.valuation, input.profile, dimensionOutcome.valuation]
        simp only [Slice.len_val]
        have inc : (if decide (¬(Rows.header recorded witness.source.val).exhausted = true) then 1 else 0 : ℕ) ≤ 1 := by split <;> omega
        nlinarith
      obtain ⟨headers, headerRun, headerWrites⟩ := write_prefixes witness layout prefixes capacity.prefixes input.source input.rows slots
      obtain ⟨slotsAfter, slotRun, slotWrites⟩ := write_entries witness layout entries capacity.entries input.source input.rows slots
      obtain ⟨valuesAfter, valueRun, valueWrites⟩ := write_valuation witness layout valuation capacity.valuation valuesBound
      obtain ⟨images, imageRun, imageWrites⟩ := write_embedding layout embedding capacity.embedding
      obtain ⟨returnedHeaders, headerPrefixRun, headerContent, headerSize⟩ := output_prefix headers layout.worlds (headerWrites.1 ▸ capacity.prefixes)
      obtain ⟨returnedSlots, slotPrefixRun, slotContent, slotSize⟩ := output_prefix slotsAfter layout.entries (slotWrites.1 ▸ capacity.entries)
      obtain ⟨returnedValues, valuePrefixRun, valueContent, valueSize⟩ := output_prefix valuesAfter layout.valuation (valueWrites.1 ▸ capacity.valuation)
      obtain ⟨returnedImages, imagePrefixRun, imageContent, imageSize⟩ := output_prefix images layout.embedding (imageWrites.1 ▸ capacity.embedding)
      have rowsMatch : RowsMatch recorded witness.source layout ⟨returnedHeaders, returnedSlots⟩ := by
        refine ⟨headerSize, slotSize, ?_, ?_⟩
        · intro i hi
          exact headerWrites.output headerContent i (by simpa only [headerSize] using hi)
        · intro i hi
          exact slotWrites.output slotContent i (by simpa only [slotSize] using hi)
      have rowsValid := rows_valid recorded witness.source input.rows input.source layout
        ⟨returnedHeaders, returnedSlots⟩ rowsMatch worlds slots
      simp only [bind_tc_ok, headerRun, slotRun, valueRun, imageRun,
        headerPrefixRun, slotPrefixRun, valuePrefixRun, imagePrefixRun]
      exact ⟨_, rfl, layout, dimensionOutcome, capacity, ⟨layout, layoutRun, capacity⟩,
        ⟨rfl, rfl, headerContent, slotContent, valueContent, imageContent,
          headerWrites, slotWrites, valueWrites, imageWrites, rowsMatch, rowsValid, valueSize, imageSize⟩⟩

theorem accepts_iff (witness : frontier.FrontierWitness) (input : Input witness)
    (prefixes : Slice rows.RowPrefix) (entries : Slice (Option Std.Usize))
    (valuation : Slice Bool) (embedding : Slice Std.Usize) (limits : error.Limits) :
    (∃ tables after, frontier.materialize.FrontierWitness.materialize witness prefixes entries valuation embedding limits =
      ok (.Ok tables, after)) ↔ Ready witness (prefixes, entries, valuation, embedding) limits := by
  obtain ⟨⟨result, after⟩, run, outcome⟩ := construct witness input prefixes entries valuation embedding limits
  rw [run]
  cases result with
  | Err e => exact iff_of_false (by rintro ⟨_, _, h⟩; cases h) outcome.2
  | Ok tables => exact ⟨fun _ => outcome.choose_spec.2.2.1, fun _ => ⟨tables, after, rfl⟩⟩


theorem returned (witness : frontier.FrontierWitness) (input : Input witness)
    (prefixes : Slice rows.RowPrefix) (entries : Slice (Option Std.Usize))
    (valuation : Slice Bool) (embedding : Slice Std.Usize) (limits : error.Limits)
    (tables : frontier.materialize.FrontierTables) (after : Buffers)
    (success : frontier.materialize.FrontierWitness.materialize witness prefixes entries valuation embedding limits =
      ok (.Ok tables, after)) :
    ∃ layout, LayoutFor witness layout ∧ Capacity witness layout prefixes entries valuation embedding limits ∧
      Ready witness (prefixes, entries, valuation, embedding) limits ∧
      Returned witness layout (prefixes, entries, valuation, embedding) after tables := by
  obtain ⟨pair, run, outcome⟩ := construct witness input prefixes entries valuation embedding limits
  have same : pair = (.Ok tables, after) := Result.ok.inj (run.symm.trans success)
  subst pair
  exact outcome

end Intuit.Frontier.Materialize

/-- info: 'Intuit.Frontier.Materialize.Buffers' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Frontier.Materialize.Buffers

/-- info: 'Intuit.Frontier.Materialize.LayoutFor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Materialize.LayoutFor

/-- info: 'Intuit.Frontier.Materialize.Ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Materialize.Ready

/-- info: 'Intuit.Frontier.Materialize.Returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Materialize.Returned

/-- info: 'Intuit.Frontier.Materialize.Outcome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Materialize.Outcome

/-- info: 'Intuit.Frontier.Materialize.construct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Materialize.construct

/-- info: 'Intuit.Frontier.Materialize.accepts_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Materialize.accepts_iff

/-- info: 'Intuit.Frontier.Materialize.returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Materialize.returned
