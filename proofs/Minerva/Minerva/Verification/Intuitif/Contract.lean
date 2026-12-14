import Minerva.Verification.Intuitif.Selection
import Intuit.Frontier.Soundness

/-! Caller-facing contracts for the actual bounded proposal protocol. -/

namespace Minerva.Verification.Intuitif.Contract

open Aeneas Aeneas.Std Result WP intuitif_capture
open Minerva.Verification.Intuitif.Selection

theorem admission (subject : intuit.frontier.FrontierQuery) (probes : Slice intuitif.catalog.Probe)
    (profiles : Slice Bool) (limits : intuitif.catalog.CatalogLimits) (catalog : intuitif.catalog.Catalog)
    (executed : intuitif_capture.catalog subject probes profiles limits = ok (.Ok catalog)) :
    catalog = ⟨subject, probes, profiles⟩ ∧ Admission.Ready subject probes profiles limits ∧ Admission.Valid catalog := by
  obtain ⟨result, actual, checked⟩ := Admission.run subject probes profiles limits
  have same := Result.ok.inj (actual.symm.trans executed)
  subst result
  exact checked

theorem catalog_getters (catalog : intuitif.catalog.Catalog) :
    intuitif_capture.catalog_subject catalog = ok catalog.subject ∧
      intuitif_capture.catalog_probes catalog = ok catalog.probes ∧
      intuitif_capture.catalog_profiles catalog = ok catalog.profiles ∧
      intuitif_capture.catalog_admission_work catalog = ok (Slice.len catalog.probes) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem usage_getters (usage : intuitif.select.SearchUsage) :
    intuitif_capture.usage_attempts usage = ok usage.attempts ∧
      intuitif_capture.usage_reserved_work usage = ok usage.reserved_work := by
  exact ⟨rfl, rfl⟩

theorem search_getters (search : intuitif.select.Search) (state : State search) :
    intuitif_capture.search_catalog search = ok search.catalog ∧
      intuitif_capture.search_usage search = ok search.usage ∧
      ∃ available, intuitif_capture.search_remaining_work search = ok available ∧
        available.val + search.usage.reserved_work.val = search.work.val := by
  have bounded := state.within.2
  obtain ⟨available, subtracted, value⟩ := spec_imp_exists
    (Usize.sub_spec (x := search.work) (y := search.usage.reserved_work) (by scalar_tac))
  exact ⟨rfl, rfl, available, subtracted, by scalar_tac⟩

theorem selection_getters (selected : intuitif.select.Selection)
    (inside : selected.index.val < selected.catalog.probes.val.length) :
    intuitif_capture.selection_catalog selected = ok selected.catalog ∧
      intuitif_capture.selection_index selected = ok selected.index ∧
      intuitif_capture.selection_probe selected = ok (entry selected.catalog selected.index.val) ∧
      intuitif_capture.selection_witness selected = ok selected.witness ∧
      intuitif_capture.selection_usage selected = ok selected.usage := by
  exact ⟨rfl, rfl, Intuit.slice_index selected.catalog.probes selected.index ⟨0#usize, 0#usize⟩ inside, rfl, rfl⟩

structure Selected (search : intuitif.select.Search) (state : State search) (scratch updated : Slice Bool)
    (selected : intuitif.select.Selection) : Prop where
  catalog : selected.catalog = search.catalog
  index : selected.index = search.usage.attempts
  inside : selected.index.val < selected.catalog.probes.val.length
  probe : intuitif_capture.selection_probe selected = ok (entry selected.catalog selected.index.val)
  subject : selected.witness.subject = selected.catalog.subject
  source : selected.witness.source = (entry selected.catalog selected.index.val).source
  profile : ProfileAt selected.catalog selected.index.val selected.witness.values
  candidate : CandidateAt selected.catalog selected.index.val
  earliest : Prefix selected.catalog selected.index.val
  charged : Charged search selected.usage
  checker_work : selected.witness.work.val ≤ search.check_limits.work.val
  scratch_frame : Intuit.Preserves scratch updated 0 search.catalog.subject.query.formula.nodes.val.length
  refutes_negation : ¬(Intuit.Frontier.exploration state.subject.observation).Forces
    ⟨search.catalog.subject.query.world.val, (Intuit.Frontier.Check.subject search.catalog.subject state.subject).world⟩
    (Intuit.Evaluation.rootFormula (Intuit.Frontier.Check.subject search.catalog.subject state.subject)).neg

theorem selected_contract (search : intuitif.select.Search) (state : State search)
    (scratch updated : Slice Bool) (selected : intuitif.select.Selection)
    (executed : intuitif_capture.step search scratch = ok (.Ok (.Selected selected), updated)) :
    Selected search state scratch updated selected := by
  obtain ⟨frame, catalog, index, inside, charged, values, profile, checker⟩ :=
    step_checked search state scratch _ executed
  obtain ⟨subject, source, boundValues, work, _, sound⟩ := Intuit.Frontier.Check.sound
    search.catalog.subject state.subject (entry search.catalog search.usage.attempts.val).source
    values scratch search.check_limits selected.witness updated checker
  obtain ⟨_, ⟨_, input, sourceInside, admissible, positive, _⟩, _⟩ := Intuit.Frontier.Check.returned
    search.catalog.subject state.subject (entry search.catalog search.usage.attempts.val).source
    values scratch search.check_limits selected.witness updated checker
  refine ⟨catalog, index, inside, (selection_getters selected inside).2.2.1,
    ?_, ?_, ?_, ?_, ?_, charged, work, frame, sound⟩
  · simpa only [catalog] using subject
  · simpa only [catalog, index] using source
  · simpa only [catalog, index, boundValues] using profile
  · rw [catalog, index]
    exact ⟨values, profile, input, sourceInside, admissible, positive⟩
  · simpa only [catalog, index] using state.prior

theorem no_match_contract (search : intuitif.select.Search) (state : State search)
    (scratch updated : Slice Bool) (usage : intuitif.select.SearchUsage)
    (executed : intuitif_capture.step search scratch = ok (.Ok (.NoMatch usage), updated)) :
    usage.attempts.val = search.catalog.probes.val.length ∧ Within search.check_limits search.work usage ∧
      (∀ index : Fin search.catalog.probes.val.length, ¬ CandidateAt search.catalog index.val) ∧
      Intuit.Preserves scratch updated 0 search.catalog.subject.query.formula.nodes.val.length := by
  obtain ⟨frame, full, within, absent, _⟩ := step_checked search state scratch _ executed
  exact ⟨full, within, fun index => absent index.val index.isLt, frame⟩

/-- Reservation refusal returns the exact pre-attempt usage and scratch. -/
theorem search_refusal_contract (search : intuitif.select.Search) (state : State search)
    (scratch updated : Slice Bool) (index : Std.Usize) (cause : intuit.error.Refusal)
    (usage : intuitif.select.SearchUsage)
    (executed : intuitif_capture.step search scratch = ok (.Err (.Refused index cause usage), updated)) :
    index = search.usage.attempts ∧ usage = search.usage ∧ updated = scratch ∧
      ((cause = .Overflow ∧ Usize.max < cost search.check_limits) ∨
        (cause = .Budget .Work ∧ cost search.check_limits ≤ Usize.max ∧
          search.work.val - search.usage.reserved_work.val < cost search.check_limits)) := by
  exact (step_checked search state scratch _ executed).2

/-- Checker errors retain the actual checker contact and its possibly partial scratch. -/
theorem checker_error_contract (search : intuitif.select.Search) (state : State search)
    (scratch updated : Slice Bool) (index : Std.Usize) (error : intuit.error.Error)
    (usage : intuitif.select.SearchUsage)
    (executed : intuitif_capture.step search scratch = ok (.Err (.Checker index error usage), updated)) :
    index = search.usage.attempts ∧ Charged search usage ∧ Contact search scratch updated (.Err error) ∧
      Intuit.Preserves scratch updated 0 search.catalog.subject.query.formula.nodes.val.length := by
  obtain ⟨frame, index, charged, contact⟩ := step_checked search state scratch _ executed
  exact ⟨index, charged, contact, frame⟩

/-- Whole-protocol accounting and scratch composition for any actual terminal trace. -/
theorem trace_contract (search : intuitif.select.Search) (state : State search) (scratch : Slice Bool)
    (count : Nat) (last : intuitif.select.Search) (lastScratch : Slice Bool)
    (answer : core.result.Result intuitif.select.StepOutcome intuitif.error.SelectionError) (updated : Slice Bool)
    (trace : Trace search scratch count last lastScratch answer updated) :
    count ≤ max 1 (remaining search) ∧
      Within search.check_limits search.work (resultUsage answer) ∧
      search.usage.attempts.val ≤ (resultUsage answer).attempts.val ∧
      (resultUsage answer).attempts.val ≤ search.usage.attempts.val + count ∧
      (resultUsage answer).attempts.val ≤ search.catalog.probes.val.length ∧
      Intuit.Preserves scratch updated 0 search.catalog.subject.query.formula.nodes.val.length := by
  have summary := trace_summary search state scratch count last lastScratch answer updated trace
  obtain ⟨within, earlier, later, bound⟩ := terminal_accounting last summary.state lastScratch updated
    answer summary.executed summary.terminal
  rw [summary.limits, summary.work] at within
  rw [summary.catalog] at bound
  have frame := summary.outcome.1
  rw [summary.catalog] at frame
  exact ⟨trace_bound search state scratch count last lastScratch answer updated trace, within,
    by have := summary.cursor; omega, by have := summary.cursor; have := summary.positive; omega,
    bound, Intuit.preserves_trans summary.before frame⟩

theorem trace_selected_contract (search : intuitif.select.Search) (state : State search) (scratch : Slice Bool)
    (count : Nat) (last : intuitif.select.Search) (lastScratch updated : Slice Bool)
    (selected : intuitif.select.Selection)
    (trace : Trace search scratch count last lastScratch (.Ok (.Selected selected)) updated) :
    selected.catalog = search.catalog ∧ selected.index.val < search.catalog.probes.val.length ∧
      intuitif_capture.selection_probe selected = ok (entry search.catalog selected.index.val) ∧
      selected.witness.subject = search.catalog.subject ∧
      selected.witness.source = (entry search.catalog selected.index.val).source ∧
      ProfileAt search.catalog selected.index.val selected.witness.values ∧
      CandidateAt search.catalog selected.index.val ∧ Prefix search.catalog selected.index.val ∧
      selected.usage.attempts.val = selected.index.val + 1 ∧
      Within search.check_limits search.work selected.usage ∧
      selected.witness.work.val ≤ search.check_limits.work.val ∧
      Intuit.Preserves scratch updated 0 search.catalog.subject.query.formula.nodes.val.length ∧
      ¬(Intuit.Frontier.exploration state.subject.observation).Forces
        ⟨search.catalog.subject.query.world.val, (Intuit.Frontier.Check.subject search.catalog.subject state.subject).world⟩
        (Intuit.Evaluation.rootFormula (Intuit.Frontier.Check.subject search.catalog.subject state.subject)).neg := by
  have summary := trace_summary search state scratch count last lastScratch (.Ok (.Selected selected)) updated trace
  have checked := selected_contract last summary.state lastScratch updated selected summary.executed
  have sameCatalog : selected.catalog = search.catalog := checked.catalog.trans summary.catalog
  obtain ⟨_, _, _, _, _, frame⟩ := trace_contract search state scratch count last lastScratch
    (.Ok (.Selected selected)) updated trace
  obtain ⟨_, _, _, _, _, values, profile, contact⟩ :=
    step_checked last summary.state lastScratch _ summary.executed
  rw [summary.catalog, summary.limits] at contact
  have refutes := (Intuit.Frontier.Check.sound search.catalog.subject state.subject
    (entry search.catalog last.usage.attempts.val).source values lastScratch search.check_limits
    selected.witness updated contact).2.2.2.2.2
  exact ⟨sameCatalog, by simpa only [sameCatalog] using checked.inside,
    by simpa only [sameCatalog] using checked.probe,
    checked.subject.trans (congrArg intuitif.catalog.Catalog.subject sameCatalog),
    by simpa only [sameCatalog] using checked.source,
    by simpa only [sameCatalog] using checked.profile,
    by simpa only [sameCatalog] using checked.candidate,
    by simpa only [sameCatalog] using checked.earliest,
    by simpa only [checked.index] using checked.charged.1,
    by simpa only [summary.limits, summary.work] using checked.charged.2.2,
    by simpa only [summary.limits] using checked.checker_work, frame, refutes⟩

theorem trace_no_match_contract (search : intuitif.select.Search) (state : State search) (scratch : Slice Bool)
    (count : Nat) (last : intuitif.select.Search) (lastScratch updated : Slice Bool)
    (usage : intuitif.select.SearchUsage)
    (trace : Trace search scratch count last lastScratch (.Ok (.NoMatch usage)) updated) :
    usage.attempts.val = search.catalog.probes.val.length ∧ Within search.check_limits search.work usage ∧
      (∀ index : Fin search.catalog.probes.val.length, ¬ CandidateAt search.catalog index.val) ∧
      Intuit.Preserves scratch updated 0 search.catalog.subject.query.formula.nodes.val.length := by
  have summary := trace_summary search state scratch count last lastScratch (.Ok (.NoMatch usage)) updated trace
  obtain ⟨full, within, absent, _⟩ := no_match_contract last summary.state lastScratch updated usage summary.executed
  rw [summary.catalog] at full absent
  rw [summary.limits, summary.work] at within
  exact ⟨full, within, absent, (trace_contract search state scratch count last lastScratch
    (.Ok (.NoMatch usage)) updated trace).2.2.2.2.2⟩

theorem protocol_total (catalog : intuitif.catalog.Catalog) (admitted : Admission.Valid catalog)
    (subject : Intuit.Frontier.Query.Valid catalog.subject) (limits : intuit.error.Limits)
    (work : Std.Usize) (scratch : Slice Bool) :
    ∃ search count last lastScratch answer updated,
      intuitif_capture.search catalog limits work = ok search ∧
      Trace search scratch count last lastScratch answer updated ∧
      count ≤ max 1 catalog.probes.val.length ∧
      Within limits work (resultUsage answer) ∧
      Intuit.Preserves scratch updated 0 catalog.subject.query.formula.nodes.val.length := by
  obtain ⟨search, started, state, sameCatalog, sameLimits, sameWork, emptyUsage⟩ :=
    start catalog admitted subject limits work
  obtain ⟨count, last, lastScratch, answer, updated, trace, _⟩ := finite_terminal search state scratch
  obtain ⟨bound, within, _, _, _, frame⟩ := trace_contract search state scratch count last lastScratch answer updated trace
  exact ⟨search, count, last, lastScratch, answer, updated, started, trace,
    by simpa [remaining, sameCatalog, emptyUsage] using bound,
    by simpa only [sameLimits, sameWork] using within,
    by simpa only [sameCatalog] using frame⟩

end Minerva.Verification.Intuitif.Contract

/-- info: 'Minerva.Verification.Intuitif.Contract.admission' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Contract.admission

/-- info: 'Minerva.Verification.Intuitif.Contract.catalog_getters' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Contract.catalog_getters

/-- info: 'Minerva.Verification.Intuitif.Contract.usage_getters' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Contract.usage_getters

/-- info: 'Minerva.Verification.Intuitif.Contract.search_getters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Contract.search_getters

/-- info: 'Minerva.Verification.Intuitif.Contract.selection_getters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Contract.selection_getters

/-- info: 'Minerva.Verification.Intuitif.Contract.Selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Contract.Selected

/-- info: 'Minerva.Verification.Intuitif.Contract.selected_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Contract.selected_contract

/-- info: 'Minerva.Verification.Intuitif.Contract.no_match_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Contract.no_match_contract

/-- info: 'Minerva.Verification.Intuitif.Contract.search_refusal_contract' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Contract.search_refusal_contract

/-- info: 'Minerva.Verification.Intuitif.Contract.checker_error_contract' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Contract.checker_error_contract

/-- info: 'Minerva.Verification.Intuitif.Contract.trace_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Contract.trace_contract

/-- info: 'Minerva.Verification.Intuitif.Contract.protocol_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Contract.protocol_total

/-- info: 'Minerva.Verification.Intuitif.Contract.trace_selected_contract' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Contract.trace_selected_contract

/-- info: 'Minerva.Verification.Intuitif.Contract.trace_no_match_contract' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Contract.trace_no_match_contract
