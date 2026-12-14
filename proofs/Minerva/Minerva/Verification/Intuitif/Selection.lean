import Minerva.Verification.Intuitif.Admission
import Intuit.Frontier.Check

/-! Total generated steps, exact reservations, and traces of actual continuations. -/

namespace Minerva.Verification.Intuitif.Selection

open Aeneas Aeneas.Std Result WP intuitif_capture

def entry (catalog : intuitif.catalog.Catalog) (index : Nat) : intuitif.catalog.Probe :=
  catalog.probes.val.getD index ⟨0#usize, 0#usize⟩

def ProfileAt (catalog : intuitif.catalog.Catalog) (index : Nat) (values : Slice Bool) : Prop :=
  values.val = catalog.profiles.val.slice (entry catalog index).offset.val
    ((entry catalog index).offset.val + catalog.subject.query.model.atoms.val)

def CandidateAt (catalog : intuitif.catalog.Catalog) (index : Nat) : Prop :=
  ∃ values, ProfileAt catalog index values ∧
    Intuit.Frontier.Check.Candidate catalog.subject (entry catalog index).source values

def Prefix (catalog : intuitif.catalog.Catalog) (stop : Nat) : Prop :=
  ∀ index, index < stop → ¬ CandidateAt catalog index

def cost (limits : intuit.error.Limits) : Nat := limits.work.val + 1

def Within (limits : intuit.error.Limits) (work : Std.Usize) (usage : intuitif.select.SearchUsage) : Prop :=
  usage.reserved_work.val = usage.attempts.val * cost limits ∧ usage.reserved_work.val ≤ work.val

structure State (search : intuitif.select.Search) : Prop where
  admitted : Admission.Valid search.catalog
  subject : Intuit.Frontier.Query.Valid search.catalog.subject
  within : Within search.check_limits search.work search.usage
  cursor : search.usage.attempts.val ≤ search.catalog.probes.val.length
  prior : Prefix search.catalog search.usage.attempts.val

def Charged (search : intuitif.select.Search) (usage : intuitif.select.SearchUsage) : Prop :=
  usage.attempts.val = search.usage.attempts.val + 1 ∧
    usage.reserved_work.val = search.usage.reserved_work.val + cost search.check_limits ∧
      Within search.check_limits search.work usage

def Contact (search : intuitif.select.Search) (scratch updated : Slice Bool)
    (answer : core.result.Result (Option intuit.frontier.FrontierWitness) intuit.error.Error) : Prop :=
  ∃ values, ProfileAt search.catalog search.usage.attempts.val values ∧
    intuit.frontier.FrontierQuery.check search.catalog.subject
      (entry search.catalog search.usage.attempts.val).source values scratch search.check_limits = ok (answer, updated)

def Outcome (search : intuitif.select.Search) (scratch : Slice Bool)
    (pair : core.result.Result intuitif.select.StepOutcome intuitif.error.SelectionError × Slice Bool) : Prop :=
  Intuit.Preserves scratch pair.2 0 search.catalog.subject.query.formula.nodes.val.length ∧
    match pair.1 with
    | .Err (.Refused index cause usage) =>
        index = search.usage.attempts ∧ usage = search.usage ∧ pair.2 = scratch ∧
          ((cause = .Overflow ∧ Usize.max < cost search.check_limits) ∨
            (cause = .Budget .Work ∧ cost search.check_limits ≤ Usize.max ∧
              search.work.val - search.usage.reserved_work.val < cost search.check_limits))
    | .Err (.Checker index error usage) =>
        index = search.usage.attempts ∧ Charged search usage ∧ Contact search scratch pair.2 (.Err error)
    | .Ok (.Continue next) =>
        next.catalog = search.catalog ∧ next.check_limits = search.check_limits ∧ next.work = search.work ∧
          Charged search next.usage ∧ State next ∧
          next.usage.attempts.val < next.catalog.probes.val.length ∧ Contact search scratch pair.2 (.Ok none)
    | .Ok (.Selected selected) =>
        selected.catalog = search.catalog ∧ selected.index = search.usage.attempts ∧
          selected.index.val < selected.catalog.probes.val.length ∧
          Charged search selected.usage ∧ Contact search scratch pair.2 (.Ok (some selected.witness))
    | .Ok (.NoMatch usage) =>
        usage.attempts.val = search.catalog.probes.val.length ∧ Within search.check_limits search.work usage ∧
          Prefix search.catalog search.catalog.probes.val.length ∧
          ((usage = search.usage ∧ search.usage.attempts.val = search.catalog.probes.val.length ∧ pair.2 = scratch) ∨
            (Charged search usage ∧ Contact search scratch pair.2 (.Ok none)))

theorem prefix_extend (catalog : intuitif.catalog.Catalog) (index : Nat)
    (prior : Prefix catalog index) (absent : ¬ CandidateAt catalog index) : Prefix catalog (index + 1) := by
  intro previous earlier
  by_cases less : previous < index
  · exact prior previous less
  · have same : previous = index := by omega
    simpa only [same] using absent

theorem contact_none (search : intuitif.select.Search) (state : State search)
    (scratch updated : Slice Bool) (contact : Contact search scratch updated (.Ok none)) :
    ¬ CandidateAt search.catalog search.usage.attempts.val := by
  obtain ⟨values, profile, execution⟩ := contact
  obtain ⟨pair, actual, _, checked⟩ := Intuit.Frontier.Check.run search.catalog.subject state.subject
    (entry search.catalog search.usage.attempts.val).source values scratch search.check_limits
  have same := Result.ok.inj (actual.symm.trans execution)
  cases same
  rintro ⟨other, otherProfile, candidate⟩
  have sameValues : other = values := Subtype.ext (otherProfile.trans profile.symm)
  subst other
  exact checked candidate

theorem start (catalog : intuitif.catalog.Catalog) (admitted : Admission.Valid catalog)
    (subject : Intuit.Frontier.Query.Valid catalog.subject) (limits : intuit.error.Limits) (work : Std.Usize) :
    ∃ search, intuitif_capture.search catalog limits work = ok search ∧ State search ∧
      search.catalog = catalog ∧ search.check_limits = limits ∧ search.work = work ∧ search.usage = ⟨0#usize, 0#usize⟩ := by
  refine ⟨_, rfl, ?_, rfl, rfl, rfl, rfl⟩
  exact ⟨admitted, subject, by simp [Within, cost], by simp, by simp [Prefix]⟩

set_option maxHeartbeats 1200000 in
theorem step_run (search : intuitif.select.Search) (state : State search) (scratch : Slice Bool) :
    ∃ pair, intuitif_capture.step search scratch = ok pair ∧ Outcome search scratch pair := by
  have bounded := state.within.2
  have accounting := state.within.1
  have cursor := state.cursor
  simp only [intuitif_capture.step, intuitif.select.Search.step]
  by_cases exhausted : search.usage.attempts = Slice.len search.catalog.probes
  · have full : search.usage.attempts.val = search.catalog.probes.val.length := by simpa using congrArg UScalar.val exhausted
    simp only [exhausted, ite_true]
    exact ⟨_, rfl, Intuit.preserves_refl _ _ _, full, state.within,
      by simpa only [← full] using state.prior, Or.inl ⟨rfl, full, rfl⟩⟩
  · simp only [exhausted, ite_false]
    have inside : search.usage.attempts.val < search.catalog.probes.val.length := by
      have different : search.usage.attempts.val ≠ search.catalog.probes.val.length := by
        intro h; apply exhausted; scalar_tac
      omega
    have addition := Usize.checked_add_bv_spec search.check_limits.work 1#usize
    cases checked : Usize.checked_add search.check_limits.work 1#usize with
    | none =>
      simp only [checked] at addition
      simp only [lift, bind_tc_ok]
      exact ⟨_, rfl, Intuit.preserves_refl _ _ _, rfl, rfl, rfl,
        Or.inl ⟨rfl, by unfold cost; scalar_tac⟩⟩
    | some reservation =>
      simp only [checked] at addition
      simp only [lift, bind_tc_ok]
      have reservationEq : reservation.val = cost search.check_limits := by simpa [cost] using addition.2.1
      obtain ⟨remaining, subtracted, remainingEq⟩ := spec_imp_exists
        (Usize.sub_spec (x := search.work) (y := search.usage.reserved_work) (by scalar_tac))
      rw [subtracted]
      simp only [bind_tc_ok]
      by_cases refused : reservation > remaining
      · simp only [refused, ite_true]
        refine ⟨_, rfl, Intuit.preserves_refl _ _ _, rfl, rfl, rfl,
          Or.inr ⟨rfl, ?_, ?_⟩⟩ <;> scalar_tac
      · simp only [refused, ite_false]
        obtain ⟨next, incremented, nextEq⟩ := spec_imp_exists
          (Usize.add_spec (x := search.usage.attempts) (y := 1#usize)
            (by have := Slice.length_ineq search.catalog.probes; scalar_tac))
        obtain ⟨reserved, reservedRun, reservedEq⟩ := spec_imp_exists
          (Usize.add_spec (x := search.usage.reserved_work) (y := reservation) (by scalar_tac))
        rw [incremented]
        simp only [bind_tc_ok]
        rw [reservedRun]
        simp only [bind_tc_ok]
        let usage : intuitif.select.SearchUsage := ⟨next, reserved⟩
        have nextValue : next.val = search.usage.attempts.val + 1 := by simpa using nextEq
        have reservedValue : reserved.val = search.usage.reserved_work.val + cost search.check_limits := by
          simpa [reservationEq] using reservedEq
        have charged : Charged search usage := by
          refine ⟨nextValue, reservedValue, ?_, ?_⟩
          · dsimp [usage]; rw [reservedValue, nextValue, accounting, Nat.add_mul]; simp
          · dsimp [usage]; scalar_tac
        let probe := entry search.catalog search.usage.attempts.val
        have entryEq : probe = search.catalog.probes.val[search.usage.attempts.val] := by
          simp [probe, entry, List.getD, inside]
        have header := state.admitted ⟨search.usage.attempts.val, inside⟩
        rw [← entryEq] at header
        rw [Intuit.slice_index search.catalog.probes search.usage.attempts ⟨0#usize, 0#usize⟩ inside]
        simp only [bind_tc_ok, intuit.frontier.FrontierQuery.impl.query,
          intuit.query.Query.impl.model, intuit.model.Model.impl.atoms]
        change ∃ pair : core.result.Result intuitif.select.StepOutcome intuitif.error.SelectionError × Slice Bool, (do
          let stop ← probe.offset + search.catalog.subject.query.model.atoms
          let values ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Bool)
            search.catalog.profiles { start := probe.offset, «end» := stop }
          let (answer, updated) ← intuit.frontier.FrontierQuery.check search.catalog.subject probe.source values scratch search.check_limits
          match answer with
          | .Ok found => match found with
            | none =>
                if next = Slice.len search.catalog.probes then
                  ok (.Ok (.NoMatch usage), updated)
                else ok (.Ok (.Continue { search with usage := usage }), updated)
            | some witness => ok (.Ok (.Selected ⟨search.catalog, search.usage.attempts, witness, usage⟩), updated)
          | .Err error => ok (.Err (.Checker search.usage.attempts error usage), updated)) = ok pair ∧
            Outcome search scratch pair
        obtain ⟨stop, summed, stopValue⟩ := spec_imp_exists
          (Usize.add_spec (x := probe.offset) (y := search.catalog.subject.query.model.atoms)
            (by have := Slice.length_ineq search.catalog.profiles; unfold Admission.HeaderValid at header; scalar_tac))
        obtain ⟨values, sliced, content, length⟩ := spec_imp_exists
          (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
            { start := probe.offset, «end» := stop } search.catalog.profiles
            (by scalar_tac) (by unfold Admission.HeaderValid at header; scalar_tac))
        have profile : ProfileAt search.catalog search.usage.attempts.val values := by
          simpa [ProfileAt, probe, stopValue] using content
        rw [summed]
        simp only [bind_tc_ok]
        rw [show core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Bool)
            search.catalog.profiles { start := probe.offset, «end» := stop } = ok values by
          simpa only [Slice.index_SliceIndexRangeUsizeSliceInst] using sliced]
        simp only [bind_tc_ok]
        obtain ⟨⟨answer, updated⟩, executed, frame, meaning⟩ := Intuit.Frontier.Check.run
          search.catalog.subject state.subject probe.source values scratch search.check_limits
        rw [executed]
        simp only [bind_tc_ok]
        have contact : Contact search scratch updated answer := ⟨values, profile, executed⟩
        cases answer with
        | Err error => exact ⟨_, rfl, frame, rfl, charged, contact⟩
        | Ok witness =>
          cases witness with
          | some selected => exact ⟨_, rfl, frame, rfl, rfl, inside, charged, contact⟩
          | none =>
            have extended := prefix_extend search.catalog search.usage.attempts.val state.prior
              (contact_none search state scratch updated contact)
            by_cases last : next = Slice.len search.catalog.probes
            · have full : next.val = search.catalog.probes.val.length := by simpa using congrArg UScalar.val last
              simp only [last, ite_true]
              exact ⟨_, rfl, frame, full, charged.2.2,
                by simpa only [← full, nextValue] using extended, Or.inr ⟨charged, contact⟩⟩
            · simp only [last, ite_false]
              have strict : next.val < search.catalog.probes.val.length := by
                have different : next.val ≠ search.catalog.probes.val.length := by
                  intro h; apply last; scalar_tac
                omega
              refine ⟨_, rfl, frame, rfl, rfl, rfl, charged, ?_, strict, contact⟩
              exact ⟨state.admitted, state.subject, charged.2.2, by dsimp [usage]; omega,
                by dsimp [usage]; simpa only [nextValue] using extended⟩

theorem step_checked (search : intuitif.select.Search) (state : State search)
    (scratch : Slice Bool)
    (pair : core.result.Result intuitif.select.StepOutcome intuitif.error.SelectionError × Slice Bool)
    (executed : intuitif_capture.step search scratch = ok pair) : Outcome search scratch pair := by
  obtain ⟨actualPair, actual, checked⟩ := step_run search state scratch
  have same := Result.ok.inj (actual.symm.trans executed)
  subst actualPair
  exact checked

def remaining (search : intuitif.select.Search) : Nat :=
  search.catalog.probes.val.length - search.usage.attempts.val

theorem continued (search next : intuitif.select.Search) (state : State search)
    (scratch updated : Slice Bool)
    (executed : intuitif_capture.step search scratch = ok (.Ok (.Continue next), updated)) :
    State next ∧ next.catalog = search.catalog ∧ next.check_limits = search.check_limits ∧
      next.work = search.work ∧ Charged search next.usage ∧
      0 < remaining next ∧ remaining next + 1 = remaining search ∧
      Intuit.Preserves scratch updated 0 search.catalog.subject.query.formula.nodes.val.length := by
  obtain ⟨kept, catalog, limits, work, charged, nextState, strict, _⟩ :=
    step_checked search state scratch _ executed
  have cursor := state.cursor
  have nextValue := charged.1
  rw [catalog] at strict
  refine ⟨nextState, catalog, limits, work, charged, ?_, ?_, kept⟩
  · unfold remaining; rw [catalog]; omega
  · unfold remaining; rw [catalog]; omega

def Terminal (answer : core.result.Result intuitif.select.StepOutcome intuitif.error.SelectionError) : Prop :=
  match answer with
  | .Ok (.Continue _) => False
  | _ => True

/-- A trace consists only of equations to the actual generated public step. -/
inductive Trace : intuitif.select.Search → Slice Bool → Nat → intuitif.select.Search → Slice Bool →
    core.result.Result intuitif.select.StepOutcome intuitif.error.SelectionError → Slice Bool → Prop
  | finish {search scratch answer updated}
      (executed : intuitif_capture.step search scratch = ok (answer, updated)) (terminal : Terminal answer) :
      Trace search scratch 1 search scratch answer updated
  | advance {search scratch next middle count last lastScratch answer updated}
      (executed : intuitif_capture.step search scratch = ok (.Ok (.Continue next), middle))
      (tail : Trace next middle count last lastScratch answer updated) :
      Trace search scratch (count + 1) last lastScratch answer updated

structure Summary (search : intuitif.select.Search) (scratch : Slice Bool) (count : Nat)
    (last : intuitif.select.Search) (lastScratch : Slice Bool)
    (answer : core.result.Result intuitif.select.StepOutcome intuitif.error.SelectionError) (updated : Slice Bool) : Prop where
  state : State last
  catalog : last.catalog = search.catalog
  limits : last.check_limits = search.check_limits
  work : last.work = search.work
  positive : 0 < count
  cursor : last.usage.attempts.val = search.usage.attempts.val + (count - 1)
  before : Intuit.Preserves scratch lastScratch 0 search.catalog.subject.query.formula.nodes.val.length
  executed : intuitif_capture.step last lastScratch = ok (answer, updated)
  terminal : Terminal answer
  outcome : Outcome last lastScratch (answer, updated)

theorem trace_summary (search : intuitif.select.Search) (state : State search) (scratch : Slice Bool)
    (count : Nat) (last : intuitif.select.Search) (lastScratch : Slice Bool)
    (answer : core.result.Result intuitif.select.StepOutcome intuitif.error.SelectionError) (updated : Slice Bool)
    (trace : Trace search scratch count last lastScratch answer updated) :
    Summary search scratch count last lastScratch answer updated := by
  induction trace with
  | finish executed terminal =>
    exact ⟨state, rfl, rfl, rfl, by omega, by simp, Intuit.preserves_refl _ _ _,
      executed, terminal, step_checked _ state _ _ executed⟩
  | @advance search scratch next middle count last lastScratch answer updated executed tail ih =>
    obtain ⟨nextState, catalog, limits, work, charged, _, _, kept⟩ :=
      continued search next state scratch middle executed
    have rest := ih nextState
    refine ⟨rest.state, rest.catalog.trans catalog, rest.limits.trans limits, rest.work.trans work,
      by omega, ?_, ?_, rest.executed, rest.terminal, rest.outcome⟩
    · have advanced := charged.1
      have later := rest.cursor
      have positive := rest.positive
      omega
    · have before := rest.before
      rw [catalog] at before
      exact Intuit.preserves_trans kept before

theorem trace_bound (search : intuitif.select.Search) (state : State search) (scratch : Slice Bool)
    (count : Nat) (last : intuitif.select.Search) (lastScratch : Slice Bool)
    (answer : core.result.Result intuitif.select.StepOutcome intuitif.error.SelectionError) (updated : Slice Bool)
    (trace : Trace search scratch count last lastScratch answer updated) :
    count ≤ max 1 (remaining search) := by
  induction trace with
  | finish _ _ => omega
  | @advance search scratch next middle count last lastScratch answer updated executed _ ih =>
    obtain ⟨nextState, _, _, _, _, positive, decreased, _⟩ :=
      continued search next state scratch middle executed
    have bounded := ih nextState
    omega

def resultUsage (answer : core.result.Result intuitif.select.StepOutcome intuitif.error.SelectionError) :
    intuitif.select.SearchUsage :=
  match answer with
  | .Err (.Refused _ _ usage) | .Err (.Checker _ _ usage) | .Ok (.NoMatch usage) => usage
  | .Ok (.Selected selected) => selected.usage
  | .Ok (.Continue next) => next.usage

theorem terminal_accounting (search : intuitif.select.Search) (state : State search)
    (scratch updated : Slice Bool)
    (answer : core.result.Result intuitif.select.StepOutcome intuitif.error.SelectionError)
    (executed : intuitif_capture.step search scratch = ok (answer, updated)) (terminal : Terminal answer) :
    Within search.check_limits search.work (resultUsage answer) ∧
      search.usage.attempts.val ≤ (resultUsage answer).attempts.val ∧
      (resultUsage answer).attempts.val ≤ search.usage.attempts.val + 1 ∧
      (resultUsage answer).attempts.val ≤ search.catalog.probes.val.length := by
  obtain ⟨_, outcome⟩ := step_checked search state scratch _ executed
  have cursor := state.cursor
  cases answer with
  | Err error =>
    cases error with
    | Refused index cause usage =>
      obtain ⟨_, same, _⟩ := outcome
      subst usage
      exact ⟨state.within, by simp [resultUsage], by simp [resultUsage], cursor⟩
    | Checker index error usage =>
      obtain ⟨_, charged, _⟩ := outcome
      have advanced := charged.1
      -- A checker contact is possible only before catalog exhaustion.
      have inside : search.usage.attempts.val < search.catalog.probes.val.length := by
        by_contra full
        have same : search.usage.attempts = Slice.len search.catalog.probes := by scalar_tac
        have emptyRun : intuitif_capture.step search scratch = ok (.Ok (.NoMatch search.usage), scratch) := by
          simp only [intuitif_capture.step, intuitif.select.Search.step, same, ite_true]
        have impossible := Result.ok.inj (emptyRun.symm.trans executed)
        cases impossible
      exact ⟨charged.2.2, by simp only [resultUsage]; omega,
        by simp only [resultUsage]; omega, by simp only [resultUsage]; omega⟩
  | Ok result =>
    cases result with
    | Continue next => exact False.elim terminal
    | Selected selected =>
      obtain ⟨catalog, index, inside, charged, _⟩ := outcome
      have advanced := charged.1
      have bound : search.usage.attempts.val < search.catalog.probes.val.length := by
        simpa only [catalog, index] using inside
      exact ⟨charged.2.2, by simp only [resultUsage]; omega,
        by simp only [resultUsage]; omega, by simp only [resultUsage]; omega⟩
    | NoMatch usage =>
      obtain ⟨full, within, _, unchanged | ⟨charged, _⟩⟩ := outcome
      · rcases unchanged with ⟨same, _, _⟩
        subst usage
        exact ⟨within, by simp [resultUsage], by simp [resultUsage], by simpa only [resultUsage] using full.le⟩
      · have advanced := charged.1
        exact ⟨within, by simp only [resultUsage]; omega,
          by simp only [resultUsage]; omega, by simpa only [resultUsage] using full.le⟩

/-- Every admitted search reaches a typed terminal result, including refusals. -/
theorem finite_terminal (search : intuitif.select.Search) (state : State search) (scratch : Slice Bool) :
    ∃ count last lastScratch answer updated,
      Trace search scratch count last lastScratch answer updated ∧ count ≤ max 1 (remaining search) := by
  generalize size : remaining search = available
  induction available using Nat.strong_induction_on generalizing search scratch with
  | h available ih =>
    obtain ⟨⟨answer, updated⟩, executed, outcome⟩ := step_run search state scratch
    cases answer with
    | Err error => exact ⟨1, search, scratch, .Err error, updated, .finish executed trivial, by omega⟩
    | Ok result =>
      cases result with
      | Selected selected =>
        exact ⟨1, search, scratch, .Ok (.Selected selected), updated, .finish executed trivial, by omega⟩
      | NoMatch usage =>
        exact ⟨1, search, scratch, .Ok (.NoMatch usage), updated, .finish executed trivial, by omega⟩
      | Continue next =>
        obtain ⟨nextState, _, _, _, _, positive, decreased, _⟩ :=
          continued search next state scratch updated executed
        obtain ⟨count, last, lastScratch, answer, final, tail, bounded⟩ :=
          ih (remaining next) (by omega) next nextState updated rfl
        exact ⟨count + 1, last, lastScratch, answer, final, .advance executed tail, by omega⟩

/-- Natural aggregate reservation, including the empty catalog's zero charge. -/
def fullScanCost (catalog : intuitif.catalog.Catalog) (limits : intuit.error.Limits) : Nat :=
  catalog.probes.val.length * cost limits

/-- The actual helper returns the exact natural reservation or arithmetic overflow. -/
def ReservationOutcome (catalog : intuitif.catalog.Catalog) (limits : intuit.error.Limits)
    (answer : core.result.Result Std.Usize intuit.error.Refusal) : Prop :=
  match answer with
  | .Ok work => work.val = fullScanCost catalog limits
  | .Err cause => cause = .Overflow ∧ Usize.max < fullScanCost catalog limits

theorem full_scan_reservation_empty (catalog : intuitif.catalog.Catalog)
    (limits : intuit.error.Limits) (empty : catalog.probes.val.length = 0) :
    intuitif_capture.catalog_full_scan_reservation catalog limits = ok (.Ok 0#usize) := by
  simp [intuitif_capture.catalog_full_scan_reservation,
    intuitif.catalog.Catalog.full_scan_reservation, core.slice.Slice.is_empty, Slice.length, empty]

theorem full_scan_reservation_run (catalog : intuitif.catalog.Catalog)
    (limits : intuit.error.Limits) :
    ∃ answer, intuitif_capture.catalog_full_scan_reservation catalog limits = ok answer ∧
      ReservationOutcome catalog limits answer := by
  by_cases empty : catalog.probes.val.length = 0
  · exact ⟨.Ok 0#usize, full_scan_reservation_empty catalog limits empty,
      by simp [ReservationOutcome, fullScanCost, empty]⟩
  · have positive : 1 ≤ catalog.probes.val.length := by omega
    have perStep : cost limits ≤ fullScanCost catalog limits := by
      simpa [fullScanCost] using Nat.mul_le_mul_right (cost limits) positive
    simp only [intuitif_capture.catalog_full_scan_reservation,
      intuitif.catalog.Catalog.full_scan_reservation, core.slice.Slice.is_empty,
      Slice.length, empty, decide_false, bind_tc_ok, Bool.false_eq_true, ↓reduceIte]
    have addition := Usize.checked_add_bv_spec limits.work 1#usize
    cases checked : Usize.checked_add limits.work 1#usize with
    | none =>
      simp only [checked] at addition
      refine ⟨.Err .Overflow, ?_, rfl, ?_⟩
      · simp only [lift, bind_tc_ok]
      · have tooLarge : Usize.max < cost limits := by simpa [cost] using addition
        omega
    | some reservation =>
      simp only [checked] at addition
      have reservationEq : reservation.val = cost limits := by simpa [cost] using addition.2.1
      have multiplication := Usize.checked_mul_bv_spec reservation (Slice.len catalog.probes)
      cases multiplied : Usize.checked_mul reservation (Slice.len catalog.probes) with
      | none =>
        simp only [multiplied] at multiplication
        refine ⟨.Err .Overflow, ?_, rfl, ?_⟩
        · simp only [lift, multiplied, bind_tc_ok]
        · simpa [fullScanCost, reservationEq, Nat.mul_comm] using multiplication
      | some work =>
        simp only [multiplied] at multiplication
        refine ⟨.Ok work, ?_, ?_⟩
        · simp only [lift, multiplied, bind_tc_ok]
        · simpa [ReservationOutcome, fullScanCost, reservationEq, Nat.mul_comm] using multiplication.2.1

theorem full_scan_reservation_checked (catalog : intuitif.catalog.Catalog)
    (limits : intuit.error.Limits) (answer : core.result.Result Std.Usize intuit.error.Refusal)
    (executed : intuitif_capture.catalog_full_scan_reservation catalog limits = ok answer) :
    ReservationOutcome catalog limits answer := by
  obtain ⟨actualAnswer, actual, checked⟩ := full_scan_reservation_run catalog limits
  have same := Result.ok.inj (actual.symm.trans executed)
  subst actualAnswer
  exact checked

theorem full_scan_reservation_overflow_iff (catalog : intuitif.catalog.Catalog)
    (limits : intuit.error.Limits) :
    intuitif_capture.catalog_full_scan_reservation catalog limits = ok (.Err .Overflow) ↔
      Usize.max < fullScanCost catalog limits := by
  constructor
  · intro executed
    exact (full_scan_reservation_checked catalog limits (.Err .Overflow) executed).2
  · intro tooLarge
    obtain ⟨answer, executed, checked⟩ := full_scan_reservation_run catalog limits
    cases answer with
    | Ok work =>
      have same : work.val = fullScanCost catalog limits := checked
      have bounded : work.val ≤ Usize.max := by scalar_tac
      omega
    | Err cause =>
      rcases checked with ⟨rfl, _⟩
      exact executed

/-- A valid remaining entry fits its pre-check reservation under the helper budget. -/
theorem full_scan_reservation_remaining (search : intuitif.select.Search) (state : State search)
    (budget : intuitif_capture.catalog_full_scan_reservation search.catalog search.check_limits =
      ok (.Ok search.work))
    (inside : search.usage.attempts.val < search.catalog.probes.val.length) :
    cost search.check_limits ≤ Usize.max ∧
      cost search.check_limits ≤ search.work.val - search.usage.reserved_work.val := by
  have total : search.work.val = fullScanCost search.catalog search.check_limits :=
    full_scan_reservation_checked search.catalog search.check_limits (.Ok search.work) budget
  have next : search.usage.attempts.val + 1 ≤ search.catalog.probes.val.length := by omega
  have covered := Nat.mul_le_mul_right (cost search.check_limits) next
  have accounting := state.within.1
  have bounded : search.work.val ≤ Usize.max := by scalar_tac
  simp only [Nat.add_mul, Nat.one_mul] at covered
  unfold fullScanCost at total
  omega

/-- The actual generated step may still return a checker error or any ordinary outcome. -/
theorem step_full_scan_reservation_not_refused (search : intuitif.select.Search) (state : State search)
    (scratch updated : Slice Bool)
    (answer : core.result.Result intuitif.select.StepOutcome intuitif.error.SelectionError)
    (budget : intuitif_capture.catalog_full_scan_reservation search.catalog search.check_limits =
      ok (.Ok search.work))
    (executed : intuitif_capture.step search scratch = ok (answer, updated)) :
    ∀ index cause usage, answer ≠ .Err (.Refused index cause usage) := by
  by_cases full : search.usage.attempts = Slice.len search.catalog.probes
  · have emptyRun : intuitif_capture.step search scratch = ok (.Ok (.NoMatch search.usage), scratch) := by
      simp only [intuitif_capture.step, intuitif.select.Search.step, full, ite_true]
    have same := Result.ok.inj (emptyRun.symm.trans executed)
    intro index cause usage refused
    rw [refused] at same
    cases same
  · have inside : search.usage.attempts.val < search.catalog.probes.val.length := by
      have cursor := state.cursor
      have different : search.usage.attempts.val ≠ search.catalog.probes.val.length := by
        intro h
        apply full
        scalar_tac
      omega
    obtain ⟨fits, remaining⟩ := full_scan_reservation_remaining search state budget inside
    intro index cause usage refused
    have outcome := step_checked search state scratch (.Err (.Refused index cause usage), updated)
      (by simpa only [refused] using executed)
    rcases outcome with ⟨_, _, _, _, (⟨_, tooLarge⟩ | ⟨_, _, tooSmall⟩)⟩ <;> omega

/-- The same helper budget excludes aggregate refusals throughout actual generated traces. -/
theorem trace_full_scan_reservation_not_refused (search : intuitif.select.Search) (state : State search)
    (scratch : Slice Bool) (count : Nat) (last : intuitif.select.Search) (lastScratch : Slice Bool)
    (answer : core.result.Result intuitif.select.StepOutcome intuitif.error.SelectionError) (updated : Slice Bool)
    (budget : intuitif_capture.catalog_full_scan_reservation search.catalog search.check_limits =
      ok (.Ok search.work))
    (trace : Trace search scratch count last lastScratch answer updated) :
    ∀ index cause usage, answer ≠ .Err (.Refused index cause usage) := by
  have summary := trace_summary search state scratch count last lastScratch answer updated trace
  have lastBudget : intuitif_capture.catalog_full_scan_reservation last.catalog last.check_limits =
      ok (.Ok last.work) := by
    rw [summary.catalog, summary.limits, summary.work]
    exact budget
  exact step_full_scan_reservation_not_refused last summary.state lastScratch updated answer lastBudget summary.executed


end Minerva.Verification.Intuitif.Selection

/-- info: 'Minerva.Verification.Intuitif.Selection.entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Selection.entry

/-- info: 'Minerva.Verification.Intuitif.Selection.ProfileAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Selection.ProfileAt

/-- info: 'Minerva.Verification.Intuitif.Selection.CandidateAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Selection.CandidateAt

/-- info: 'Minerva.Verification.Intuitif.Selection.Prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Selection.Prefix

/-- info: 'Minerva.Verification.Intuitif.Selection.cost' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Selection.cost

/-- info: 'Minerva.Verification.Intuitif.Selection.Within' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Selection.Within

/-- info: 'Minerva.Verification.Intuitif.Selection.State' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Selection.State

/-- info: 'Minerva.Verification.Intuitif.Selection.Charged' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Selection.Charged

/-- info: 'Minerva.Verification.Intuitif.Selection.Contact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Selection.Contact

/-- info: 'Minerva.Verification.Intuitif.Selection.Outcome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Selection.Outcome

/-- info: 'Minerva.Verification.Intuitif.Selection.prefix_extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Selection.prefix_extend

/-- info: 'Minerva.Verification.Intuitif.Selection.contact_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Selection.contact_none

/-- info: 'Minerva.Verification.Intuitif.Selection.start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Selection.start

/-- info: 'Minerva.Verification.Intuitif.Selection.step_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Selection.step_run

/-- info: 'Minerva.Verification.Intuitif.Selection.step_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Selection.step_checked

/-- info: 'Minerva.Verification.Intuitif.Selection.remaining' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Selection.remaining

/-- info: 'Minerva.Verification.Intuitif.Selection.continued' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Selection.continued

/-- info: 'Minerva.Verification.Intuitif.Selection.Terminal' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Selection.Terminal

/-- info: 'Minerva.Verification.Intuitif.Selection.Trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Selection.Trace

/-- info: 'Minerva.Verification.Intuitif.Selection.Summary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Selection.Summary

/-- info: 'Minerva.Verification.Intuitif.Selection.trace_summary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Selection.trace_summary

/-- info: 'Minerva.Verification.Intuitif.Selection.trace_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Selection.trace_bound

/-- info: 'Minerva.Verification.Intuitif.Selection.resultUsage' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Selection.resultUsage

/-- info: 'Minerva.Verification.Intuitif.Selection.terminal_accounting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Selection.terminal_accounting

/-- info: 'Minerva.Verification.Intuitif.Selection.finite_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Selection.finite_terminal

/-- info: 'Minerva.Verification.Intuitif.Selection.fullScanCost' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Selection.fullScanCost

/-- info: 'Minerva.Verification.Intuitif.Selection.ReservationOutcome' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Selection.ReservationOutcome

/-- info: 'Minerva.Verification.Intuitif.Selection.full_scan_reservation_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Selection.full_scan_reservation_empty

/-- info: 'Minerva.Verification.Intuitif.Selection.full_scan_reservation_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Selection.full_scan_reservation_run

/-- info: 'Minerva.Verification.Intuitif.Selection.full_scan_reservation_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Selection.full_scan_reservation_checked

/-- info: 'Minerva.Verification.Intuitif.Selection.full_scan_reservation_overflow_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Selection.full_scan_reservation_overflow_iff

/-- info: 'Minerva.Verification.Intuitif.Selection.full_scan_reservation_remaining' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Selection.full_scan_reservation_remaining

/-- info: 'Minerva.Verification.Intuitif.Selection.step_full_scan_reservation_not_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Selection.step_full_scan_reservation_not_refused

/-- info: 'Minerva.Verification.Intuitif.Selection.trace_full_scan_reservation_not_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Selection.trace_full_scan_reservation_not_refused
