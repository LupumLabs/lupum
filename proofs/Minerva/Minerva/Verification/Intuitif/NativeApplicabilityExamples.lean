import Minerva.Verification.Intuitif.ContinuationExamples

/-!
Concrete traces of the extracted native applicability adapter. The actual old
evaluation and owner survive transport; construction, admission and checking
are current contacts. Local `NoOffers` leaves the retained row open. These
examples establish no Rust compiler, borrow-checker, external-world or speedup
theorem and remain outside the public umbrella imports.
-/

namespace Minerva.Verification.Intuitif.NativeApplicabilityExamples

open Aeneas Aeneas.Std Result WP intuitif_capture
open ContinuationExamples

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
-- Bounded refusal branches share the same constructor and projection rules.
set_option linter.unusedSimpArgs false

private theorem add_exact (left right result : Std.Usize)
    (amount : result.val = left.val + right.val) : left + right = ok result := by
  obtain ⟨returned, actual, added⟩ := spec_imp_exists
    (Usize.add_spec (x := left) (y := right) (by scalar_tac))
  have same : returned = result := by scalar_tac
  simpa only [same] using actual

private theorem sub_exact (left right result : Std.Usize) (ordered : right.val ≤ left.val)
    (amount : result.val = left.val - right.val) : left - right = ok result := by
  obtain ⟨returned, actual, subtracted⟩ := spec_imp_exists
    (Usize.sub_spec (x := left) (y := right) ordered)
  have same : returned = result := by scalar_tac
  simpa only [same] using actual

private theorem increment0 : (0#usize + 1#usize) = ok 1#usize := add_exact _ _ _ (by decide)
private theorem increment1 : (1#usize + 1#usize) = ok 2#usize := add_exact _ _ _ (by decide)
private theorem increment2 : (2#usize + 1#usize) = ok 3#usize := add_exact _ _ _ (by decide)
private theorem increment3 : (3#usize + 1#usize) = ok 4#usize := add_exact _ _ _ (by decide)
private theorem increment4 : (4#usize + 1#usize) = ok 5#usize := add_exact _ _ _ (by decide)
private theorem increment5 : (5#usize + 1#usize) = ok 6#usize := add_exact _ _ _ (by decide)
private theorem increment6 : (6#usize + 1#usize) = ok 7#usize := add_exact _ _ _ (by decide)
private theorem subtract2 : (2#usize - 1#usize) = ok 1#usize := sub_exact _ _ _ (by decide) (by decide)
attribute [local simp] increment0 increment1 increment2 increment3 increment4 increment5 increment6 subtract2

private theorem length1 {α : Type} (a : α) (bound : [a].length ≤ Usize.max) :
    Slice.len (⟨[a], bound⟩ : Slice α) = 1#usize := by scalar_tac

private theorem length2 {α : Type} (a b : α) (bound : [a, b].length ≤ Usize.max) :
    Slice.len (⟨[a, b], bound⟩ : Slice α) = 2#usize := by scalar_tac

private theorem length3 {α : Type} (a b c : α) (bound : [a, b, c].length ≤ Usize.max) :
    Slice.len (⟨[a, b, c], bound⟩ : Slice α) = 3#usize := by scalar_tac

private theorem length4 {α : Type} (a b c d : α) (bound : [a, b, c, d].length ≤ Usize.max) :
    Slice.len (⟨[a, b, c, d], bound⟩ : Slice α) = 4#usize := by scalar_tac

attribute [local simp] length1 length2 length3 length4

private def preparationRound (checker : intuit.error.Limits) (work : Std.Usize) : continuation.RoundLimits :=
  ⟨limits, { limits with work := 0#usize }, ⟨1#usize, 1#usize⟩,
    checker, work⟩

private def currentRound : continuation.RoundLimits :=
  preparationRound { limits with work := 8#usize } 9#usize

private theorem limits_work : limits.work = 64#usize := rfl
attribute [local simp] limits_work

private def formula : intuit.formula.Formula :=
  ⟨2#usize, ⟨[.Atom 0#usize, .Atom 1#usize, .Or 0#usize 1#usize], by scalar_tac⟩⟩

private theorem formula_valid : Intuit.Formula.Valid formula.atoms.val formula.nodes := by
  intro index
  fin_cases index <;> simp [formula, Intuit.Formula.NodeValid]

private def query (state : runtime.State) : intuit.query.Query :=
  Intuit.Frontier.Classical.query formula (Array.to_slice (Continuation.valuation state))

private def rows : intuit.rows.Rows :=
  ⟨⟨[⟨0#usize, false⟩], by scalar_tac⟩, ⟨[], by simp⟩⟩

private def subject (state : runtime.State) : intuit.frontier.FrontierQuery :=
  ⟨⟨⟨rows, (query state).model.frame⟩, 2#usize,
      Array.to_slice (Continuation.valuation state)⟩, query state⟩

private theorem snapshot_valid (state : runtime.State) :
    Continuation.SnapshotValid (snapshot state) := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem query_canonical (state : runtime.State) (current : intuit.frontier.FrontierQuery)
    (binding : Continuation.QueryBinding (snapshot state) current) : current.query = query state := by
  have access : current.query.model.frame.access = (query state).model.frame.access := by
    apply Subtype.ext
    exact binding.access
  have worlds := binding.worlds
  have atoms := binding.atoms
  have values := binding.values
  have formulaAtoms := binding.formulaAtoms
  have nodes := binding.nodes
  have world := binding.world
  have cells : current.query.cells = 3#usize := by
    have value := binding.cells
    scalar_tac
  cases current with
  | mk observation q =>
    cases q with
    | mk model program atWorld cells =>
      cases model with
      | mk frame atoms values =>
        cases frame with
        | mk worlds accessibility =>
          cases program with
          | mk formulaAtoms nodes =>
            simp only [] at access worlds atoms values formulaAtoms nodes world cells
            simp_all [query, formula, snapshot, Intuit.Frontier.Classical.query,
              Intuit.Frontier.Classical.point, continuation.NODES, Array.to_slice, Array.make, Slice.len]
            scalar_tac

private theorem subject_canonical (state : runtime.State) (current : intuit.frontier.FrontierQuery)
    (binding : Continuation.QueryBinding (snapshot state) current) : current = subject state := by
  have canonical := query_canonical state current binding
  have prefixesSame := binding.prefixes
  have entriesSame := binding.entries
  have model := binding.valid.model
  rw [canonical] at model
  have frame : current.observation.reachability.frame = (query state).model.frame :=
    (congrArg intuit.model.Model.frame model).symm
  have atoms : current.observation.atoms = 2#usize :=
    (congrArg intuit.model.Model.atoms model).symm
  have values : current.observation.values = Array.to_slice (Continuation.valuation state) :=
    (congrArg intuit.model.Model.values model).symm
  cases current with
  | mk observation q =>
    cases observation with
    | mk reachability observedAtoms observedValues =>
      cases reachability with
      | mk records observedFrame =>
        cases records with
        | mk prefixes entries =>
          simp only [] at canonical prefixesSame entriesSame frame atoms values
          change prefixes = Array.to_slice continuation.PREFIXES at prefixesSame
          change entries = Array.to_slice (Std.Array.empty (Option Std.Usize)) at entriesSame
          subst q
          subst prefixes
          subst entries
          subst observedFrame
          subst observedAtoms
          subst observedValues
          simp [subject, rows, continuation.PREFIXES, Array.to_slice, Array.make, Std.Array.empty]

private theorem checked_contact (availability freshness replica : Bool) (state : runtime.State)
    (before : Slice Bool) (checked : CheckedRound availability freshness replica state before) :
    Continuation.EvaluationContact checked.pending.snapshot checked.preparedClosure before
      checked.preparedScratch round.evaluation checked.pending.judgement := by
  have snapshotValid := (Continuation.snapshot_checked _ _ checked.snapshot_run).1
  have facts := Continuation.prepare_checked _ _ snapshotValid closure before checked.preparedClosure
    checked.preparedScratch round _ checked.prepare_run
  obtain ⟨_, _, _, snapshotSame, _, contact, _, _, _, _⟩ := facts
  rw [checked.snapshot_same, checked.judgement_same]
  simpa only [snapshotSame] using contact

private theorem primary_history (availability freshness replica : Bool)
    (first : PrimaryRun availability freshness replica) :
    first.history = ⟨first.checked.pending.snapshot, first.checked.pending.judgement,
      first.checked.pending.usage, first.checked.pending.selection, .Primary,
      ⟨some (availability && freshness), none⟩⟩ := by
  have checked := Continuation.observe_checked _ _ _ _ first.observe_run
  simpa [first.checked.action, Continuation.firstAction, value, owner] using checked.2.2.2.2.2.2

private theorem origin_query (availability freshness replica : Bool)
    (first : PrimaryRun availability freshness replica) : first.history.judgement.query = query ⟨none, none⟩ := by
  rw [first.history_judgement, first.checked.valid.query]
  apply query_canonical
  simpa only [first.checked.snapshot_same] using first.checked.valid.bound

private theorem origin_work (availability freshness replica : Bool)
    (first : PrimaryRun availability freshness replica) : first.history.judgement.work = 7#usize := by
  obtain ⟨current, binding, same, _, outcome, _⟩ :=
    checked_contact availability freshness replica _ scratch first.checked
  have canonical : current.query = query ⟨none, none⟩ := by
    apply query_canonical
    simpa only [first.checked.snapshot_same] using binding
  have work := outcome.2.2.1
  have canonicalWork (Q : intuit.query.Query) (valid : Intuit.Model.Valid Q.model)
      (checked : Intuit.Query.Valid Q) (same : Q = query ⟨none, none⟩) :
      Intuit.Evaluation.work Q valid checked = 7 := by
    subst Q
    let input : Intuit.Frontier.Classical.Input formula
        (Array.to_slice (Continuation.valuation ⟨none, none⟩)) :=
      ⟨formula_valid, by decide, rfl⟩
    rw [Subsingleton.elim valid (Intuit.Frontier.Classical.model_valid formula _ input),
      Subsingleton.elim checked (Intuit.Frontier.Classical.query_valid formula _ input)]
    decide
  have exactWork := canonicalWork current.query
    (binding.valid.model.symm ▸ binding.valid.observation.model) binding.valid.query canonical
  rw [exactWork] at work
  rw [first.history_judgement]
  scalar_tac

private theorem origin_usage (availability freshness replica : Bool)
    (first : PrimaryRun availability freshness replica) :
    first.history.usage = ⟨4#usize, 64#usize, some 64#usize, some 2#usize⟩ := by
  have prepared := Continuation.prepare_checked _ _ (snapshot_valid ⟨none, none⟩)
    closure scratch first.checked.preparedClosure first.checked.preparedScratch round _ first.checked.prepare_run
  have selected := Continuation.probe_checked _ first.checked.prepared_valid _ _ _ first.checked.probe_run
  rw [primary_history, selected.2.2.2.2.1, prepared.2.2.2.2.2.2.1]
  rfl

private theorem construction_canonical (state : runtime.State) :
    ∃ after, Applicability.ConstructionContact (snapshot state) closure after limits (subject state) := by
  obtain ⟨current, after, constructed⟩ := construction_run state
  have binding := (Applicability.construction_binding _ (snapshot_valid state) _ _ _ _ constructed).1
  rw [subject_canonical state current binding] at constructed
  exact ⟨after, constructed⟩

private theorem construction_written (state : runtime.State) (after : Slice Bool)
    (constructed : Applicability.ConstructionContact (snapshot state) closure after limits (subject state)) :
    after.val = [true] := by
  obtain ⟨records, reachability, presentation, program, rowsRun, reachRun, _, _, _⟩ := constructed
  have checkedRows := (Intuit.Rows.new_eq_ok_iff _ _ _ _).mp rowsRun
  have valid : Intuit.Rows.Valid records := checkedRows.1 ▸ checkedRows.2.2.2.1
  have count : records.prefixes.val.length = 1 := by
    rw [checkedRows.1]
    simp [snapshot, continuation.PREFIXES, Array.to_slice, Array.make]
  obtain ⟨pair, actual, checked⟩ := Intuit.Reachability.Construction.construct records valid closure limits
  cases Result.ok.inj (actual.symm.trans reachRun)
  have built := checked.2.2.2
  have worlds : reachability.frame.worlds = 1#usize := by
    have actualWorlds := built.worlds
    scalar_tac
  have access := Continuation.one_world_access reachability.frame built.frame_valid worlds
  have stored := built.storage
  rw [access, count] at stored
  have size : after.val.length = 1 := by simpa [closure] using checked.1.1
  simp only [Nat.one_mul] at stored
  rw [← size, List.take_length] at stored
  exact stored.symm

private def replicaProfile : Slice Bool := ⟨[false, true], by scalar_tac⟩

private def replicaProbes : Slice intuitif.catalog.Probe :=
  ⟨[⟨0#usize, 2#usize⟩], by scalar_tac⟩

private def replicaCatalog : intuitif.catalog.Catalog :=
  ⟨subject ⟨some false, none⟩, replicaProbes, ⟨[true, false, false, true], by scalar_tac⟩⟩

private def currentSearch (checker : intuit.error.Limits) (work : Std.Usize) : intuitif.select.Search :=
  ⟨replicaCatalog, checker, work, ⟨0#usize, 0#usize⟩⟩

private theorem replica_catalog_valid : Admission.Valid replicaCatalog := by
  intro index
  fin_cases index
  unfold Admission.HeaderValid
  decide

private theorem replica_admission :
    intuitif.catalog.Catalog.new (subject ⟨some false, none⟩) replicaProbes
      (Array.to_slice continuation.PROFILES) currentRound.admission = ok (.Ok replicaCatalog) := by
  have ready : Admission.Ready (subject ⟨some false, none⟩) replicaProbes
      (Array.to_slice continuation.PROFILES) currentRound.admission :=
    ⟨by decide, by decide, by
      simpa [Admission.Valid, replicaCatalog, continuation.PROFILES, Array.to_slice,
        Array.make] using replica_catalog_valid⟩
  obtain ⟨answer, actual, checked⟩ := Admission.run (subject ⟨some false, none⟩) replicaProbes
    (Array.to_slice continuation.PROFILES) currentRound.admission
  cases answer with
  | Err refusal => exact False.elim (checked ready)
  | Ok returned =>
    simpa [intuitif_capture.catalog, checked.1, replicaCatalog, continuation.PROFILES,
      Array.to_slice, Array.make] using actual

private theorem replica_slice : core.array.Array.index (core.ops.index.IndexSlice
    (core.slice.index.SliceIndexRangeUsizeSlice intuitif.catalog.Probe))
    continuation.PROBES ⟨1#usize, 2#usize⟩ = ok replicaProbes := by
  rw [Array.index_SliceIndexRangeUsizeSlice]
  obtain ⟨returned, actual, contents, _⟩ := spec_imp_exists
    (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
      (s := Array.to_slice continuation.PROBES) ⟨1#usize, 2#usize⟩ (by decide)
      (by simp [continuation.PROBES, Array.to_slice, Array.make]))
  have same : returned = replicaProbes := by
    apply Subtype.ext
    simpa [continuation.PROBES, Array.to_slice, Array.make, replicaProbes, List.slice] using contents
  simpa only [same] using actual

private theorem current_subject_valid : Intuit.Frontier.Query.Valid (subject ⟨some false, none⟩) := by
  obtain ⟨after, constructed⟩ := construction_canonical ⟨some false, none⟩
  exact (Applicability.construction_binding _ (snapshot_valid _) _ _ _ _ constructed).1.valid

private theorem search_state : Selection.State (currentSearch currentRound.checker currentRound.search_work) :=
  ⟨replica_catalog_valid, current_subject_valid, by simp [Selection.Within, Selection.cost,
      currentSearch, currentRound, limits], by decide, by simp [Selection.Prefix, currentSearch]⟩

private theorem replica_profile : Selection.ProfileAt replicaCatalog 0 replicaProfile := by
  simp [Selection.ProfileAt, Selection.entry, replicaCatalog, replicaProbes, replicaProfile,
    subject, query, formula, Array.to_slice, List.slice]

private theorem checker_ready (before : Slice Bool) (capacity : 3 ≤ before.val.length) :
    Intuit.Frontier.Check.Ready (subject ⟨some false, none⟩) 0#usize replicaProfile before currentRound.checker := by
  have input : Intuit.Frontier.Classical.Input formula replicaProfile :=
    ⟨formula_valid, by decide, rfl⟩
  have profile : Intuit.Frontier.CheckedProfile.At (subject ⟨some false, none⟩) 0#usize replicaProfile := by
    refine ⟨rfl, ?_, ?_⟩
    · intro atom inside
      have positions : atom = 0 ∨ atom = 1 := by change atom < 2 at inside; omega
      rcases positions with rfl | rfl <;> unfold Intuit.Frontier.Scan.AtomAt <;> decide
    · intro impossible
      have pending : Intuit.Frontier.CheckedProfile.pending (subject ⟨some false, none⟩) 0#usize = true := rfl
      rw [pending] at impossible
      cases impossible
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, capacity⟩, input, by decide, profile, rfl, ?_⟩
  change 8 ≤ 8
  decide

private theorem selected_search (before : Slice Bool) (capacity : 3 ≤ before.val.length) :
    ∃ selected after,
      intuitif_capture.step (currentSearch currentRound.checker currentRound.search_work) before =
        ok (.Ok (.Selected selected), after) ∧
      selected.catalog = replicaCatalog ∧ selected.index = 0#usize ∧
      selected.witness.values = replicaProfile ∧ selected.witness.subject = replicaCatalog.subject ∧
      selected.usage = ⟨1#usize, 9#usize⟩ ∧ Intuit.Preserves before after 0 3 := by
  let search := currentSearch currentRound.checker currentRound.search_work
  obtain ⟨witness, acceptedScratch, accepted⟩ :=
    (Intuit.Frontier.Check.accepts_iff (subject ⟨some false, none⟩) current_subject_valid
      0#usize replicaProfile before currentRound.checker).mpr (checker_ready before capacity)
  have contactValue {answer : core.result.Result (Option intuit.frontier.FrontierWitness) intuit.error.Error}
      {after : Slice Bool} (contact : Selection.Contact search before after answer) :
      answer = .Ok (some witness) := by
    obtain ⟨offered, profile, checked⟩ := contact
    have same : offered = replicaProfile := Subtype.ext (profile.trans replica_profile.symm)
    subst offered
    change intuit.frontier.FrontierQuery.check (subject ⟨some false, none⟩) 0#usize
      replicaProfile before currentRound.checker = ok (answer, after) at checked
    exact congrArg Prod.fst (Result.ok.inj (checked.symm.trans accepted))
  obtain ⟨⟨answer, after⟩, actual, checked⟩ := Selection.step_run search search_state before
  cases answer with
  | Err failure =>
    cases failure with
    | Refused index cause usage =>
      rcases checked.2.2.2.2 with ⟨_, overflow⟩ | ⟨_, _, short⟩
      · change Usize.max < 9 at overflow
        have bounded : 9 ≤ Usize.max := by scalar_tac
        omega
      · change 9 - 0 < 9 at short
        omega
    | Checker index error usage => cases contactValue checked.2.2.2
  | Ok result =>
    cases result with
    | Continue next => cases contactValue checked.2.2.2.2.2.2.2
    | NoMatch usage =>
      rcases checked.2.2.2.2 with stopped | advanced
      · have empty := stopped.2.1
        change 0 = 1 at empty
        omega
      · cases contactValue advanced.2
    | Selected selected =>
      have facts := Contract.selected_contract search search_state before after selected actual
      have index : selected.index = 0#usize := facts.index
      have profile : selected.witness.values = replicaProfile := by
        apply Subtype.ext
        have binding := facts.profile
        rw [facts.catalog, index] at binding
        exact binding.trans replica_profile.symm
      have usage : selected.usage = ⟨1#usize, 9#usize⟩ := by
        have charged := facts.charged
        cases usageEq : selected.usage with
        | mk attempts reserved =>
          simp only [Selection.Charged, usageEq] at charged
          have attemptsEq : attempts.val = 0 + 1 := charged.1
          have reservedEq : reserved.val = 0 + 9 := charged.2.1
          congr 1 <;> scalar_tac
      exact ⟨selected, after, actual, facts.catalog, index, profile,
        facts.subject.trans (congrArg intuitif.catalog.Catalog.subject facts.catalog), usage, facts.scratch_frame⟩

private theorem search_budget_refusal (before : Slice Bool) :
    intuitif_capture.step (currentSearch currentRound.checker 8#usize) before =
      ok (.Err (.Refused 0#usize (.Budget .Work) ⟨0#usize, 0#usize⟩), before) := by
  let search := currentSearch currentRound.checker 8#usize
  have state : Selection.State search :=
    ⟨replica_catalog_valid, current_subject_valid, by simp [Selection.Within, Selection.cost,
      search, currentSearch], by decide, by simp [Selection.Prefix, search, currentSearch]⟩
  have impossible (usage : intuitif.select.SearchUsage) (charged : Selection.Charged search usage) : False := by
    have reserved := charged.2.1
    have bound := charged.2.2.2
    change usage.reserved_work.val = 0 + 9 at reserved
    change usage.reserved_work.val ≤ 8 at bound
    omega
  obtain ⟨⟨answer, after⟩, actual, checked⟩ := Selection.step_run search state before
  cases answer with
  | Err error =>
    cases error with
    | Refused index cause usage =>
      obtain ⟨indexSame, usageSame, unchanged, alternatives⟩ := checked.2
      rcases alternatives with ⟨_, overflow⟩ | ⟨causeSame, _, _⟩
      · change Usize.max < 9 at overflow
        have bounded : 9 ≤ Usize.max := by scalar_tac
        omega
      · have afterSame : after = before := unchanged
        change index = 0#usize at indexSame
        change usage = ⟨0#usize, 0#usize⟩ at usageSame
        simpa only [indexSame, usageSame, afterSame, causeSame] using actual
    | Checker index error usage => exact False.elim (impossible usage checked.2.2.1)
  | Ok outcome =>
    cases outcome with
    | Continue next => exact False.elim (impossible next.usage checked.2.2.2.2.1)
    | Selected selected => exact False.elim (impossible selected.usage checked.2.2.2.2.1)
    | NoMatch usage =>
      rcases checked.2.2.2.2 with stopped | advanced
      · have empty := stopped.2.1
        change 0 = 1 at empty
        omega
      · exact False.elim (impossible usage advanced.1)

private def dirtyScratch : Slice Bool := scratch.setAtNat 0 false

private theorem replica_profile_paid :
    intuit.frontier.FrontierQuery.profile (subject ⟨some false, none⟩) 0#usize replicaProfile ⟨4#usize⟩ =
      ok (.Ok (some ⟨2#usize⟩)) := by
  obtain ⟨_, input, inside, compatible, _, _⟩ := checker_ready scratch (by decide)
  obtain ⟨answer, actual, checked⟩ := Intuit.Frontier.CheckedProfile.run
    (subject ⟨some false, none⟩) current_subject_valid 0#usize inside replicaProfile rfl ⟨4#usize⟩
  cases answer with
  | Err refusal => exact False.elim (checked.2 ⟨compatible, by decide⟩)
  | Ok returned =>
    cases returned with
    | none => exact False.elim (checked compatible)
    | some rest =>
      have remaining : rest.remaining = 2#usize := by
        have cost := checked.2
        change rest.remaining.val + 2 = 4 at cost
        scalar_tac
      cases rest
      simp only [] at remaining
      subst_vars
      exact actual

private theorem first_cell_written :
    intuit.evaluate.row (Intuit.Frontier.Classical.point formula replicaProfile) (.Atom 0#usize) 0#usize
      scratch ⟨1#usize⟩ = ok (.Ok ⟨0#usize⟩, dirtyScratch) := by
  let model := Intuit.Frontier.Classical.point formula replicaProfile
  let input : Intuit.Frontier.Classical.Input formula replicaProfile :=
    ⟨formula_valid, by decide, rfl⟩
  let valid := Intuit.Frontier.Classical.model_valid formula replicaProfile input
  let prior : Fin 0 → Fin model.frame.worlds.val → Bool := fun index => Fin.elim0 index
  obtain ⟨answer, actual, checked⟩ := Intuit.Row.cell model valid (.Atom 0#usize) 0#usize 0#usize
    (by change 0 < 2; decide) prior scratch ⟨1#usize⟩ (by decide) (by decide)
    (by intro index; exact Fin.elim0 index)
  have step : intuit.evaluate.row_loop.body model.frame.worlds model.frame.access model.atoms model.values
      0#usize (.Atom 0#usize) scratch ⟨1#usize⟩ 0#usize =
      ok (.cont (.Atom 0#usize, dirtyScratch, ⟨0#usize⟩, 1#usize)) := by
    cases answer with
    | done returned =>
      cases returned with
      | mk result updated =>
        cases result with
        | Ok _ => exact False.elim checked
        | Err _ =>
          have short := checked.2.1
          change 1 < 1 at short
          omega
    | cont next =>
      rcases next with ⟨nextNode, updated, remaining, nextWorld⟩
      obtain ⟨sameNode, world, paid, written⟩ := checked
      have nextWorldSame : nextWorld = 1#usize := by scalar_tac
      have remainingSame : remaining = ⟨0#usize⟩ := by
        cases remaining
        change _ + 1 = 1 at paid
        congr 1
        scalar_tac
      have updatedSame : updated = dirtyScratch := written
      simpa only [sameNode, nextWorldSame, remainingSame, updatedSame] using actual
  unfold intuit.evaluate.row intuit.evaluate.row_loop
  simp only [model, Intuit.Frontier.Classical.point, formula] at step ⊢
  rw [Aeneas.Std.loop.eq_1]
  rw [step]
  simp only [bind_tc_ok]
  rw [Aeneas.Std.loop.eq_1]
  simp [intuit.evaluate.row_loop.body, model, bind_tc_ok]

private theorem partial_table_refused :
    intuit.evaluate.table (Intuit.Frontier.Classical.point formula replicaProfile) formula scratch ⟨2#usize⟩ =
      ok (.Err (.Budget .Work), dirtyScratch) := by
  have first : intuit.evaluate.table_loop.body 1#usize ⟨[true], by scalar_tac⟩ 2#usize replicaProfile
      formula.nodes scratch ⟨2#usize⟩ 0#usize = ok (.cont (dirtyScratch, ⟨0#usize⟩, 1#usize)) := by
    have row : intuit.evaluate.row ⟨⟨1#usize, ⟨[true], by scalar_tac⟩⟩, 2#usize, replicaProfile⟩
        (.Atom 0#usize) 0#usize scratch ⟨1#usize⟩ = ok (.Ok ⟨0#usize⟩, dirtyScratch) := first_cell_written
    simp [intuit.evaluate.table_loop.body, intuit.error.Budget.spend, formula,
      Slice.index_usize, row, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTry.branch]
  have stopped : intuit.evaluate.table_loop.body 1#usize ⟨[true], by scalar_tac⟩ 2#usize replicaProfile
      formula.nodes dirtyScratch ⟨0#usize⟩ 1#usize = ok (.done (.Err (.Budget .Work), dirtyScratch)) := by
    simp [intuit.evaluate.table_loop.body, intuit.error.Budget.spend, formula, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]
  unfold intuit.evaluate.table intuit.evaluate.table_loop
  simp only [Intuit.Frontier.Classical.point, formula] at first stopped ⊢
  rw [Aeneas.Std.loop.eq_1]
  rw [first]
  simp only [bind_tc_ok]
  rw [Aeneas.Std.loop.eq_1]
  rw [stopped]

private theorem partial_evaluation_refused :
    intuit.evaluate.Query.evaluate (Intuit.Frontier.Classical.query formula replicaProfile) scratch
      { limits with work := 2#usize } = ok (.Err (.Budget .Work), dirtyScratch) := by
  have table := partial_table_refused
  simp only [Intuit.Frontier.Classical.point, formula, replicaProfile, scratch] at table
  simp [intuit.evaluate.Query.evaluate, Intuit.Frontier.Classical.query, Intuit.Frontier.Classical.point,
    formula, replicaProfile, scratch, limits, intuit.error.bound, table, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]

private theorem partial_classical_refused :
    intuit.frontier.classical formula replicaProfile scratch { limits with work := 2#usize } =
      ok (.Err (.Budget .Work), dirtyScratch) := by
  have value : intuit.frontier.classical_value formula replicaProfile scratch { limits with work := 2#usize } =
      ok (.Err (.Budget .Work), dirtyScratch) := by
    unfold intuit.frontier.classical_value
    simp only [Array.to_slice, Array.make, lift, bind_tc_ok]
    change intuit.frontier.classified_work (Intuit.Frontier.Classical.query formula replicaProfile) scratch
      { limits with work := 2#usize } = _
    unfold intuit.frontier.classified_work
    rw [partial_evaluation_refused]
    simp [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]
  unfold intuit.frontier.classical
  rw [value]
  simp [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]

private theorem dirty_checker_refused :
    intuit.frontier.FrontierQuery.check (subject ⟨some false, none⟩) 0#usize replicaProfile scratch
      { limits with work := 4#usize } = ok (.Err (.Refused (.Budget .Work)), dirtyScratch) := by
  have capacity : Intuit.Frontier.Capacity (subject ⟨some false, none⟩) scratch { limits with work := 4#usize } :=
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  obtain ⟨answer, actual, checked⟩ := Intuit.Frontier.preflight (subject ⟨some false, none⟩) scratch
    { limits with work := 4#usize }
  have preflight : intuit.frontier.FrontierQuery.preflight (subject ⟨some false, none⟩) scratch
      { limits with work := 4#usize } = ok (.Ok ()) := by
    have same := checked.mpr capacity
    simpa only [same] using actual
  have outside : ¬0#usize ≥ (subject ⟨some false, none⟩).query.model.frame.worlds := by change ¬0 ≥ 1; decide
  have shape : intuit.error.shape .Valuation (subject ⟨some false, none⟩).query.model.atoms (Slice.len replicaProfile) =
      ok (.Ok ()) := by
    change intuit.error.shape .Valuation 2#usize 2#usize = _
    simp [intuit.error.shape]
  simp only [intuit.frontier.FrontierQuery.check, outside, ite_false, shape, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry.branch]
  rw [preflight]
  simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
  rw [replica_profile_paid]
  simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
  rw [show intuit.frontier.classical (subject ⟨some false, none⟩).query.formula replicaProfile scratch
      { limits with work := 2#usize } = _ from partial_classical_refused]
  simp [bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    intuit.error.Error.Insts.CoreConvertFromRefusal.from]

private theorem dirty_search_refused :
    intuitif_capture.step (currentSearch { limits with work := 4#usize } 5#usize) scratch =
      ok (.Err (.Checker 0#usize (.Refused (.Budget .Work)) ⟨1#usize, 5#usize⟩), dirtyScratch) := by
  let search := currentSearch { limits with work := 4#usize } 5#usize
  have state : Selection.State search :=
    ⟨replica_catalog_valid, current_subject_valid, by simp [Selection.Within, Selection.cost,
      search, currentSearch], by decide, by simp [Selection.Prefix, search, currentSearch]⟩
  have contactValue {answer : core.result.Result (Option intuit.frontier.FrontierWitness) intuit.error.Error}
      {after : Slice Bool} (contact : Selection.Contact search scratch after answer) :
      answer = .Err (.Refused (.Budget .Work)) ∧ after = dirtyScratch := by
    obtain ⟨offered, profile, actual⟩ := contact
    have same : offered = replicaProfile := Subtype.ext (profile.trans replica_profile.symm)
    subst offered
    change intuit.frontier.FrontierQuery.check (subject ⟨some false, none⟩) 0#usize replicaProfile scratch
      { limits with work := 4#usize } = ok (answer, after) at actual
    have agreed := Result.ok.inj (actual.symm.trans dirty_checker_refused)
    exact ⟨congrArg Prod.fst agreed, congrArg Prod.snd agreed⟩
  obtain ⟨⟨answer, after⟩, actual, checked⟩ := Selection.step_run search state scratch
  cases answer with
  | Err failure =>
    cases failure with
    | Refused index cause usage =>
      rcases checked.2.2.2.2 with ⟨_, overflow⟩ | ⟨_, _, short⟩
      · change Usize.max < 5 at overflow
        have bounded : 5 ≤ Usize.max := by scalar_tac
        omega
      · change 5 - 0 < 5 at short
        omega
    | Checker index error usage =>
      obtain ⟨indexSame, charged, contact⟩ := checked.2
      obtain ⟨errorSame, afterSame⟩ := contactValue contact
      have usageSame : usage = ⟨1#usize, 5#usize⟩ := by
        cases usage with
        | mk attempts reserved =>
          have attemptsValue := charged.1
          have reservedValue := charged.2.1
          change attempts.val = 0 + 1 at attemptsValue
          change reserved.val = 0 + 5 at reservedValue
          congr 1 <;> scalar_tac
      cases errorSame
      change index = 0#usize at indexSame
      change after = dirtyScratch at afterSame
      simpa only [indexSame, usageSame, afterSame] using actual
  | Ok result =>
    cases result with
    | Continue next => cases (contactValue checked.2.2.2.2.2.2.2).1
    | Selected selected => cases (contactValue checked.2.2.2.2.2).1
    | NoMatch usage =>
      rcases checked.2.2.2.2 with stopped | advanced
      · have empty := stopped.2.1
        change 0 = 1 at empty
        omega
      · cases (contactValue advanced.2).1

private theorem endpoint_evaluation (replica : Bool) (before : Slice Bool) (capacity : 3 ≤ before.val.length) :
    ∃ judgement after, intuit.evaluate.Query.evaluate (query ⟨some false, some replica⟩) before limits =
      ok (.Ok judgement, after) ∧ judgement.query = query ⟨some false, some replica⟩ ∧
      judgement.truth = (if replica then .Forced else .NegationForced) ∧ Intuit.Preserves before after 0 3 := by
  let values := Array.to_slice (Continuation.valuation ⟨some false, some replica⟩)
  let input : Intuit.Frontier.Classical.Input formula values :=
    ⟨formula_valid, by decide, rfl⟩
  let model := Intuit.Frontier.Classical.model_valid formula values input
  let checked := Intuit.Frontier.Classical.query_valid formula values input
  have space : Intuit.Evaluation.Capacity (query ⟨some false, some replica⟩) before limits :=
    ⟨by change 1 ≤ 1; decide, by change 2 ≤ 2; decide, by change 3 ≤ 3; decide,
      by change 1 ≤ 4; decide, by change 2 ≤ 4; decide, by change 3 ≤ 4; decide, capacity⟩
  have enough : Intuit.Evaluation.work (query ⟨some false, some replica⟩) model checked ≤ limits.work.val := by
    cases replica <;> decide
  obtain ⟨⟨answer, after⟩, actual, frame, outcome⟩ := Intuit.Evaluation.run
    (query ⟨some false, some replica⟩) model checked before limits space
  cases answer with
  | Err refusal => exact False.elim (Nat.not_lt_of_ge enough outcome.2)
  | Ok judgement =>
    have positive := Intuit.Frontier.Classical.forces_iff formula values input
    have negative := (Intuit.Model.semantic _ model).evaluate_iff_forces
      (Intuit.Frontier.Classical.formula formula values input).neg ⟨0, by change 0 < 1; decide⟩
    have positiveValue : Intuit.Frontier.Classical.value formula values input = replica := by cases replica <;> rfl
    have negativeValue : (Intuit.Model.semantic _ model).evaluate
        (Intuit.Frontier.Classical.formula formula values input).neg ⟨0, by change 0 < 1; decide⟩ = !replica :=
      by cases replica <;> rfl
    rw [positiveValue] at positive
    rw [negativeValue] at negative
    have negativeAt : (Intuit.Model.semantic _ model).semantic.Forces
        ⟨⟨0, by change 0 < 1; decide⟩⟩ (Intuit.Frontier.Classical.formula formula values input).neg ↔ replica = false := by
      simpa only [Bool.not_eq_true'] using negative.symm
    have meaning : Intuit.ForcesTruth (Intuit.Model.semantic _ model).semantic
        ⟨⟨0, by change 0 < 1; decide⟩⟩ (Intuit.Frontier.Classical.formula formula values input) judgement.truth := outcome.2.2.2
    have truth : judgement.truth = (if replica then .Forced else .NegationForced) := by
      cases classification : judgement.truth with
      | Forced =>
        simp only [classification, Intuit.ForcesTruth] at meaning
        have present := positive.mp meaning
        simp only [present, ite_true]
      | Neither =>
        simp only [classification, Intuit.ForcesTruth] at meaning
        have absent : replica = false := Bool.eq_false_iff.mpr (fun present => meaning.1 (positive.mpr present))
        exact False.elim (meaning.2 (negativeAt.mpr absent))
      | NegationForced =>
        simp only [classification, Intuit.ForcesTruth] at meaning
        have absent := negativeAt.mp meaning
        simp only [absent, Bool.false_eq_true, ite_false]
    exact ⟨judgement, after, actual, outcome.1, truth, frame⟩

private theorem endpoint_prepare (availability freshness replica : Bool) (before : Slice Bool)
    (capacity : 3 ≤ before.val.length) :
    ∃ (judgement : intuit.evaluate.Judgement) (afterClosure afterScratch : Slice Bool),
      continuation_prepare (value availability freshness replica ⟨some false, some replica⟩)
        (snapshot ⟨some false, some replica⟩) closure before round =
        ok ((if replica then continuation.PrepareOutcome.Forced else continuation.PrepareOutcome.NoOffers)
          (value availability freshness replica ⟨some false, some replica⟩) judgement
          ⟨4#usize, 64#usize, some 64#usize, none⟩, afterClosure, afterScratch) ∧
      judgement.truth = (if replica then .Forced else .NegationForced) ∧
      judgement.query = query ⟨some false, some replica⟩ ∧ Intuit.Preserves before afterScratch 0 3 := by
  obtain ⟨afterClosure, constructed⟩ := construction_canonical ⟨some false, some replica⟩
  obtain ⟨records, reachability, presentation, program, rowsRun, reachRun, pointRun, programRun, queryRun⟩ := constructed
  obtain ⟨judgement, afterScratch, evaluation, sameQuery, truth, frame⟩ := endpoint_evaluation replica before capacity
  have matching : continuation.Snapshot.matches (snapshot ⟨some false, some replica⟩) ⟨some false, some replica⟩ = ok true :=
    (Continuation.matches_exact _ _).mpr rfl
  have actual : continuation_prepare (value availability freshness replica ⟨some false, some replica⟩)
      (snapshot ⟨some false, some replica⟩) closure before round =
      ok ((if replica then continuation.PrepareOutcome.Forced else continuation.PrepareOutcome.NoOffers)
        (value availability freshness replica ⟨some false, some replica⟩) judgement
        ⟨4#usize, 64#usize, some 64#usize, none⟩, afterClosure, afterScratch) := by
    unfold continuation_prepare continuation.Continuation.prepare
    simp only [value, owner, runtime.Owner.impl.state, bind_tc_ok, matching, ite_true, round, lift]
    rw [rowsRun]
    simp only [bind_tc_ok, uncurry]
    rw [reachRun]
    simp only [bind_tc_ok, uncurry]
    rw [pointRun]
    simp only [bind_tc_ok]
    rw [programRun]
    simp only [bind_tc_ok]
    rw [queryRun]
    simp only [bind_tc_ok, intuit.frontier.FrontierQuery.impl.query, subject]
    rw [evaluation]
    cases replica <;>
      simp [truth, intuit.evaluate.Judgement.is_forced, bind_tc_ok, value, owner]
  exact ⟨judgement, afterClosure, afterScratch, actual, truth, sameQuery, frame⟩

private def settledOf {availability freshness replica : Bool}
    (first : PrimaryRun availability freshness replica) : continuation.Settled :=
  ⟨value availability freshness replica ⟨some (availability && freshness), none⟩,
    ⟨.Primary, availability && freshness⟩, first.history⟩

private def preparedOf (settled : continuation.Settled) (checker : intuit.error.Limits)
    (work : Std.Usize) : continuation.ApplicablePrepared :=
  ⟨settled, snapshot ⟨some false, none⟩, query ⟨some false, none⟩,
    ⟨4#usize, 64#usize, none, some 1#usize⟩, ⟨7#usize, 7#usize⟩,
    currentSearch checker work⟩

private theorem settlement_run (availability freshness replica : Bool)
    (first : PrimaryRun availability freshness replica) :
    pending_observe_settled first.checked.pending output =
      ok (.Observed (settledOf first), first.observedOutput) := by
  unfold pending_observe_settled continuation.Pending.observe_settled
  rw [show continuation.Pending.observe first.checked.pending output = _ from first.observe_run]
  rfl

private theorem prepare_reused (availability freshness replica : Bool)
    (first : PrimaryRun availability freshness replica) (negative : (availability && freshness) = false)
    (checker : intuit.error.Limits) (work : Std.Usize)
    (after : Slice Bool)
    (constructed : Applicability.ConstructionContact (snapshot ⟨some false, none⟩) closure after limits
      (subject ⟨some false, none⟩)) :
    settled_prepare_applicable (settledOf first) (snapshot ⟨some false, none⟩) closure
      (preparationRound checker work) 7#usize =
      ok (.Ready (preparedOf (settledOf first) checker work), after) := by
  obtain ⟨records, reachability, presentation, program, rowsRun, reachRun, pointRun, programRun, queryRun⟩ := constructed
  have action : first.history.action = .Primary := by rw [primary_history]
  have truth : first.history.judgement.truth = .NegationForced := by
    rw [first.history_judgement, first.checked.judgement_same]
    exact first.checked.finite_negative
  have oldQuery := origin_query availability freshness replica first
  have matching : continuation.Snapshot.matches (snapshot ⟨some false, none⟩) ⟨some false, none⟩ = ok true :=
    (Continuation.matches_exact _ _).mpr rfl
  simp only [snapshot, Continuation.valuation, continuation.NODES, continuation.PREFIXES,
    continuation.PROFILES, Array.to_slice, Array.make, Std.Array.empty, Option.getD] at matching rowsRun pointRun programRun
  have admission := replica_admission
  simp only [subject, query, formula, replicaCatalog, replicaProbes, Continuation.valuation, Option.getD,
    currentRound, preparationRound, continuation.PROFILES, Array.to_slice, Array.make] at admission
  have sliced := replica_slice
  rw [Array.index_SliceIndexRangeUsizeSlice] at sliced
  simp only [Array.to_slice] at sliced
  -- Constructor equations stop reduction at each actual current service call.
  simp only [settled_prepare_applicable, continuation.Settled.prepare_applicable]
  simp [settledOf, negative, action, truth, first.history_snapshot, oldQuery,
    continuation.Continuation.state, runtime.Owner.impl.state, value, owner,
    continuation.TransportUsage.spend, continuation.initial_record, continuation.primary_action,
    continuation.false_primary_record, continuation.Snapshot.matches, continuation.same_record,
    runtime.Receipt.validate, intuit.evaluate.Judgement.is_forced,
    matching, preparationRound, currentRound, rowsRun, reachRun, pointRun, programRun, queryRun,
    intuit.evaluate.Judgement.impl.query, intuit.frontier.FrontierQuery.impl.query,
    intuit.query.Query.impl.world, intuit.query.Query.required_cells, intuit.query.Query.impl.model,
    intuit.query.Query.impl.formula, intuit.model.Model.impl.frame, intuit.model.Model.impl.atoms,
    intuit.model.Model.valuation, intuit.frame.Frame.impl.worlds, intuit.frame.Frame.accessibility,
    intuit.formula.Formula.impl.atoms, intuit.formula.Formula.impl.nodes, continuation.canonical_node,
    continuation.query_metadata_matches, continuation.query_access_matches, continuation.query_values_match,
    continuation.query_program_matches, continuation.snapshot_rows_match,
    query, formula, subject, snapshot, Continuation.valuation, continuation.NODES,
    continuation.PREFIXES, Array.to_slice, Array.make, Std.Array.empty, Slice.index_usize, Array.index_usize,
    replica_slice, sliced, admission, intuitif.select.Catalog.search,
    preparedOf, currentSearch, replicaCatalog, replicaProbes, continuation.PROFILES,
    bind_tc_ok, lift]

private theorem selected_reused (settled : continuation.Settled) (before : Slice Bool)
    (capacity : 3 ≤ before.val.length) :
    ∃ pending after,
      applicable_prepared_step (preparedOf settled currentRound.checker currentRound.search_work) before =
        ok (.Selected pending, after) ∧
      pending.settled = settled ∧ pending.snapshot = snapshot ⟨some false, none⟩ ∧
      pending.current_query = query ⟨some false, none⟩ ∧
      pending.usage = ⟨4#usize, 64#usize, none, some 1#usize⟩ ∧ pending.transport = ⟨7#usize, 7#usize⟩ ∧
      pending.selection.catalog = replicaCatalog ∧ pending.selection.index = 0#usize ∧
      pending.selection.witness.values = replicaProfile ∧ pending.selection.witness.subject = replicaCatalog.subject ∧
      pending.selection.usage = ⟨1#usize, 9#usize⟩ ∧ Intuit.Preserves before after 0 3 := by
  obtain ⟨selected, after, actual, catalog, index, profile, bound, usage, frame⟩ := selected_search before capacity
  have wrapped : applicable_prepared_step (preparedOf settled currentRound.checker currentRound.search_work) before =
      ok (.Selected ⟨settled, snapshot ⟨some false, none⟩, query ⟨some false, none⟩,
        ⟨4#usize, 64#usize, none, some 1#usize⟩, ⟨7#usize, 7#usize⟩, selected⟩, after) := by
    unfold applicable_prepared_step continuation.ApplicablePrepared.step
    simp only [preparedOf]
    rw [show intuitif.select.Search.step _ before = _ from actual]
    rfl
  exact ⟨_, after, wrapped, rfl, rfl, rfl, rfl, rfl, catalog, index, profile, bound, usage, frame⟩

private theorem observe_reused (availability freshness replica : Bool)
    (first : PrimaryRun availability freshness replica) (negative : (availability && freshness) = false)
    (pending : continuation.ApplicablePending) (same : pending.settled = settledOf first)
    (before : Slice Bool) (capacity : 1 ≤ before.val.length) :
    applicable_pending_observe pending before =
      ok (.Observed (value availability freshness replica ⟨some false, some replica⟩) ⟨.Replica, replica⟩
        ⟨first.history, ⟨.Primary, false⟩, pending.snapshot, pending.current_query,
          pending.usage, pending.transport, pending.selection, ⟨some false, some replica⟩⟩,
        before.setAtNat 0 replica) := by
  unfold applicable_pending_observe continuation.ApplicablePending.observe
  rw [same]
  simp only [settledOf, negative, value]
  rw [show runtime.Owner.observe (owner availability freshness replica ⟨some false, none⟩) .Replica before = _
    from Runtime.replica _ _ capacity]
  simp only [bind_tc_ok, runtime.Owner.impl.state, continuation.Continuation.new, owner, uncurry]

private theorem output_refusal (pending : continuation.ApplicablePending) (before : Slice Bool)
    (short : before.val.length < 1) :
    applicable_pending_observe pending before =
      ok (.Refused pending (.Storage 1#usize (Slice.len before)), before) := by
  unfold applicable_pending_observe continuation.ApplicablePending.observe
  rw [show runtime.Owner.observe pending.settled.retained.owner .Replica before =
    ok (.Refused pending.settled.retained.owner (.Storage 1#usize (Slice.len before)), before)
    from Runtime.refusal _ _ _ short]
  simp only [bind_tc_ok, continuation.Continuation.new]
  cases pending with
  | mk settled snapshot current usage transport selection =>
    cases settled with
    | mk continuation receipt history =>
      cases continuation
      rfl

/-- Each phase records an equation to the extracted consuming operation. -/
structure ReusedRun (availability freshness replica : Bool) where
  first : PrimaryRun availability freshness replica
  settled : continuation.Settled
  afterClosure : Slice Bool
  prepared : continuation.ApplicablePrepared
  pending : continuation.ApplicablePending
  afterScratch : Slice Bool
  history : continuation.ApplicableHistory
  afterOutput : Slice Bool
  settled_exact : settled = settledOf first
  settled_run : pending_observe_settled first.checked.pending output =
    ok (.Observed settled, first.observedOutput)
  origin_contact : Continuation.EvaluationContact first.checked.pending.snapshot first.checked.preparedClosure
    scratch first.checked.preparedScratch round.evaluation first.checked.pending.judgement
  origin_work : settled.history.judgement.work = 7#usize
  origin_usage : settled.history.usage = ⟨4#usize, 64#usize, some 64#usize, some 2#usize⟩
  snapshot_run : settled_snapshot settled = ok (snapshot ⟨some false, none⟩)
  prepared_exact : prepared = preparedOf settled currentRound.checker currentRound.search_work
  prepare_run : settled_prepare_applicable settled (snapshot ⟨some false, none⟩) closure currentRound 7#usize =
    ok (.Ready prepared, afterClosure)
  construction : Applicability.ConstructionContact (snapshot ⟨some false, none⟩) closure afterClosure limits
    (subject ⟨some false, none⟩)
  applicable : Applicability.Applicable settled.history.judgement prepared.current_query
  closure_values : afterClosure.val = [true]
  probe_run : applicable_prepared_step prepared first.checked.selectedScratch = ok (.Selected pending, afterScratch)
  pending_owner : pending.settled = settled
  pending_snapshot : pending.snapshot = snapshot ⟨some false, none⟩
  pending_query : pending.current_query = query ⟨some false, none⟩
  pending_usage : pending.usage = ⟨4#usize, 64#usize, none, some 1#usize⟩
  pending_transport : pending.transport = ⟨7#usize, 7#usize⟩
  current_catalog : pending.selection.catalog = replicaCatalog
  current_index : pending.selection.index = 0#usize
  current_profile : pending.selection.witness.values.val = [false, true]
  current_subject : pending.selection.witness.subject.query = pending.current_query
  current_charge : pending.selection.usage = ⟨1#usize, 9#usize⟩
  scratch_frame : Intuit.Preserves first.checked.selectedScratch afterScratch 0 3
  observe_run : applicable_pending_observe pending first.observedOutput =
    ok (.Observed (value availability freshness replica ⟨some false, some replica⟩) ⟨.Replica, replica⟩
      history, afterOutput)
  output_values : afterOutput.val = [replica, freshness, true]
  receipt_valid : runtime_validate ⟨.Replica, replica⟩ ⟨some false, some replica⟩ = ok true
  history_origin : history.origin = settled.history
  history_current : history.current_query = pending.current_query
  history_selection : history.selection = pending.selection
  history_usage : history.usage = pending.usage
  history_transport : history.transport = pending.transport
  history_after : history.after = ⟨some false, some replica⟩

/-- False Primary reuses only its classification; the current Replica check and read are actual. -/
theorem reused_run (availability freshness replica : Bool) (negative : (availability && freshness) = false) :
    Nonempty (ReusedRun availability freshness replica) := by
  obtain ⟨first⟩ := primary_run availability freshness replica
  obtain ⟨afterClosure, constructed⟩ := construction_canonical ⟨some false, none⟩
  have capacity : 3 ≤ first.checked.selectedScratch.val.length := by rw [first.checked.frame.1]; decide
  obtain ⟨pending, afterScratch, selected, retained, snapshotSame, currentQuery,
    usage, transport, catalog, index, profile, currentSubject, charge, frame⟩ :=
    selected_reused (settledOf first) first.checked.selectedScratch capacity
  have outputSpace : 1 ≤ first.observedOutput.val.length := by rw [first.output_values]; change 1 ≤ 3; decide
  have observed := observe_reused availability freshness replica first negative pending retained
    first.observedOutput outputSpace
  have contact := checked_contact availability freshness replica _ scratch first.checked
  have applicable : Applicability.Applicable (settledOf first).history.judgement
      (preparedOf (settledOf first) currentRound.checker currentRound.search_work).current_query := by
    change Applicability.Applicable first.history.judgement (query ⟨some false, none⟩)
    rw [first.history_judgement]
    apply Applicability.applicable_of_equal _ _ _ _ _ _ _ contact
    rw [← first.history_judgement, origin_query]
    rfl
  refine ⟨⟨first, settledOf first, afterClosure, _, pending, afterScratch, _, _, rfl,
    settlement_run _ _ _ first, contact, origin_work _ _ _ first, origin_usage _ _ _ first,
    ?_, rfl, prepare_reused _ _ _ first negative currentRound.checker currentRound.search_work afterClosure constructed,
    constructed, applicable, construction_written _ _ constructed, selected, retained,
    snapshotSame, currentQuery, usage, transport, catalog, index, ?_, ?_, charge, frame,
    observed, ?_, (Runtime.validate_exact _ _).mpr rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · unfold settled_snapshot continuation.Settled.snapshot continuation.Continuation.snapshot
    simp only [settledOf, value, owner, negative, runtime.Owner.impl.state, bind_tc_ok]
    rw [show runtime.State.valuation (⟨some false, none⟩ : runtime.State) =
      ok (Continuation.valuation ⟨some false, none⟩) from Continuation.valuation_exact _]
    rfl
  · exact congrArg Subtype.val profile
  · rw [currentSubject, currentQuery]
    rfl
  · simp only [Slice.setAtNat]
    rw [first.output_values]
    rfl

/-- The actual true Replica is read from the live owner while origin classification stays negative. -/
theorem false_primary_true_replica :
    ∃ trace : ReusedRun false true true,
      trace.settled.history.judgement.truth = .NegationForced ∧
      trace.pending.current_query.model.values.val = [false, false] ∧
      (Selection.entry trace.pending.selection.catalog trace.pending.selection.index.val).offset = 2#usize ∧
      trace.history.origin.judgement.work = 7#usize ∧ trace.history.usage.evaluation_work = none ∧
      trace.history.after.replica = some true ∧ trace.afterOutput.val = [true, true, true] := by
  obtain ⟨trace⟩ := reused_run false true true rfl
  refine ⟨trace, ?_, ?_, ?_, ?_, ?_, ?_, trace.output_values⟩
  · rw [trace.settled_exact]
    change trace.first.history.judgement.truth = .NegationForced
    rw [trace.first.history_judgement, trace.first.checked.judgement_same]
    exact trace.first.checked.finite_negative
  · rw [trace.pending_query]
    rfl
  · rw [trace.current_catalog, trace.current_index]
    rfl
  · rw [trace.history_origin]
    exact trace.origin_work
  · rw [trace.history_usage, trace.pending_usage]
  · rw [trace.history_after]

/-- Fresh endpoint evaluation remains a paid call and local NoOffers keeps an open row. -/
theorem both_false_local_stop :
    ∃ trace : ReusedRun false true false,
      ∃ judgement afterClosure afterScratch,
        continuation_prepare (value false true false trace.history.after) (snapshot trace.history.after)
          closure trace.afterScratch round =
          ok (.NoOffers (value false true false ⟨some false, some false⟩) judgement
            ⟨4#usize, 64#usize, some 64#usize, none⟩, afterClosure, afterScratch) ∧
        judgement.truth = .NegationForced ∧ judgement.query.model.values.val = [false, false] ∧
        Continuation.offeredProbes trace.history.after = [] ∧
        (snapshot trace.history.after).prefixes.val = [⟨0#usize, false⟩] := by
  obtain ⟨trace⟩ := reused_run false true false rfl
  have capacity : 3 ≤ trace.afterScratch.val.length := by
    rw [trace.scratch_frame.1, trace.first.checked.frame.1]
    decide
  obtain ⟨judgement, afterClosure, afterScratch, actual, truth, query, _⟩ :=
    endpoint_prepare false true false trace.afterScratch capacity
  refine ⟨trace, judgement, afterClosure, afterScratch, ?_, truth, ?_, ?_, ?_⟩
  · simpa only [trace.history_after, Bool.false_eq_true, ite_false] using actual
  · rw [query]
    rfl
  · rw [trace.history_after]
    rfl
  · rw [trace.history_after]
    simp [snapshot, continuation.PREFIXES, Array.make]

/-- A positive actual Replica endpoint obtains its own new evaluator answer. -/
theorem true_replica_fresh_endpoint :
    ∃ trace : ReusedRun false true true,
      ∃ judgement afterClosure afterScratch,
        continuation_prepare (value false true true trace.history.after) (snapshot trace.history.after)
          closure trace.afterScratch round =
          ok (.Forced (value false true true ⟨some false, some true⟩) judgement
            ⟨4#usize, 64#usize, some 64#usize, none⟩, afterClosure, afterScratch) ∧
        judgement.truth = .Forced ∧ judgement.query.model.values.val = [false, true] ∧
        trace.history.origin.judgement.query.model.values.val = [false, false] := by
  obtain ⟨trace⟩ := reused_run false true true rfl
  have capacity : 3 ≤ trace.afterScratch.val.length := by
    rw [trace.scratch_frame.1, trace.first.checked.frame.1]
    decide
  obtain ⟨judgement, afterClosure, afterScratch, actual, truth, query, _⟩ :=
    endpoint_prepare false true true trace.afterScratch capacity
  refine ⟨trace, judgement, afterClosure, afterScratch, ?_, truth, ?_, ?_⟩
  · simpa only [trace.history_after, ite_true] using actual
  · rw [query]
    rfl
  · rw [trace.history_origin, trace.settled_exact]
    change trace.first.history.judgement.query.model.values.val = [false, false]
    rw [origin_query]
    rfl

/-- True Primary refuses the opt-in license, then the recovered owner uses ordinary preparation. -/
theorem true_primary_fresh_route (replica : Bool) :
    ∃ first : PrimaryRun true true replica,
      ∃ judgement afterClosure afterScratch,
        pending_observe_settled first.checked.pending output = ok (.Observed (settledOf first), first.observedOutput) ∧
        settled_prepare_applicable (settledOf first) (snapshot ⟨some true, none⟩) closure currentRound 7#usize =
          ok (.Failed (settledOf first) .NotLicensed ⟨0#usize, 64#usize, none, none⟩ ⟨7#usize, 1#usize⟩, closure) ∧
        settled_into_continuation (settledOf first) =
          ok (value true true replica ⟨some true, none⟩, first.history, ⟨.Primary, true⟩) ∧
        continuation_prepare (value true true replica ⟨some true, none⟩) (snapshot ⟨some true, none⟩)
          closure first.checked.selectedScratch round =
          ok (.Forced (value true true replica ⟨some true, none⟩) judgement
            ⟨4#usize, 64#usize, some 64#usize, none⟩, afterClosure, afterScratch) ∧
        judgement.truth = .Forced ∧ first.history.judgement.work = 7#usize := by
  obtain ⟨first, judgement, afterClosure, afterScratch, _, _, actual, truth, _, _⟩ :=
    primary_true_forced true true replica rfl
  have action : first.history.action = .Primary := by rw [primary_history]
  have refused : settled_prepare_applicable (settledOf first) (snapshot ⟨some true, none⟩) closure currentRound 7#usize =
      ok (.Failed (settledOf first) .NotLicensed ⟨0#usize, 64#usize, none, none⟩ ⟨7#usize, 1#usize⟩, closure) := by
    simp [settled_prepare_applicable, continuation.Settled.prepare_applicable,
      continuation.TransportUsage.spend, settledOf, continuation.Continuation.state,
      runtime.Owner.impl.state, value, owner, first.history_snapshot, continuation.initial_record,
      action, continuation.primary_action, continuation.false_primary_record, snapshot, currentRound, preparationRound, limits]
  exact ⟨first, judgement, afterClosure, afterScratch, settlement_run _ _ _ first,
    refused, rfl, actual, truth, origin_work _ _ _ first⟩

private def transportAmount (allowance : Fin 7) : Std.Usize :=
  Usize.ofNatCore allowance.val (by have := allowance.isLt; scalar_tac)

private theorem transport_refusal (first : PrimaryRun false true true) (after : Slice Bool)
    (constructed : Applicability.ConstructionContact (snapshot ⟨some false, none⟩) closure after limits
      (subject ⟨some false, none⟩)) (allowance : Fin 7) :
    settled_prepare_applicable (settledOf first) (snapshot ⟨some false, none⟩) closure currentRound
      (transportAmount allowance) =
      ok (.Failed (settledOf first) .Transport
        ⟨if allowance.val < 2 then 0#usize else 4#usize, 64#usize, none, none⟩
        ⟨transportAmount allowance, transportAmount allowance⟩,
        if allowance.val < 2 then closure else after) := by
  obtain ⟨records, reachability, presentation, program, rowsRun, reachRun, pointRun, programRun, queryRun⟩ := constructed
  have action : first.history.action = .Primary := by rw [primary_history]
  have truth : first.history.judgement.truth = .NegationForced := by
    rw [first.history_judgement, first.checked.judgement_same]
    exact first.checked.finite_negative
  have oldQuery := origin_query false true true first
  have matching : continuation.Snapshot.matches (snapshot ⟨some false, none⟩) ⟨some false, none⟩ = ok true :=
    (Continuation.matches_exact _ _).mpr rfl
  simp only [snapshot, Continuation.valuation, continuation.NODES, continuation.PREFIXES,
    continuation.PROFILES, Array.to_slice, Array.make, Std.Array.empty, Option.getD] at matching rowsRun pointRun programRun
  fin_cases allowance
  all_goals
    simp only [settled_prepare_applicable, continuation.Settled.prepare_applicable]
    simp [transportAmount, settledOf, action, truth, first.history_snapshot, oldQuery,
      continuation.Continuation.state, runtime.Owner.impl.state, value, owner,
      continuation.TransportUsage.spend, continuation.initial_record, continuation.primary_action,
      continuation.false_primary_record, continuation.Snapshot.matches, continuation.same_record,
      runtime.Receipt.validate, intuit.evaluate.Judgement.is_forced,
      matching, currentRound, preparationRound, rowsRun, reachRun, pointRun, programRun, queryRun,
      intuit.evaluate.Judgement.impl.query, intuit.frontier.FrontierQuery.impl.query,
      intuit.query.Query.impl.world, intuit.query.Query.required_cells, intuit.query.Query.impl.model,
      intuit.query.Query.impl.formula, intuit.model.Model.impl.frame, intuit.model.Model.impl.atoms,
      intuit.model.Model.valuation, intuit.frame.Frame.impl.worlds, intuit.frame.Frame.accessibility,
      intuit.formula.Formula.impl.atoms, intuit.formula.Formula.impl.nodes, continuation.canonical_node,
      continuation.query_metadata_matches, continuation.query_access_matches, continuation.query_values_match,
      continuation.query_program_matches, continuation.snapshot_rows_match,
      query, formula, subject, snapshot, Continuation.valuation, continuation.NODES,
      continuation.PREFIXES, Array.to_slice, Array.make, Std.Array.empty, Slice.index_usize, Array.index_usize,
      bind_tc_ok, lift]
  all_goals scalar_tac

/-- Every incomplete bounded transport allowance returns its actual reached stage and writeback. -/
theorem insufficient_transport (allowance : Fin 7) :
    ∃ trace : ReusedRun false true true,
      settled_prepare_applicable trace.settled (snapshot ⟨some false, none⟩) closure currentRound
        (transportAmount allowance) =
        ok (.Failed trace.settled .Transport
          ⟨if allowance.val < 2 then 0#usize else 4#usize, 64#usize, none, none⟩
          ⟨transportAmount allowance, transportAmount allowance⟩,
          if allowance.val < 2 then closure else trace.afterClosure) ∧
      trace.afterClosure.val = [true] ∧ trace.settled.history.judgement.work = 7#usize := by
  obtain ⟨trace⟩ := reused_run false true true rfl
  refine ⟨trace, ?_, trace.closure_values, trace.origin_work⟩
  rw [trace.settled_exact]
  exact transport_refusal trace.first trace.afterClosure trace.construction allowance

/-- Full-record stale refusal precedes current construction despite equal evaluator values. -/
theorem stale_complete_snapshot :
    ∃ trace : ReusedRun false true true,
      (snapshot ⟨none, none⟩).values = (snapshot ⟨some false, none⟩).values ∧
      (snapshot ⟨none, none⟩).state ≠ (snapshot ⟨some false, none⟩).state ∧
      settled_prepare_applicable trace.settled (snapshot ⟨none, none⟩) closure currentRound 7#usize =
        ok (.Failed trace.settled (.Preparation .StaleSnapshot)
          ⟨0#usize, 64#usize, none, none⟩ ⟨7#usize, 2#usize⟩, closure) ∧
      trace.settled.history.judgement.work = 7#usize := by
  obtain ⟨trace⟩ := reused_run false true true rfl
  have action : trace.first.history.action = .Primary := by rw [primary_history]
  have truth : trace.first.history.judgement.truth = .NegationForced := by
    rw [trace.first.history_judgement, trace.first.checked.judgement_same]
    exact trace.first.checked.finite_negative
  have different : (snapshot ⟨none, none⟩).state ≠ (⟨some false, none⟩ : runtime.State) := by
    intro same
    have primary := congrArg runtime.State.primary same
    change (none : Option Bool) = some false at primary
    cases primary
  have stale := Continuation.matches_false (snapshot ⟨none, none⟩) ⟨some false, none⟩ different
  refine ⟨trace, rfl, different, ?_, trace.origin_work⟩
  rw [trace.settled_exact]
  simp [settled_prepare_applicable, continuation.Settled.prepare_applicable,
    continuation.TransportUsage.spend, settledOf, continuation.Continuation.state,
    runtime.Owner.impl.state, value, owner, trace.first.history_snapshot, continuation.initial_record,
    action, continuation.primary_action, continuation.false_primary_record,
    continuation.Snapshot.matches, continuation.same_record,
    runtime.Receipt.validate, intuit.evaluate.Judgement.is_forced, truth, stale, currentRound, preparationRound, snapshot, limits]

/-- Search allowance refuses before a checker contact and returns scratch for the explicit paid retry. -/
theorem selection_budget_refusal_then_retry :
    ∃ trace : ReusedRun false true true,
      settled_prepare_applicable trace.settled (snapshot ⟨some false, none⟩) closure
        (preparationRound currentRound.checker 8#usize) 7#usize =
        ok (.Ready (preparedOf trace.settled currentRound.checker 8#usize), trace.afterClosure) ∧
      applicable_prepared_step (preparedOf trace.settled currentRound.checker 8#usize)
        trace.first.checked.selectedScratch =
        ok (.Failed trace.settled (query ⟨some false, none⟩)
          ⟨4#usize, 64#usize, none, some 1#usize⟩ ⟨7#usize, 7#usize⟩
          (.Refused 0#usize (.Budget .Work) ⟨0#usize, 0#usize⟩), trace.first.checked.selectedScratch) ∧
      applicable_prepared_step trace.prepared trace.first.checked.selectedScratch =
        ok (.Selected trace.pending, trace.afterScratch) ∧ trace.pending.selection.usage = ⟨1#usize, 9#usize⟩ := by
  obtain ⟨trace⟩ := reused_run false true true rfl
  refine ⟨trace, ?_, ?_, trace.probe_run, trace.current_charge⟩
  · rw [trace.settled_exact]
    exact prepare_reused _ _ _ trace.first rfl currentRound.checker 8#usize trace.afterClosure trace.construction
  · unfold applicable_prepared_step continuation.ApplicablePrepared.step
    simp only [preparedOf]
    rw [show intuitif.select.Search.step _ trace.first.checked.selectedScratch = _
      from search_budget_refusal trace.first.checked.selectedScratch]
    rfl

/-- An actual checker writes the first cell, refuses, and its returned dirty scratch supports retry. -/
theorem dirty_checker_refusal_then_retry :
    ∃ trace : ReusedRun false true true,
      ∃ pending after,
        settled_prepare_applicable trace.settled (snapshot ⟨some false, none⟩) closure
          (preparationRound { limits with work := 4#usize } 5#usize) 7#usize =
          ok (.Ready (preparedOf trace.settled { limits with work := 4#usize } 5#usize), trace.afterClosure) ∧
        applicable_prepared_step (preparedOf trace.settled { limits with work := 4#usize } 5#usize) scratch =
          ok (.Failed trace.settled (query ⟨some false, none⟩)
            ⟨4#usize, 64#usize, none, some 1#usize⟩ ⟨7#usize, 7#usize⟩
            (.Checker 0#usize (.Refused (.Budget .Work)) ⟨1#usize, 5#usize⟩), dirtyScratch) ∧
        dirtyScratch.val = [false, true, true, true] ∧ dirtyScratch ≠ scratch ∧
        settled_prepare_applicable trace.settled (snapshot ⟨some false, none⟩) closure currentRound 7#usize =
          ok (.Ready trace.prepared, trace.afterClosure) ∧
        applicable_prepared_step trace.prepared dirtyScratch = ok (.Selected pending, after) ∧
        pending.settled = trace.settled ∧ pending.selection.witness.values.val = [false, true] ∧
        pending.selection.usage = ⟨1#usize, 9#usize⟩ ∧
        Intuit.Preserves dirtyScratch after 0 3 ∧ trace.settled.history.judgement.work = 7#usize := by
  obtain ⟨trace⟩ := reused_run false true true rfl
  obtain ⟨pending, after, selected, retained, _, _, _, _, _, _, profile, _, charged, frame⟩ :=
    selected_reused trace.settled dirtyScratch (by decide)
  refine ⟨trace, pending, after, ?_, ?_, rfl, ?_, trace.prepare_run, ?_, retained,
    congrArg Subtype.val profile, charged, frame, trace.origin_work⟩
  · rw [trace.settled_exact]
    exact prepare_reused _ _ _ trace.first rfl { limits with work := 4#usize } 5#usize
      trace.afterClosure trace.construction
  · unfold applicable_prepared_step continuation.ApplicablePrepared.step
    simp only [preparedOf]
    rw [show intuitif.select.Search.step _ scratch = _ from dirty_search_refused]
    rfl
  · intro same
    have head := congrArg (fun values : Slice Bool => values.val.getD 0 false) same
    cases head
  · simpa only [trace.prepared_exact] using selected

private def emptyOutput : Slice Bool := ⟨[], by simp⟩

/-- Output refusal retains the entire paid pending phase; retry observes that returned phase. -/
theorem output_refusal_retry_and_recovery :
    ∃ trace : ReusedRun false true true,
      applicable_pending_observe trace.pending emptyOutput =
        ok (.Refused trace.pending (.Storage 1#usize 0#usize), emptyOutput) ∧
      applicable_pending_observe trace.pending trace.first.observedOutput =
        ok (.Observed (value false true true ⟨some false, some true⟩) ⟨.Replica, true⟩
          trace.history, trace.afterOutput) ∧
      applicable_prepared_into_settled trace.prepared =
        ok (trace.settled, ⟨4#usize, 64#usize, none, some 1#usize⟩,
          ⟨7#usize, 7#usize⟩, ⟨0#usize, 0#usize⟩) ∧
      applicable_pending_into_settled trace.pending =
        ok (trace.settled, ⟨4#usize, 64#usize, none, some 1#usize⟩,
          ⟨7#usize, 7#usize⟩, trace.pending.selection) ∧
      settled_into_continuation trace.settled =
        ok (value false true true ⟨some false, none⟩, trace.first.history, ⟨.Primary, false⟩) ∧
      trace.pending.selection.usage = ⟨1#usize, 9#usize⟩ ∧
      trace.settled.history.selection.usage = ⟨1#usize, 9#usize⟩ := by
  obtain ⟨trace⟩ := reused_run false true true rfl
  refine ⟨trace, output_refusal trace.pending emptyOutput (by decide), trace.observe_run, ?_, ?_, ?_,
    trace.current_charge, ?_⟩
  · rw [trace.prepared_exact]
    rfl
  · simp only [applicable_pending_into_settled, continuation.ApplicablePending.into_settled,
      trace.pending_owner, trace.pending_usage, trace.pending_transport]
  · rw [trace.settled_exact]
    rfl
  · rw [trace.settled_exact]
    change trace.first.history.selection.usage = ⟨1#usize, 9#usize⟩
    rw [trace.first.history_selection]
    exact trace.first.checked.charged

end Minerva.Verification.Intuitif.NativeApplicabilityExamples

/-- info: 'Minerva.Verification.Intuitif.NativeApplicabilityExamples.ReusedRun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.NativeApplicabilityExamples.ReusedRun

/-- info: 'Minerva.Verification.Intuitif.NativeApplicabilityExamples.reused_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.NativeApplicabilityExamples.reused_run

/-- info: 'Minerva.Verification.Intuitif.NativeApplicabilityExamples.false_primary_true_replica' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.NativeApplicabilityExamples.false_primary_true_replica

/-- info: 'Minerva.Verification.Intuitif.NativeApplicabilityExamples.both_false_local_stop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.NativeApplicabilityExamples.both_false_local_stop

/-- info: 'Minerva.Verification.Intuitif.NativeApplicabilityExamples.true_replica_fresh_endpoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.NativeApplicabilityExamples.true_replica_fresh_endpoint

/-- info: 'Minerva.Verification.Intuitif.NativeApplicabilityExamples.true_primary_fresh_route' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.NativeApplicabilityExamples.true_primary_fresh_route

/-- info: 'Minerva.Verification.Intuitif.NativeApplicabilityExamples.insufficient_transport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.NativeApplicabilityExamples.insufficient_transport

/-- info: 'Minerva.Verification.Intuitif.NativeApplicabilityExamples.stale_complete_snapshot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.NativeApplicabilityExamples.stale_complete_snapshot

/-- info: 'Minerva.Verification.Intuitif.NativeApplicabilityExamples.selection_budget_refusal_then_retry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.NativeApplicabilityExamples.selection_budget_refusal_then_retry

/-- info: 'Minerva.Verification.Intuitif.NativeApplicabilityExamples.dirty_checker_refusal_then_retry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.NativeApplicabilityExamples.dirty_checker_refusal_then_retry

/-- info: 'Minerva.Verification.Intuitif.NativeApplicabilityExamples.output_refusal_retry_and_recovery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.NativeApplicabilityExamples.output_refusal_retry_and_recovery
