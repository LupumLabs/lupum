import Minerva.Verification.Intuitif.Runtime
import Minerva.Verification.Intuitif.Selection
import Intuit.Evaluation

/-!
Concrete generated calls from `intuitif/examples/refusal_retry.rs` and its shared
runtime. Mutable slice return functions reconstruct the same backing slice.
These traces do not claim correspondence for the handwritten example driver.
-/

namespace Minerva.Verification.Intuitif.RetryExamples

open Aeneas Aeneas.Std Result ControlFlow WP intuitif_capture

set_option maxRecDepth 2048
set_option maxHeartbeats 1200000

def limits : intuit.error.Limits := ⟨1#usize, 2#usize, 3#usize, 4#usize, 64#usize⟩

def formula : intuit.formula.Formula :=
  ⟨2#usize, ⟨[.Atom 0#usize, .Atom 1#usize, .Or 0#usize 1#usize], by scalar_tac⟩⟩

def rows : intuit.rows.Rows :=
  ⟨⟨[⟨0#usize, false⟩], by scalar_tac⟩, ⟨[], by simp⟩⟩

def point : intuit.presentation.Presentation :=
  ⟨⟨rows, ⟨1#usize, ⟨[true], by scalar_tac⟩⟩⟩,
    2#usize, ⟨[false, false], by scalar_tac⟩⟩

def subject : intuit.frontier.FrontierQuery :=
  ⟨point, ⟨Intuit.Presentation.rawModel point, formula, 0#usize, 3#usize⟩⟩

def probes : Slice intuitif.catalog.Probe :=
  ⟨[⟨0#usize, 0#usize⟩, ⟨0#usize, 2#usize⟩], by scalar_tac⟩

def profiles : Slice Bool := ⟨[true, false, false, true], by scalar_tac⟩

def primaryProfile : Slice Bool := ⟨[true, false], by scalar_tac⟩

def catalog : intuitif.catalog.Catalog := ⟨subject, probes, profiles⟩

def scratch : Slice Bool := ⟨[false, true, false, true], by scalar_tac⟩

def dirty : Slice Bool := scratch.setAtNat 0 true

def concreteOwner (availability freshness replica : Bool) : runtime.Owner :=
  ⟨Array.make 2#usize [availability, freshness], replica, ⟨none, none⟩⟩

def output : Slice Bool := ⟨[false, false, true], by scalar_tac⟩

theorem owner_constructed (availability freshness replica : Bool) :
    runtime_new (Array.make 2#usize [availability, freshness]) replica =
      ok (concreteOwner availability freshness replica) := rfl

theorem primary_refusal_same_buffer_retry (availability freshness replica : Bool) :
    ∃ (short : Slice Bool) (returnShort : Slice Bool → Slice Bool)
        (refusedOwner : runtime.Owner) (refusedOutput wide : Slice Bool)
        (returnWide : Slice Bool → Slice Bool) (returned : runtime.Owner)
        (receipt : runtime.Receipt) (updated : Slice Bool),
      core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice Bool)
        output ⟨1#usize⟩ = ok (short, returnShort) ∧
      runtime_observe (concreteOwner availability freshness replica) .Primary short =
        ok (.Refused refusedOwner (.Storage 2#usize 1#usize), refusedOutput) ∧
      refusedOwner = concreteOwner availability freshness replica ∧ refusedOutput = short ∧
      returnShort refusedOutput = output ∧
      core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice Bool)
        (returnShort refusedOutput) ⟨2#usize⟩ = ok (wide, returnWide) ∧
      runtime_observe refusedOwner .Primary wide = ok (.Observed returned receipt, updated) ∧
      (returnWide updated).val = [availability, freshness, true] ∧
      returned.primary = refusedOwner.primary ∧ returned.replica = refusedOwner.replica ∧
      runtime_state returned = ok ⟨some (availability && freshness), none⟩ ∧
      runtime_validate receipt returned.state = ok true ∧
      runtime_valuation returned.state = ok (Array.make 2#usize [availability && freshness, false]) := by
  obtain ⟨⟨short, returnShort⟩, borrowed, content, length, returnedShort⟩ := spec_imp_exists
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec
      ⟨1#usize⟩ output (by decide))
  have shortLength : short.val.length = 1 := by simpa using length
  have ownerRefused := Runtime.refusal (concreteOwner availability freshness replica) .Primary short
    (by simp [Runtime.required, shortLength])
  have available : Slice.len short = 1#usize := by scalar_tac
  rw [available] at ownerRefused
  have restored : returnShort short = output := by
    apply Subtype.ext
    rw [returnedShort, content]
    rfl
  obtain ⟨⟨wide, returnWide⟩, widened, wideContent, wideLength, returnedWide⟩ := spec_imp_exists
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec
      ⟨2#usize⟩ output (by decide))
  have capacity : 2 ≤ wide.val.length := by simpa using wideLength.ge
  refine ⟨short, returnShort, _, short, wide, returnWide, _, _, _,
    borrowed, ownerRefused, rfl, rfl, restored, ?_, Runtime.primary _ wide capacity, ?_,
    rfl, rfl, ?_, ?_, ?_⟩
  · simpa only [restored, Slice.index_mut_SliceIndexRangeToUsizeSliceInst] using widened
  · rw [returnedWide]
    simp only [Slice.setAtNat]
    rw [wideContent]
    rfl
  · rfl
  · exact (Runtime.validate_exact _ _).mpr rfl
  · rfl

theorem formula_valid : Intuit.Formula.Valid formula.atoms.val formula.nodes := by
  intro index
  fin_cases index <;> simp [formula, Intuit.Formula.NodeValid]

theorem rows_valid : Intuit.Rows.Valid rows := by
  refine ⟨?_, rfl, ?_⟩
  · intro index inside
    have zero : index = 0 := by change index < 1 at inside; omega
    subst index
    unfold Intuit.Rows.PrefixAt
    decide
  · intro index inside
    change index < 0 at inside
    omega

theorem point_valid : Intuit.Presentation.Valid point := by
  refine ⟨rows_valid, ⟨rfl, rfl, rfl, rfl, ?_⟩, ?_⟩
  · intro source target
    fin_cases source
    fin_cases target
    decide
  · refine ⟨⟨rfl, ?_⟩, rfl, ?_⟩
    · intro source inside
      have zero : source = 0 := by change source < 1 at inside; omega
      subst source
      refine ⟨rfl, ?_⟩
      intro middle middleInside target targetInside
      have middleZero : middle = 0 := by change middle < 1 at middleInside; omega
      have targetZero : target = 0 := by change target < 1 at targetInside; omega
      subst middle
      subst target
      unfold Intuit.Frame.TransitiveAt
      decide
    · intro source inside target targetInside atom atomInside
      have sourceZero : source = 0 := by change source < 1 at inside; omega
      have targetZero : target = 0 := by change target < 1 at targetInside; omega
      subst source
      subst target
      exact fun _ present => present

theorem subject_constructed :
    intuit.frontier.Presentation.frontier_query point formula 0#usize = ok (.Ok subject) := by
  have query : intuit.query.Model.query (Intuit.Presentation.rawModel point) formula 0#usize =
      ok (.Ok subject.query) := by
    apply (Intuit.Query.new_eq_ok_iff _ _ _ _).mpr
    exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, by decide,
      by change 3 ≤ core.num.Usize.MAX.val; scalar_tac⟩
  rw [intuit.frontier.Presentation.frontier_query, intuit.presentation.Presentation.model]
  simp only [intuit.reachability.Reachability.impl.frame, bind_tc_ok]
  rw [query]
  rfl

theorem subject_valid : Intuit.Frontier.Query.Valid subject :=
  (Intuit.Frontier.Query.valid_of_construction point point_valid formula formula_valid
    (by decide) 0#usize subject subject_constructed).2.2

theorem catalog_valid : Admission.Valid catalog := by
  intro index
  fin_cases index <;> unfold Admission.HeaderValid <;> decide

theorem catalog_constructed :
    intuitif_capture.catalog subject probes profiles ⟨2#usize, 2#usize⟩ = ok (.Ok catalog) := by
  obtain ⟨result, actual, checked⟩ := Admission.run subject probes profiles ⟨2#usize, 2#usize⟩
  cases result with
  | Err failure =>
    exact False.elim (checked ⟨by decide, by decide, catalog_valid⟩)
  | Ok result =>
    cases checked.1
    exact actual

theorem add_eq (left right value : Std.Usize) (content : left.val + right.val = value.val) :
    left + right = ok value := by
  obtain ⟨returned, actual, exactValue⟩ := spec_imp_exists
    (Usize.add_spec (x := left) (y := right) (by scalar_tac))
  have same : returned = value := by scalar_tac
  simpa only [same] using actual

theorem sub_eq (left right value : Std.Usize) (bounded : right.val ≤ left.val)
    (content : left.val - right.val = value.val) : left - right = ok value := by
  obtain ⟨returned, actual, exactValue⟩ := spec_imp_exists
    (Usize.sub_spec (x := left) (y := right) (by scalar_tac))
  have same : returned = value := by scalar_tac
  simpa only [same] using actual

theorem first_profile :
    Intuit.Frontier.CheckedProfile.At subject 0#usize primaryProfile := by
  refine ⟨rfl, ?_, ?_⟩
  · intro atom inside
    have positions : atom = 0 ∨ atom = 1 := by change atom < 2 at inside; omega
    rcases positions with rfl | rfl <;> unfold Intuit.Frontier.Scan.AtomAt <;> decide
  · intro impossible
    have pending : Intuit.Frontier.CheckedProfile.pending subject 0#usize = true := rfl
    rw [pending] at impossible
    cases impossible

theorem profile_four :
    intuit.frontier.FrontierQuery.profile subject 0#usize primaryProfile ⟨4#usize⟩ =
      ok (.Ok (some ⟨2#usize⟩)) := by
  obtain ⟨result, actual, checked⟩ := Intuit.Frontier.CheckedProfile.run subject subject_valid
    0#usize (by decide) primaryProfile (by decide) ⟨4#usize⟩
  cases result with
  | Err failure => exact False.elim (checked.2 ⟨first_profile, by decide⟩)
  | Ok found =>
    cases found with
    | none => exact False.elim (checked first_profile)
    | some remaining =>
      have same : remaining = ⟨2#usize⟩ := by
        cases remaining
        congr 1
        have cost := checked.2
        change _ + 2 = 4 at cost
        scalar_tac
      simpa only [same] using actual

theorem primary_input : Intuit.Frontier.Classical.Input formula primaryProfile :=
  ⟨formula_valid, by decide, by decide⟩

theorem first_atom_row :
    intuit.evaluate.row (Intuit.Frontier.Classical.point formula primaryProfile) (.Atom 0#usize)
      0#usize scratch ⟨1#usize⟩ = ok (.Ok ⟨0#usize⟩, dirty) := by
  let model := Intuit.Frontier.Classical.point formula primaryProfile
  let valid := Intuit.Frontier.Classical.model_valid formula primaryProfile primary_input
  let prior : Fin (0#usize).val → Fin model.frame.worlds.val → Bool := fun index => Fin.elim0 index
  obtain ⟨step, executed, checked⟩ := Intuit.Row.cell model valid (.Atom 0#usize) 0#usize 0#usize
    (by change (0#usize).val < formula.atoms.val; decide) prior scratch ⟨1#usize⟩
    (by decide) (by decide) (by intro index; exact Fin.elim0 index)
  have first : intuit.evaluate.row_loop.body model.frame.worlds model.frame.access model.atoms model.values
      0#usize (.Atom 0#usize) scratch ⟨1#usize⟩ 0#usize =
        ok (.cont (.Atom 0#usize, dirty, ⟨0#usize⟩, 1#usize)) := by
    cases step with
    | done pair =>
      rcases pair with ⟨answer, updated⟩
      cases answer with
      | Ok remaining => exact False.elim checked
      | Err failure =>
        have impossible := checked.2.1
        change 1 < 1 at impossible
        omega
    | cont state =>
      rcases state with ⟨node, updated, remaining, world⟩
      obtain ⟨sameNode, nextWorld, charged, sameOutput⟩ := checked
      have worldSame : world = 1#usize := by scalar_tac
      have budgetSame : remaining = ⟨0#usize⟩ := by
        cases remaining
        congr 1
        change _ + 1 = 1 at charged
        scalar_tac
      have outputSame : updated = dirty := sameOutput
      simpa only [sameNode, worldSame, budgetSame, outputSame] using executed
  dsimp only [model, Intuit.Frontier.Classical.point] at first
  rw [intuit.evaluate.row, intuit.evaluate.row_loop, loop.eq_1]
  simp only [first]
  change intuit.evaluate.row_loop model.frame.worlds model.frame.access model.atoms model.values
    (.Atom 0#usize) 0#usize dirty ⟨0#usize⟩ 1#usize = _
  rw [intuit.evaluate.row_loop, loop.eq_1]
  simp only [intuit.evaluate.row_loop.body,
    show ¬ (1#usize : Std.Usize) < model.frame.worlds from by decide, ite_false]

theorem partial_table_refusal :
    intuit.evaluate.table (Intuit.Frontier.Classical.point formula primaryProfile) formula scratch
      ⟨2#usize⟩ = ok (.Err (.Budget .Work), dirty) := by
  let model := Intuit.Frontier.Classical.point formula primaryProfile
  have first : intuit.evaluate.table_loop.body model.frame.worlds model.frame.access model.atoms model.values
      formula.nodes scratch ⟨2#usize⟩ 0#usize = ok (.cont (dirty, ⟨0#usize⟩, 1#usize)) := by
    rw [intuit.evaluate.table_loop.body]
    simp only [show (0#usize : Std.Usize) < Slice.len formula.nodes from by decide, ite_true,
      intuit.error.Budget.spend, show (2#usize : Std.Usize) ≠ 0#usize from by decide, ite_false,
      sub_eq 2#usize 1#usize 1#usize (by decide) (by decide), bind_tc_ok,
      core.result.Result.Insts.CoreOpsTry.branch]
    rw [Intuit.slice_index formula.nodes 0#usize .Bottom (by decide)]
    change (do
      let (result, updated) ← intuit.evaluate.row model (.Atom 0#usize) 0#usize scratch ⟨1#usize⟩
      let branch ← core.result.Result.Insts.CoreOpsTry.branch result
      match branch with
      | .Continue remaining => do
        let next ← (0#usize : Std.Usize) + 1#usize
        ok (cont (updated, remaining, next) : ControlFlow (Slice Bool × intuit.error.Budget × Std.Usize)
          (core.result.Result intuit.error.Budget intuit.error.Refusal × Slice Bool))
      | .Break residual => do
        let failed ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          intuit.error.Budget (core.convert.FromSame intuit.error.Refusal) residual
        ok (done (failed, updated))) = _
    rw [first_atom_row]
    simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
      add_eq 0#usize 1#usize 1#usize (by decide)]
  dsimp only [model, Intuit.Frontier.Classical.point] at first
  rw [intuit.evaluate.table, intuit.evaluate.table_loop, loop.eq_1]
  simp only [first]
  change intuit.evaluate.table_loop model.frame.worlds model.frame.access model.atoms model.values
    formula.nodes dirty ⟨0#usize⟩ 1#usize = _
  rw [intuit.evaluate.table_loop, loop.eq_1]
  simp only [intuit.evaluate.table_loop.body,
    show (1#usize : Std.Usize) < Slice.len formula.nodes from by decide, ite_true,
    intuit.error.Budget.spend, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]

theorem partial_classical_refusal :
    intuit.frontier.classical formula primaryProfile scratch { limits with work := 2#usize } =
      ok (.Err (.Budget .Work), dirty) := by
  have evaluation : intuit.evaluate.Query.evaluate (Intuit.Frontier.Classical.query formula primaryProfile)
      scratch { limits with work := 2#usize } = ok (.Err (.Budget .Work), dirty) := by
    rw [intuit.evaluate.Query.evaluate]
    simp only [Intuit.Frontier.Classical.query, Intuit.Frontier.Classical.point, limits,
      intuit.error.bound]
    simp only [show ¬ (1#usize : Std.Usize) > 1#usize from by decide,
      show ¬ Slice.len formula.nodes > 3#usize from by decide,
      show ¬ Slice.len (⟨[true], by scalar_tac⟩ : Slice Bool) > 4#usize from by decide,
      show ¬ Slice.len primaryProfile > 4#usize from by decide,
      show ¬ Slice.len formula.nodes > 4#usize from by decide,
      show ¬ Slice.len scratch < Slice.len formula.nodes from by decide,
      ite_false, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
    rw [partial_table_refusal]
    rfl
  have value : intuit.frontier.classical_value formula primaryProfile scratch
      { limits with work := 2#usize } = ok (.Err (.Budget .Work), dirty) := by
    rw [intuit.frontier.classical_value]
    simp only [Array.to_slice, lift, bind_tc_ok]
    change intuit.frontier.classified_work (Intuit.Frontier.Classical.query formula primaryProfile)
      scratch { limits with work := 2#usize } = _
    rw [intuit.frontier.classified_work, evaluation]
    rfl
  rw [intuit.frontier.classical, value]
  rfl

theorem checker_partial_refusal :
    intuit.frontier.FrontierQuery.check subject 0#usize primaryProfile scratch { limits with work := 4#usize } =
      ok (.Err (.Refused (.Budget .Work)), dirty) := by
  obtain ⟨preflight, actualPreflight, checkedPreflight⟩ :=
    Intuit.Frontier.preflight subject scratch { limits with work := 4#usize }
  have accepted : preflight = .Ok () := checkedPreflight.mpr
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  rw [accepted] at actualPreflight
  rw [intuit.frontier.FrontierQuery.check]
  simp only [show ¬ (0#usize : Std.Usize) ≥ subject.query.model.frame.worlds from by decide,
    ite_false, intuit.error.shape,
    show (Slice.len primaryProfile != subject.query.model.atoms) = false from by decide, Bool.false_eq_true, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
    actualPreflight, profile_four]
  simp only [show subject.query.formula = formula from rfl, partial_classical_refusal]
  rfl

def initialSearch (checkerWork work : Std.Usize) : intuitif.select.Search :=
  ⟨catalog, { limits with work := checkerWork }, work, ⟨0#usize, 0#usize⟩⟩

theorem search_constructed (checkerWork work : Std.Usize) :
    intuitif_capture.search catalog { limits with work := checkerWork } work =
      ok (initialSearch checkerWork work) := rfl

theorem initial_search_state (checkerWork work : Std.Usize) : Selection.State (initialSearch checkerWork work) := by
  refine ⟨catalog_valid, subject_valid, ?_, ?_, ?_⟩
  · simp [Selection.Within, Selection.cost, initialSearch]
  · change 0 ≤ probes.val.length
    decide
  · simp [Selection.Prefix, initialSearch]

theorem checked_add_eq (left right value : Std.Usize) (content : left.val + right.val = value.val) :
    Usize.checked_add left right = some value := by
  have specified := Usize.checked_add_bv_spec left right
  cases actual : Usize.checked_add left right with
  | none =>
    simp only [actual] at specified
    exfalso
    scalar_tac
  | some returned =>
    simp only [actual] at specified
    have same : returned = value := by scalar_tac
    rw [same]

theorem first_profile_slice :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Bool)
      catalog.profiles ⟨0#usize, 2#usize⟩ = ok primaryProfile := by
  obtain ⟨values, actual, content, _⟩ := spec_imp_exists
    (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
      ⟨0#usize, 2#usize⟩ catalog.profiles (by decide) (by decide))
  have same : values = primaryProfile := Subtype.ext content
  simpa only [same, Slice.index_SliceIndexRangeUsizeSliceInst] using actual

theorem first_step (checkerWork reservation : Std.Usize) (before after : Slice Bool)
    (answer : core.result.Result (Option intuit.frontier.FrontierWitness) intuit.error.Error)
    (reserved : checkerWork.val + 1 = reservation.val)
    (checked : intuit.frontier.FrontierQuery.check subject 0#usize primaryProfile before
      { limits with work := checkerWork } = ok (answer, after)) :
    intuitif_capture.step (initialSearch checkerWork reservation) before =
      ok ((match answer with
        | .Err error => .Err (.Checker 0#usize error ⟨1#usize, reservation⟩)
        | .Ok none => .Ok (.Continue
            { initialSearch checkerWork reservation with usage := ⟨1#usize, reservation⟩ })
        | .Ok (some witness) => .Ok (.Selected ⟨catalog, 0#usize, witness, ⟨1#usize, reservation⟩⟩)), after) := by
  rw [intuitif_capture.step, intuitif.select.Search.step]
  simp only [initialSearch,
    show Slice.len catalog.probes = 2#usize from by apply UScalar.eq_of_val_eq; rfl,
    show (0#usize : Std.Usize) ≠ 2#usize from by decide, ite_false,
    checked_add_eq checkerWork 1#usize reservation (by simpa using reserved), lift, bind_tc_ok,
    sub_eq reservation 0#usize reservation (by scalar_tac) (by scalar_tac),
    show ¬reservation > reservation from by scalar_tac,
    add_eq 0#usize 1#usize 1#usize (by decide),
    add_eq 0#usize reservation reservation (by scalar_tac)]
  rw [Intuit.slice_index catalog.probes 0#usize ⟨0#usize, 0#usize⟩ (by decide)]
  simp only [bind_tc_ok, intuit.frontier.FrontierQuery.impl.query, intuit.query.Query.impl.model,
    intuit.model.Model.impl.atoms]
  simp only [show catalog.probes.val.getD (0#usize).val ⟨0#usize, 0#usize⟩ =
      ⟨0#usize, 0#usize⟩ from rfl,
    show catalog.subject = subject from rfl,
    show subject.query.model.atoms = 2#usize from rfl,
    add_eq 0#usize 2#usize 2#usize (by decide), bind_tc_ok, first_profile_slice, checked]
  cases answer with
  | Err error => rfl
  | Ok found =>
    cases found with
    | some witness => rfl
    | none =>
      simp only [show (1#usize : Std.Usize) ≠ 2#usize from by decide, ite_false]
      rfl

theorem selector_partial_refusal :
    intuitif_capture.step (initialSearch 4#usize 5#usize) scratch =
      ok (.Err (.Checker 0#usize (.Refused (.Budget .Work)) ⟨1#usize, 5#usize⟩), dirty) :=
  first_step 4#usize 5#usize scratch dirty (.Err (.Refused (.Budget .Work))) (by decide)
    checker_partial_refusal

theorem first_ready (storage : Slice Bool) (capacity : 3 ≤ storage.val.length) :
    Intuit.Frontier.Check.Ready subject 0#usize primaryProfile storage { limits with work := 8#usize } := by
  exact ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, capacity⟩,
    primary_input, by decide, first_profile, rfl, by decide⟩

theorem partial_refusal_retry_selected :
    ∃ refusedScratch selected selectedScratch,
      intuitif_capture.step (initialSearch 4#usize 5#usize) scratch =
        ok (.Err (.Checker 0#usize (.Refused (.Budget .Work)) ⟨1#usize, 5#usize⟩), refusedScratch) ∧
      refusedScratch.val = [true, true, false, true] ∧
      intuitif_capture.search catalog { limits with work := 8#usize } 9#usize =
        ok (initialSearch 8#usize 9#usize) ∧
      intuitif_capture.step (initialSearch 8#usize 9#usize) refusedScratch =
        ok (.Ok (.Selected selected), selectedScratch) ∧
      selected.index = 0#usize ∧ selected.witness.subject = subject ∧
      selected.witness.values = primaryProfile ∧ selected.witness.work = 8#usize ∧
      selected.usage = ⟨1#usize, 9#usize⟩ ∧ Intuit.Preserves refusedScratch selectedScratch 0 3 := by
  obtain ⟨witness, updated, actual⟩ := (Intuit.Frontier.Check.accepts_iff subject subject_valid
    0#usize primaryProfile dirty { limits with work := 8#usize }).mpr (first_ready dirty (by decide))
  obtain ⟨preserved, _, checked⟩ := Intuit.Frontier.Check.returned subject subject_valid
    0#usize primaryProfile dirty { limits with work := 8#usize } witness updated actual
  have exactWork : witness.work = 8#usize := by
    obtain ⟨input, content, _⟩ := checked.2.2.2
    have sameInput : input = primary_input := Subsingleton.elim _ _
    rw [sameInput] at content
    apply UScalar.eq_of_val_eq
    exact content
  exact ⟨dirty, _, updated, selector_partial_refusal, rfl, search_constructed _ _,
    first_step 8#usize 9#usize dirty updated (.Ok (some witness)) (by decide) actual,
    rfl, checked.1, checked.2.2.1, exactWork, rfl, preserved⟩

def actualValues (primary : Bool) : Slice Bool :=
  Array.to_slice (Array.make 2#usize [primary, false])

def actualQuery (primary : Bool) : intuit.query.Query :=
  Intuit.Frontier.Classical.query formula (actualValues primary)

theorem actual_input (primary : Bool) : Intuit.Frontier.Classical.Input formula (actualValues primary) :=
  ⟨formula_valid, by decide, rfl⟩

theorem actual_query_constructed (primary : Bool) :
    intuit.query.Model.query (actualQuery primary).model formula 0#usize = ok (.Ok (actualQuery primary)) := by
  apply (Intuit.Query.new_eq_ok_iff _ _ _ _).mpr
  exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, by change 0 < 1; decide,
    by change 3 ≤ core.num.Usize.MAX.val; scalar_tac⟩

theorem actual_query_evaluation (primary : Bool) (before : Slice Bool) (capacity : 3 ≤ before.val.length) :
    ∃ judgement updated,
      intuit.evaluate.Query.evaluate (actualQuery primary) before limits = ok (.Ok judgement, updated) ∧
      judgement.query = actualQuery primary ∧
      judgement.truth = (if primary then .Forced else .NegationForced) ∧
      judgement.query.model.values = actualValues primary ∧ Intuit.Preserves before updated 0 3 := by
  let values := actualValues primary
  let input := actual_input primary
  let model := Intuit.Frontier.Classical.model_valid formula values input
  let checked := Intuit.Frontier.Classical.query_valid formula values input
  have space : Intuit.Evaluation.Capacity (actualQuery primary) before limits :=
    ⟨by change 1 ≤ 1; decide, by change 2 ≤ 2; decide, by change 3 ≤ 3; decide,
      by change 1 ≤ 4; decide, by cases primary <;> decide, by change 3 ≤ 4; decide, capacity⟩
  have enough : Intuit.Evaluation.work (actualQuery primary) model checked ≤ limits.work.val := by
    cases primary <;> decide
  obtain ⟨⟨answer, updated⟩, actual, preserved, outcome⟩ :=
    Intuit.Evaluation.run (actualQuery primary) model checked before limits space
  cases answer with
  | Err refusal =>
    exact False.elim (Nat.not_lt_of_ge enough outcome.2)
  | Ok judgement =>
    have positive := Intuit.Frontier.Classical.forces_iff formula values input
    have negative := (Intuit.Model.semantic (actualQuery primary).model model).evaluate_iff_forces
      (Intuit.Frontier.Classical.formula formula values input).neg ⟨0, by change 0 < 1; decide⟩
    have value : Intuit.Frontier.Classical.value formula values input = primary := by
      cases primary <;> rfl
    have negValue : (Intuit.Model.semantic (actualQuery primary).model model).evaluate
        (Intuit.Frontier.Classical.formula formula values input).neg ⟨0, by change 0 < 1; decide⟩ = !primary := by
      cases primary <;> rfl
    rw [value] at positive
    rw [negValue] at negative
    have positiveAt : (Intuit.Model.semantic (actualQuery primary).model model).semantic.Forces
        ⟨⟨0, by change 0 < 1; decide⟩⟩ (Intuit.Frontier.Classical.formula formula values input) ↔ primary = true :=
      positive
    have negativeAt : (Intuit.Model.semantic (actualQuery primary).model model).semantic.Forces
        ⟨⟨0, by change 0 < 1; decide⟩⟩ (Intuit.Frontier.Classical.formula formula values input).neg ↔ primary = false := by
      simpa only [Bool.not_eq_true'] using negative.symm
    have meaning : Intuit.ForcesTruth (Intuit.Model.semantic (actualQuery primary).model model).semantic
        ⟨⟨0, by change 0 < 1; decide⟩⟩ (Intuit.Frontier.Classical.formula formula values input) judgement.truth :=
      outcome.2.2.2
    have truth : judgement.truth = (if primary then .Forced else .NegationForced) := by
      cases classification : judgement.truth with
      | Forced =>
        simp only [classification, Intuit.ForcesTruth] at meaning
        have present := positiveAt.mp meaning
        simp only [present, ite_true]
      | Neither =>
        simp only [classification, Intuit.ForcesTruth] at meaning
        have absent : primary = false := Bool.eq_false_iff.mpr
          (fun present => meaning.1 (positiveAt.mpr present))
        exact False.elim (meaning.2 (negativeAt.mpr absent))
      | NegationForced =>
        simp only [classification, Intuit.ForcesTruth] at meaning
        have absent := negativeAt.mp meaning
        simp only [absent, Bool.false_eq_true, ite_false]
    refine ⟨judgement, updated, actual, outcome.1, truth, ?_, preserved⟩
    rw [outcome.1]
    rfl

def actions : Slice runtime.Observation := ⟨[.Primary, .Replica], by scalar_tac⟩

/-- The selected index chooses the continuation. Every later call uses values returned
by the preceding generated call, including both mutable slice return functions. -/
theorem selected_runtime_retry_evidence (availability freshness replica : Bool) :
    ∃ selected selectedScratch action short returnShort refusedOwner refusedOutput wide returnWide
        returned receipt updated valuation judgement finalScratch,
      intuitif_capture.step (initialSearch 4#usize 5#usize) scratch =
        ok (.Err (.Checker 0#usize (.Refused (.Budget .Work)) ⟨1#usize, 5#usize⟩), dirty) ∧
      intuitif_capture.step (initialSearch 8#usize 9#usize) dirty =
        ok (.Ok (.Selected selected), selectedScratch) ∧
      selected.witness.values = primaryProfile ∧ selected.index = 0#usize ∧
      selection_index selected = ok 0#usize ∧
      Slice.index_usize actions selected.index = ok action ∧ action = .Primary ∧
      core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice Bool)
        output ⟨1#usize⟩ = ok (short, returnShort) ∧
      runtime_observe (concreteOwner availability freshness replica) action short =
        ok (.Refused refusedOwner (.Storage 2#usize 1#usize), refusedOutput) ∧
      refusedOwner = concreteOwner availability freshness replica ∧ refusedOutput = short ∧
      returnShort refusedOutput = output ∧
      core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice Bool)
        (returnShort refusedOutput) ⟨2#usize⟩ = ok (wide, returnWide) ∧
      runtime_observe refusedOwner action wide = ok (.Observed returned receipt, updated) ∧
      (returnWide updated).val = [availability, freshness, true] ∧
      runtime_state returned = ok ⟨some (availability && freshness), none⟩ ∧
      runtime_validate receipt returned.state = ok true ∧
      runtime_valuation returned.state = ok valuation ∧
      intuit.query.Model.query (actualQuery (availability && freshness)).model formula 0#usize =
        ok (.Ok (actualQuery (availability && freshness))) ∧
      intuit.evaluate.Query.evaluate (actualQuery (availability && freshness)) selectedScratch limits =
        ok (.Ok judgement, finalScratch) ∧
      judgement.query.model.values = Array.to_slice valuation ∧
      judgement.truth = (if availability && freshness then .Forced else .NegationForced) := by
  obtain ⟨refusedScratch, selected, selectedScratch, refusal, refusedContent, search, selection,
      index, witnessSubject, profile, used, usage, preserved⟩ := partial_refusal_retry_selected
  have sameScratch : refusedScratch = dirty := Subtype.ext refusedContent
  subst refusedScratch
  have capacity : 3 ≤ selectedScratch.val.length := by
    rw [preserved.1]
    decide
  obtain ⟨short, returnShort, refusedOwner, refusedOutput, wide, returnWide, returned, receipt,
      updated, borrowed, refused, owner, untouched, restored, widened, observed, backing,
      primary, replicaSame, state, validates, valuation⟩ :=
    primary_refusal_same_buffer_retry availability freshness replica
  obtain ⟨judgement, finalScratch, evaluated, query, truth, values, frame⟩ :=
    actual_query_evaluation (availability && freshness) selectedScratch capacity
  refine ⟨selected, selectedScratch, .Primary, short, returnShort, refusedOwner, refusedOutput,
    wide, returnWide, returned, receipt, updated, _, judgement, finalScratch,
    refusal, selection, profile, index, congrArg ok index, ?_, rfl, borrowed, refused, owner, untouched,
    restored, widened, observed, backing, state, validates, valuation, actual_query_constructed _, evaluated, values, truth⟩
  rw [index, Intuit.slice_index actions 0#usize .Primary (by decide)]
  rfl

theorem false_profile : Intuit.Frontier.CheckedProfile.At subject 0#usize (actualValues false) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro atom inside
    have positions : atom = 0 ∨ atom = 1 := by change atom < 2 at inside; omega
    rcases positions with rfl | rfl <;> unfold Intuit.Frontier.Scan.AtomAt <;> decide
  · intro impossible
    have pending : Intuit.Frontier.CheckedProfile.pending subject 0#usize = true := rfl
    rw [pending] at impossible
    cases impossible

theorem false_profile_nine :
    intuit.frontier.FrontierQuery.profile subject 0#usize (actualValues false) ⟨9#usize⟩ =
      ok (.Ok (some ⟨7#usize⟩)) := by
  obtain ⟨result, actual, checked⟩ := Intuit.Frontier.CheckedProfile.run subject subject_valid
    0#usize (by decide) (actualValues false) (by decide) ⟨9#usize⟩
  cases result with
  | Err failure => exact False.elim (checked.2 ⟨false_profile, by decide⟩)
  | Ok found =>
    cases found with
    | none => exact False.elim (checked false_profile)
    | some remaining =>
      have same : remaining = ⟨7#usize⟩ := by
        cases remaining
        congr 1
        have cost := checked.2
        change _ + 2 = 9 at cost
        scalar_tac
      simpa only [same] using actual

theorem false_classical (storage : Slice Bool) (capacity : 3 ≤ storage.val.length) :
    ∃ updated, intuit.frontier.classical formula (actualValues false) storage { limits with work := 7#usize } =
      ok (.Ok none, updated) ∧ Intuit.Preserves storage updated 0 3 := by
  have ready : Intuit.Frontier.Classical.Ready formula (actualValues false) (actual_input false)
      storage { limits with work := 7#usize } :=
    ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, capacity⟩, by decide⟩
  obtain ⟨⟨result, updated⟩, actual, preserved, checked⟩ := Intuit.Frontier.Classical.run
    formula (actualValues false) (actual_input false) storage { limits with work := 7#usize }
  cases result with
  | Err refusal => exact False.elim (checked ready)
  | Ok found =>
    cases found with
    | none => exact ⟨updated, actual, preserved⟩
    | some used =>
      have impossible := checked.2.1
      change false = true at impossible
      cases impossible

theorem false_checker (storage : Slice Bool) (capacity : 3 ≤ storage.val.length) :
    ∃ updated, intuit.frontier.FrontierQuery.check subject 0#usize (actualValues false) storage
      { limits with work := 9#usize } = ok (.Ok none, updated) ∧ Intuit.Preserves storage updated 0 3 := by
  obtain ⟨updated, classical, preserved⟩ := false_classical storage capacity
  obtain ⟨preflight, actualPreflight, checkedPreflight⟩ :=
    Intuit.Frontier.preflight subject storage { limits with work := 9#usize }
  have accepted : preflight = .Ok () := checkedPreflight.mpr
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, capacity⟩
  rw [accepted] at actualPreflight
  refine ⟨updated, ?_, preserved⟩
  rw [intuit.frontier.FrontierQuery.check]
  simp only [show ¬ (0#usize : Std.Usize) ≥ subject.query.model.frame.worlds from by decide,
    ite_false, intuit.error.shape,
    show (Slice.len (actualValues false) != subject.query.model.atoms) = false from by decide,
    Bool.false_eq_true, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
    actualPreflight, false_profile_nine, show subject.query.formula = formula from rfl, classical]
  rfl

def continuationProfiles : Slice Bool := ⟨[false, false, true, false], by scalar_tac⟩

def continuationCatalog : intuitif.catalog.Catalog := ⟨subject, probes, continuationProfiles⟩

def continuationSearch (attempts reserved : Std.Usize) : intuitif.select.Search :=
  ⟨continuationCatalog, { limits with work := 9#usize }, 20#usize, ⟨attempts, reserved⟩⟩

theorem continuation_catalog_valid : Admission.Valid continuationCatalog := by
  intro index
  fin_cases index <;> unfold Admission.HeaderValid <;> decide

theorem continuation_slice (first : Bool) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Bool)
      continuationProfiles (if first then ⟨0#usize, 2#usize⟩ else ⟨2#usize, 4#usize⟩) =
        ok (if first then actualValues false else primaryProfile) := by
  obtain ⟨values, actual, content, _⟩ := spec_imp_exists
    (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
      (if first then ⟨0#usize, 2#usize⟩ else ⟨2#usize, 4#usize⟩) continuationProfiles
      (by cases first <;> decide) (by cases first <;> decide))
  have same : values = (if first then actualValues false else primaryProfile) := by
    apply Subtype.ext
    cases first <;> exact content
  simpa only [same, Slice.index_SliceIndexRangeUsizeSliceInst] using actual

theorem continuation_first (before after : Slice Bool)
    (checked : intuit.frontier.FrontierQuery.check subject 0#usize (actualValues false) before
      { limits with work := 9#usize } = ok (.Ok none, after)) :
    intuitif_capture.step (continuationSearch 0#usize 0#usize) before =
      ok (.Ok (.Continue (continuationSearch 1#usize 10#usize)), after) := by
  have sliced : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Bool)
      continuationCatalog.profiles ⟨0#usize, 2#usize⟩ = ok (actualValues false) := continuation_slice true
  rw [intuitif_capture.step, intuitif.select.Search.step]
  simp only [continuationSearch,
    show Slice.len continuationCatalog.probes = 2#usize from by apply UScalar.eq_of_val_eq; rfl,
    show (0#usize : Std.Usize) ≠ 2#usize from by decide, ite_false,
    checked_add_eq 9#usize 1#usize 10#usize (by decide), lift, bind_tc_ok,
    sub_eq 20#usize 0#usize 20#usize (by decide) (by decide),
    show ¬ (10#usize : Std.Usize) > 20#usize from by decide,
    add_eq 0#usize 1#usize 1#usize (by decide), add_eq 0#usize 10#usize 10#usize (by decide)]
  rw [Intuit.slice_index continuationCatalog.probes 0#usize ⟨0#usize, 0#usize⟩ (by decide)]
  simp only [bind_tc_ok, intuit.frontier.FrontierQuery.impl.query, intuit.query.Query.impl.model,
    intuit.model.Model.impl.atoms,
    show continuationCatalog.probes.val.getD (0#usize).val ⟨0#usize, 0#usize⟩ = ⟨0#usize, 0#usize⟩ from rfl,
    show continuationCatalog.subject = subject from rfl,
    show subject.query.model.atoms = 2#usize from rfl,
    add_eq 0#usize 2#usize 2#usize (by decide), bind_tc_ok,
    sliced, checked, show (1#usize : Std.Usize) ≠ 2#usize from by decide, ite_false]
  rfl

theorem continuation_second (before after : Slice Bool) (witness : intuit.frontier.FrontierWitness)
    (checked : intuit.frontier.FrontierQuery.check subject 0#usize primaryProfile before
      { limits with work := 9#usize } = ok (.Ok (some witness), after)) :
    intuitif_capture.step (continuationSearch 1#usize 10#usize) before =
      ok (.Ok (.Selected ⟨continuationCatalog, 1#usize, witness, ⟨2#usize, 20#usize⟩⟩), after) := by
  have sliced : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Bool)
      continuationCatalog.profiles ⟨2#usize, 4#usize⟩ = ok primaryProfile := continuation_slice false
  rw [intuitif_capture.step, intuitif.select.Search.step]
  simp only [continuationSearch,
    show Slice.len continuationCatalog.probes = 2#usize from by apply UScalar.eq_of_val_eq; rfl,
    show (1#usize : Std.Usize) ≠ 2#usize from by decide, ite_false,
    checked_add_eq 9#usize 1#usize 10#usize (by decide), lift, bind_tc_ok,
    sub_eq 20#usize 10#usize 10#usize (by decide) (by decide),
    show ¬ (10#usize : Std.Usize) > 10#usize from by decide,
    add_eq 1#usize 1#usize 2#usize (by decide), add_eq 10#usize 10#usize 20#usize (by decide)]
  rw [Intuit.slice_index continuationCatalog.probes 1#usize ⟨0#usize, 0#usize⟩ (by decide)]
  simp only [bind_tc_ok, intuit.frontier.FrontierQuery.impl.query, intuit.query.Query.impl.model,
    intuit.model.Model.impl.atoms,
    show continuationCatalog.probes.val.getD (1#usize).val ⟨0#usize, 0#usize⟩ = ⟨0#usize, 2#usize⟩ from rfl,
    show continuationCatalog.subject = subject from rfl,
    show subject.query.model.atoms = 2#usize from rfl,
    add_eq 2#usize 2#usize 4#usize (by decide), bind_tc_ok,
    sliced, checked]
  rfl

theorem continue_then_selected :
    ∃ middle selected updated,
      intuitif_capture.search continuationCatalog { limits with work := 9#usize } 20#usize =
        ok (continuationSearch 0#usize 0#usize) ∧
      intuitif_capture.step (continuationSearch 0#usize 0#usize) scratch =
        ok (.Ok (.Continue (continuationSearch 1#usize 10#usize)), middle) ∧
      intuitif_capture.step (continuationSearch 1#usize 10#usize) middle =
        ok (.Ok (.Selected selected), updated) ∧
      Selection.Trace (continuationSearch 0#usize 0#usize) scratch 2
        (continuationSearch 1#usize 10#usize) middle (.Ok (.Selected selected)) updated ∧
      selected.index = 1#usize ∧ selected.witness.values = primaryProfile ∧
      selected.usage = ⟨2#usize, 20#usize⟩ ∧
      Selection.Within { limits with work := 9#usize } 20#usize selected.usage ∧
      Intuit.Preserves scratch updated 0 3 := by
  obtain ⟨middle, noMatch, firstFrame⟩ := false_checker scratch (by decide)
  have capacity : 3 ≤ middle.val.length := by rw [firstFrame.1]; decide
  have ready : Intuit.Frontier.Check.Ready subject 0#usize primaryProfile middle { limits with work := 9#usize } :=
    ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, capacity⟩,
      primary_input, by decide, first_profile, rfl, by decide⟩
  obtain ⟨witness, updated, checked⟩ := (Intuit.Frontier.Check.accepts_iff subject subject_valid
    0#usize primaryProfile middle { limits with work := 9#usize }).mpr ready
  obtain ⟨secondFrame, _, returned⟩ := Intuit.Frontier.Check.returned subject subject_valid
    0#usize primaryProfile middle { limits with work := 9#usize } witness updated checked
  have first := continuation_first scratch middle noMatch
  have second := continuation_second middle updated witness checked
  exact ⟨middle, _, updated, rfl, first, second,
    Selection.Trace.advance first (Selection.Trace.finish second trivial), rfl, returned.2.2.1,
    rfl, by change 20 = 2 * (9 + 1) ∧ 20 ≤ 20; decide,
    Intuit.preserves_trans firstFrame secondFrame⟩

theorem compatible_nonnegation :
    ¬(Intuit.Frontier.exploration point_valid).Forces ⟨0, by decide⟩
      (Intuit.Frontier.Classical.formula formula primaryProfile primary_input).neg := by
  have profile : Intuit.Frontier.Profile point ⟨0, by decide⟩
      (fun atom => primaryProfile.val.getD atom.val false) := by
    apply Or.inl
    refine ⟨⟨0, by decide⟩, rfl, rfl, ?_⟩
    intro atom present
    fin_cases atom <;> cases present
  intro negation
  have excluded := (Intuit.Frontier.negation_iff point point_valid ⟨0, by decide⟩
    (Intuit.Frontier.Classical.formula formula primaryProfile primary_input)).mp negation _ profile
  have positive : Intuit.Frontier.Classical.value formula primaryProfile primary_input = true := rfl
  exact Bool.false_ne_true (excluded.symm.trans positive)

/-- Exhausting an empty offered catalog does not exhaust canonical compatible profiles. -/
theorem empty_no_match_not_universal_negation :
    ∃ empty search,
      intuitif_capture.catalog subject ⟨[], by simp⟩ ⟨[], by simp⟩ ⟨0#usize, 0#usize⟩ = ok (.Ok empty) ∧
      intuitif_capture.search empty limits 0#usize = ok search ∧
      intuitif_capture.step search scratch = ok (.Ok (.NoMatch ⟨0#usize, 0#usize⟩), scratch) ∧
      ¬(Intuit.Frontier.exploration point_valid).Forces ⟨0, by decide⟩
        (Intuit.Frontier.Classical.formula formula primaryProfile primary_input).neg := by
  let empty : intuitif.catalog.Catalog := ⟨subject, ⟨[], by simp⟩, ⟨[], by simp⟩⟩
  have admitted : Admission.Valid empty := by intro index; exact Fin.elim0 index
  obtain ⟨result, actual, checked⟩ := Admission.run subject empty.probes empty.profiles ⟨0#usize, 0#usize⟩
  have created : intuitif_capture.catalog subject empty.probes empty.profiles ⟨0#usize, 0#usize⟩ =
      ok (.Ok empty) := by
    cases result with
    | Err failure => exact False.elim (checked ⟨by decide, by decide, admitted⟩)
    | Ok returned => cases checked.1; exact actual
  refine ⟨empty, ⟨empty, limits, 0#usize, ⟨0#usize, 0#usize⟩⟩, created, rfl, ?_, compatible_nonnegation⟩
  rw [intuitif_capture.step, intuitif.select.Search.step]
  simp only [empty, Slice.len, List.length_nil]
  rfl

/-- A successful proposal coexists with a root that does not force its formula. -/
theorem selected_does_not_force_observed_root :
    ∃ selected updated,
      intuitif_capture.step (initialSearch 8#usize 9#usize) dirty = ok (.Ok (.Selected selected), updated) ∧
      selected.witness.values = primaryProfile ∧
      ¬(Intuit.Model.semantic subject.query.model point_valid.model).semantic.Forces ⟨⟨0, by decide⟩⟩
        (Intuit.Frontier.Classical.formula formula (actualValues false) (actual_input false)) := by
  obtain ⟨refusedScratch, selected, updated, _, refusedContent, _, selection, _, _, profile, _, _, _⟩ :=
    partial_refusal_retry_selected
  have sameScratch : refusedScratch = dirty := Subtype.ext refusedContent
  subst refusedScratch
  refine ⟨selected, updated, selection, profile, ?_⟩
  have semantic := Intuit.Frontier.Classical.forces_iff formula (actualValues false) (actual_input false)
  intro forced
  have impossible := semantic.mp forced
  change false = true at impossible
  cases impossible

/-- Receipt validation is extensional: the matching coordinate can occur in another state. -/
theorem receipt_is_not_state_identity :
    ∃ receipt first second,
      runtime_validate receipt first = ok true ∧ runtime_validate receipt second = ok true ∧ first ≠ second := by
  refine ⟨⟨.Primary, true⟩, ⟨some true, none⟩, ⟨some true, some false⟩,
    (Runtime.validate_exact _ _).mpr rfl, (Runtime.validate_exact _ _).mpr rfl, ?_⟩
  intro same
  have replica := congrArg runtime.State.replica same
  cases replica

end Minerva.Verification.Intuitif.RetryExamples

/-- info: 'Minerva.Verification.Intuitif.RetryExamples.limits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RetryExamples.limits

/-- info: 'Minerva.Verification.Intuitif.RetryExamples.formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RetryExamples.formula

/-- info: 'Minerva.Verification.Intuitif.RetryExamples.rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RetryExamples.rows

/-- info: 'Minerva.Verification.Intuitif.RetryExamples.point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RetryExamples.point

/-- info: 'Minerva.Verification.Intuitif.RetryExamples.subject' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RetryExamples.subject

/-- info: 'Minerva.Verification.Intuitif.RetryExamples.probes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RetryExamples.probes

/-- info: 'Minerva.Verification.Intuitif.RetryExamples.profiles' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RetryExamples.profiles

/-- info: 'Minerva.Verification.Intuitif.RetryExamples.primaryProfile' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RetryExamples.primaryProfile

/-- info: 'Minerva.Verification.Intuitif.RetryExamples.catalog' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RetryExamples.catalog

/-- info: 'Minerva.Verification.Intuitif.RetryExamples.scratch' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RetryExamples.scratch

/-- info: 'Minerva.Verification.Intuitif.RetryExamples.dirty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RetryExamples.dirty

/-- info: 'Minerva.Verification.Intuitif.RetryExamples.concreteOwner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RetryExamples.concreteOwner

/-- info: 'Minerva.Verification.Intuitif.RetryExamples.output' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RetryExamples.output

/-- info: 'Minerva.Verification.Intuitif.RetryExamples.owner_constructed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RetryExamples.owner_constructed

/-- info: 'Minerva.Verification.Intuitif.RetryExamples.primary_refusal_same_buffer_retry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RetryExamples.primary_refusal_same_buffer_retry

/-- info: 'Minerva.Verification.Intuitif.RetryExamples.formula_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RetryExamples.formula_valid

/-- info: 'Minerva.Verification.Intuitif.RetryExamples.rows_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RetryExamples.rows_valid

/-- info: 'Minerva.Verification.Intuitif.RetryExamples.point_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RetryExamples.point_valid

/-- info: 'Minerva.Verification.Intuitif.RetryExamples.subject_constructed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RetryExamples.subject_constructed

/-- info: 'Minerva.Verification.Intuitif.RetryExamples.subject_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RetryExamples.subject_valid

/-- info: 'Minerva.Verification.Intuitif.RetryExamples.catalog_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RetryExamples.catalog_valid

/-- info: 'Minerva.Verification.Intuitif.RetryExamples.catalog_constructed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RetryExamples.catalog_constructed

/-- info: 'Minerva.Verification.Intuitif.RetryExamples.add_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RetryExamples.add_eq

/-- info: 'Minerva.Verification.Intuitif.RetryExamples.sub_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RetryExamples.sub_eq

/-- info: 'Minerva.Verification.Intuitif.RetryExamples.first_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RetryExamples.first_profile

/-- info: 'Minerva.Verification.Intuitif.RetryExamples.profile_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RetryExamples.profile_four

/-- info: 'Minerva.Verification.Intuitif.RetryExamples.primary_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RetryExamples.primary_input

/-- info: 'Minerva.Verification.Intuitif.RetryExamples.first_atom_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RetryExamples.first_atom_row

/-- info: 'Minerva.Verification.Intuitif.RetryExamples.partial_table_refusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RetryExamples.partial_table_refusal

/-- info: 'Minerva.Verification.Intuitif.RetryExamples.partial_classical_refusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RetryExamples.partial_classical_refusal

/-- info: 'Minerva.Verification.Intuitif.RetryExamples.checker_partial_refusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RetryExamples.checker_partial_refusal

/-- info: 'Minerva.Verification.Intuitif.RetryExamples.initialSearch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RetryExamples.initialSearch

/-- info: 'Minerva.Verification.Intuitif.RetryExamples.search_constructed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RetryExamples.search_constructed

/-- info: 'Minerva.Verification.Intuitif.RetryExamples.initial_search_state' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RetryExamples.initial_search_state

/-- info: 'Minerva.Verification.Intuitif.RetryExamples.checked_add_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RetryExamples.checked_add_eq

/-- info: 'Minerva.Verification.Intuitif.RetryExamples.first_profile_slice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RetryExamples.first_profile_slice

/-- info: 'Minerva.Verification.Intuitif.RetryExamples.first_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RetryExamples.first_step

/-- info: 'Minerva.Verification.Intuitif.RetryExamples.selector_partial_refusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RetryExamples.selector_partial_refusal

/-- info: 'Minerva.Verification.Intuitif.RetryExamples.first_ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RetryExamples.first_ready

/-- info: 'Minerva.Verification.Intuitif.RetryExamples.partial_refusal_retry_selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RetryExamples.partial_refusal_retry_selected

/-- info: 'Minerva.Verification.Intuitif.RetryExamples.actualValues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RetryExamples.actualValues

/-- info: 'Minerva.Verification.Intuitif.RetryExamples.actualQuery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RetryExamples.actualQuery

/-- info: 'Minerva.Verification.Intuitif.RetryExamples.actual_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RetryExamples.actual_input

/-- info: 'Minerva.Verification.Intuitif.RetryExamples.actual_query_constructed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RetryExamples.actual_query_constructed

/-- info: 'Minerva.Verification.Intuitif.RetryExamples.actual_query_evaluation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RetryExamples.actual_query_evaluation

/-- info: 'Minerva.Verification.Intuitif.RetryExamples.actions' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RetryExamples.actions

/-- info: 'Minerva.Verification.Intuitif.RetryExamples.selected_runtime_retry_evidence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RetryExamples.selected_runtime_retry_evidence

/-- info: 'Minerva.Verification.Intuitif.RetryExamples.false_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RetryExamples.false_profile

/-- info: 'Minerva.Verification.Intuitif.RetryExamples.false_profile_nine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RetryExamples.false_profile_nine

/-- info: 'Minerva.Verification.Intuitif.RetryExamples.false_classical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RetryExamples.false_classical

/-- info: 'Minerva.Verification.Intuitif.RetryExamples.false_checker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RetryExamples.false_checker

/-- info: 'Minerva.Verification.Intuitif.RetryExamples.continuationProfiles' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RetryExamples.continuationProfiles

/-- info: 'Minerva.Verification.Intuitif.RetryExamples.continuationCatalog' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RetryExamples.continuationCatalog

/-- info: 'Minerva.Verification.Intuitif.RetryExamples.continuationSearch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RetryExamples.continuationSearch

/-- info: 'Minerva.Verification.Intuitif.RetryExamples.continuation_catalog_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RetryExamples.continuation_catalog_valid

/-- info: 'Minerva.Verification.Intuitif.RetryExamples.continuation_slice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RetryExamples.continuation_slice

/-- info: 'Minerva.Verification.Intuitif.RetryExamples.continuation_first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RetryExamples.continuation_first

/-- info: 'Minerva.Verification.Intuitif.RetryExamples.continuation_second' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RetryExamples.continuation_second

/-- info: 'Minerva.Verification.Intuitif.RetryExamples.continue_then_selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RetryExamples.continue_then_selected

/-- info: 'Minerva.Verification.Intuitif.RetryExamples.compatible_nonnegation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RetryExamples.compatible_nonnegation

/-- info: 'Minerva.Verification.Intuitif.RetryExamples.empty_no_match_not_universal_negation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RetryExamples.empty_no_match_not_universal_negation

/-- info: 'Minerva.Verification.Intuitif.RetryExamples.selected_does_not_force_observed_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RetryExamples.selected_does_not_force_observed_root

/-- info: 'Minerva.Verification.Intuitif.RetryExamples.receipt_is_not_state_identity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RetryExamples.receipt_is_not_state_identity
